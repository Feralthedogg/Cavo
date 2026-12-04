use crate::{
    contracts::source::{REPORT_SCHEMA, SEMANTICS},
    external::{
        Digest,
        json::{Json, parse_bounded, quote},
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Read, Write},
};

const MAX_REPORT_BYTES: usize = 32 * 1024 * 1024;
const MAX_REPORT_NODES: usize = 1_000_000;
type Object = BTreeMap<String, Json>;
type Records<'a> = BTreeMap<Digest, Vec<&'a Json>>;
type Evidence<'a> = BTreeMap<Digest, EvidenceRecord<'a>>;

struct EvidenceRecord<'a> {
    record: &'a Json,
    kind: &'a str,
    trust: BTreeSet<&'a Json>,
}

pub(in crate::driver) fn run(
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> Option<io::Result<u8>> {
    let command = arguments.first()?.to_str()?;
    let result = match (command, &arguments[1..]) {
        ("contract-import", [path]) => read_report(path).and_then(|text| {
            let document = parse_report(&text)?;
            Snapshot::validate(&document)?;
            Ok(text)
        }),
        ("contract-diff", [before, after]) => compare_files(before, after),
        ("contract-import" | "contract-diff", _) => Err(format!(
            "{command} requires {}",
            if command == "contract-import" {
                "one input report"
            } else {
                "a before report and an after report"
            }
        )),
        _ => return None,
    };
    Some(match result {
        Ok(text) => writeln!(output, "{}", text.trim_end()).map(|()| 0),
        Err(reason) => writeln!(error, "cavoite: {reason}").map(|()| 2),
    })
}

fn read_report(path: &OsStr) -> Result<String, String> {
    let mut text = String::new();
    File::open(path)
        .and_then(|file| {
            file.take(MAX_REPORT_BYTES as u64 + 1)
                .read_to_string(&mut text)
        })
        .map_err(|error| format!("cannot read contract report {path:?}: {error}"))?;
    Ok(text)
}

fn parse_report(text: &str) -> Result<Json, String> {
    parse_bounded(text, MAX_REPORT_BYTES, MAX_REPORT_NODES)
}

struct Snapshot<'a> {
    verification: Digest,
    target: &'a str,
    profile: &'a str,
    analysis: &'a str,
    obligations: Records<'a>,
    audit: Records<'a>,
}

impl<'a> Snapshot<'a> {
    fn validate(document: &'a Json) -> Result<Self, String> {
        let document = object(document)?;
        if number(document, "schema")? != u64::from(REPORT_SCHEMA)
            || string(document, "semantics")? != SEMANTICS
            || number(document, "comparison_key_major")? != 1
        {
            return Err("unsupported contract report schema, semantics or comparison keys".into());
        }
        let context = object(field(document, "verification")?)?;
        let analysis = choice(document, "analysis", &["analyzed", "unavailable"])?;
        let evidence = validate_evidence(array(document, "evidence")?)?;
        let guards = validate_guards(array(document, "guards")?)?;
        let obligations = collect_records(array(document, "obligations")?, |record| {
            validate_obligation(record, &evidence, &guards)
        })?;
        if analysis == "unavailable"
            && !(obligations.is_empty() && evidence.is_empty() && guards.is_empty())
        {
            return Err("unavailable analysis contains analysis records".into());
        }
        Ok(Self {
            verification: digest(context, "key")?,
            target: string(context, "target")?,
            profile: string(context, "profile")?,
            analysis,
            obligations,
            audit: collect_records(array(document, "audit")?, validate_audit)?,
        })
    }
}

fn collect_records(
    records: &[Json],
    validate: impl Fn(&Object) -> Result<(), String>,
) -> Result<Records<'_>, String> {
    let mut indexed = BTreeMap::<_, Vec<_>>::new();
    for entry in records {
        let fields = object(entry)?;
        let key = digest(fields, "key")?;
        validate(fields)?;
        indexed.entry(key).or_default().push(entry);
    }
    Ok(indexed)
}

fn validate_evidence(records: &[Json]) -> Result<Evidence<'_>, String> {
    let mut evidence = Evidence::new();
    for record in records {
        let fields = object(record)?;
        let key = digest(fields, "key")?;
        let kind = choice(
            fields,
            "kind",
            &[
                "ReferenceOrigin",
                "Allocation",
                "Initialization",
                "Permission",
                "Precondition",
                "RuntimeGuard",
                "Assumption",
                "Invalidation",
                "Derivation",
                "Violation",
            ],
        )?;
        string(fields, "detail")?;
        location(field(fields, "source")?)?;
        let trust = array(fields, "trust")?;
        validate_trust(trust)?;
        let trust: BTreeSet<_> = trust.iter().collect();
        for parent in array(fields, "parents")? {
            let parent = evidence
                .get(&as_digest(parent)?)
                .ok_or("evidence references a missing or forward parent")?;
            if !parent.trust.is_subset(&trust) {
                return Err("evidence dropped a parent's trust dependency".into());
            }
        }
        if evidence
            .insert(
                key,
                EvidenceRecord {
                    record,
                    kind,
                    trust,
                },
            )
            .is_some_and(|previous| previous.record != record)
        {
            return Err("conflicting records for one evidence key".into());
        }
    }
    Ok(evidence)
}

fn validate_guards(records: &[Json]) -> Result<BTreeSet<Digest>, String> {
    let mut keys = BTreeSet::new();
    for record in records {
        let fields = object(record)?;
        if number(fields, "checks")? == 0 {
            return Err("a guard plan must retain at least one check".into());
        }
        number(fields, "dependency_count")?;
        for flag in ["pure", "nosuspend", "noalloc"] {
            boolean(fields, flag)?;
        }
        keys.insert(digest(fields, "key")?);
    }
    Ok(keys)
}

fn validate_obligation(
    fields: &Object,
    evidence: &Evidence<'_>,
    guards: &BTreeSet<Digest>,
) -> Result<(), String> {
    string(fields, "operation")?;
    location(field(fields, "source")?)?;
    let components = array(fields, "components")?;
    if components.is_empty() {
        return Err("an obligation requires at least one component".into());
    }
    let mut statuses = Vec::with_capacity(components.len());
    for component in components {
        let fields = object(component)?;
        string(fields, "name")?;
        statuses.push(validate_assessment(
            object(field(fields, "assessment")?)?,
            evidence,
            guards,
        )?);
    }
    let missing = statuses
        .iter()
        .filter(|&&status| status == "not_analyzed")
        .count();
    let coverage = match missing {
        0 => "Complete",
        n if n == statuses.len() => "Unavailable",
        _ => "Partial",
    };
    let verdict = if statuses.contains(&"violated") {
        "Rejected"
    } else if missing != 0 {
        "Undetermined"
    } else if statuses.contains(&"not_established") {
        "Rejected"
    } else {
        "Satisfied"
    };
    if string(fields, "coverage")? != coverage || string(fields, "verdict")? != verdict {
        return Err("obligation verdict or coverage disagrees with its components".into());
    }
    Ok(())
}

fn validate_assessment<'a>(
    fields: &'a Object,
    evidence: &Evidence<'_>,
    guards: &BTreeSet<Digest>,
) -> Result<&'a str, String> {
    let status = string(fields, "status")?;
    let key = field(fields, "key")?;
    let detail = field(fields, "detail")?;
    match status {
        "established" | "assumed" | "violated" => {
            let evidence = evidence
                .get(&as_digest(key)?)
                .ok_or("component references missing evidence")?;
            let valid = match status {
                "established" => evidence.trust.is_empty(),
                "assumed" => !evidence.trust.is_empty(),
                _ => evidence.kind == "Violation",
            };
            if !valid || !matches!(detail, Json::Null) {
                return Err("invalid component evidence or detail".into());
            }
        }
        "runtime_checks_retained" => {
            if !guards.contains(&as_digest(key)?) || !matches!(detail, Json::Null) {
                return Err("component references a missing guard or has invalid detail".into());
            }
        }
        "not_established" | "not_analyzed" => {
            as_string(detail)?;
            if !matches!(key, Json::Null) {
                return Err("a missing proof cannot reference an active support key".into());
            }
        }
        _ => return Err(format!("unknown assessment status {status:?}")),
    }
    Ok(status)
}

fn validate_audit(fields: &Object) -> Result<(), String> {
    choice(
        fields,
        "kind",
        &[
            "assume",
            "contract_impl",
            "imported_premise",
            "external_summary",
        ],
    )?;
    string(fields, "owner")?;
    string(fields, "reason")?;
    if !matches!(field(fields, "target")?, Json::Null | Json::String(_)) {
        return Err("audit target must be null or a string".into());
    }
    boolean(fields, "local")?;
    location(field(fields, "source")?)?;
    validate_trust(array(fields, "dependencies")?)?;
    Ok(())
}

fn validate_trust(records: &[Json]) -> Result<(), String> {
    for record in records {
        let fields = object(record)?;
        match choice(
            fields,
            "kind",
            &["source", "trusted_impl", "module_premise", "external"],
        )? {
            "external" => {
                digest(fields, "digest")?;
            }
            "module_premise" => {
                digest(fields, "digest")?;
                string(fields, "source")?;
                number(fields, "start")?;
                string(fields, "reason")?;
            }
            _ => {
                location(field(fields, "source")?)?;
                string(fields, "reason")?;
            }
        }
    }
    Ok(())
}

fn location(value: &Json) -> Result<(), String> {
    if matches!(value, Json::Null) {
        return Ok(());
    }
    let fields = object(value)?;
    string(fields, "file")?;
    if fields.contains_key("start") {
        if number(fields, "start")? > number(fields, "end")? {
            return Err("inverted source span".into());
        }
    } else if fields.contains_key("byte") {
        number(fields, "byte")?;
    } else {
        number(fields, "line")?;
        number(fields, "column")?;
    }
    Ok(())
}

fn compare_files(before: &OsStr, after: &OsStr) -> Result<String, String> {
    let before = parse_report(&read_report(before)?)?;
    let after = parse_report(&read_report(after)?)?;
    let before = Snapshot::validate(&before)?;
    let after = Snapshot::validate(&after)?;
    if before.target != after.target || before.profile != after.profile {
        return Err("contract report target or execution profile differs".into());
    }
    let obligations = if before.analysis == "analyzed" && after.analysis == "analyzed" {
        diff_records(&before.obligations, &after.obligations)
    } else {
        "null".into()
    };
    Ok(format!(
        "{{\"schema\":1,\"before\":{},\"after\":{},\"before_analysis\":{},\"after_analysis\":{},\"obligations\":{},\"audit\":{}}}",
        quote(&before.verification.to_string()),
        quote(&after.verification.to_string()),
        quote(before.analysis),
        quote(after.analysis),
        obligations,
        diff_records(&before.audit, &after.audit),
    ))
}

fn diff_records(before: &Records<'_>, after: &Records<'_>) -> String {
    let keys: BTreeSet<_> = before.keys().chain(after.keys()).copied().collect();
    let (mut added, mut removed, mut changed, mut ambiguous) = (vec![], vec![], vec![], vec![]);
    for key in keys {
        let left = before.get(&key).map_or(&[][..], Vec::as_slice);
        let right = after.get(&key).map_or(&[][..], Vec::as_slice);
        let target = match (left, right) {
            ([a], [b]) if equivalent(a, b) => continue,
            ([], [_]) => &mut added,
            ([_], []) => &mut removed,
            ([_], [_]) => &mut changed,
            _ => &mut ambiguous,
        };
        target.push(quote(&key.to_string()));
    }
    format!(
        "{{\"added\":[{}],\"removed\":[{}],\"changed\":[{}],\"ambiguous\":[{}]}}",
        added.join(","),
        removed.join(","),
        changed.join(","),
        ambiguous.join(","),
    )
}

fn equivalent(left: &Json, right: &Json) -> bool {
    let (Json::Object(left), Json::Object(right)) = (left, right) else {
        return left == right;
    };
    left.iter()
        .filter(|(key, _)| key.as_str() != "source")
        .eq(right.iter().filter(|(key, _)| key.as_str() != "source"))
}

fn field<'a>(fields: &'a Object, name: &str) -> Result<&'a Json, String> {
    fields
        .get(name)
        .ok_or_else(|| format!("missing report field {name:?}"))
}

fn object(value: &Json) -> Result<&Object, String> {
    match value {
        Json::Object(fields) => Ok(fields),
        _ => Err("expected a report object".into()),
    }
}

fn array<'a>(fields: &'a Object, name: &str) -> Result<&'a [Json], String> {
    match field(fields, name)? {
        Json::Array(items) => Ok(items),
        _ => Err(format!("report field {name:?} must be an array")),
    }
}

fn as_string(value: &Json) -> Result<&str, String> {
    match value {
        Json::String(text) => Ok(text),
        _ => Err("expected a report string".into()),
    }
}

fn string<'a>(fields: &'a Object, name: &str) -> Result<&'a str, String> {
    as_string(field(fields, name)?)
}

fn choice<'a>(fields: &'a Object, name: &str, values: &[&str]) -> Result<&'a str, String> {
    let value = string(fields, name)?;
    if values.contains(&value) {
        Ok(value)
    } else {
        Err(format!("unsupported report field {name:?} value {value:?}"))
    }
}

fn number(fields: &Object, name: &str) -> Result<u64, String> {
    match field(fields, name)? {
        Json::Number(n) => Ok(*n),
        _ => Err(format!("report field {name:?} must be an unsigned integer")),
    }
}

fn boolean(fields: &Object, name: &str) -> Result<bool, String> {
    match field(fields, name)? {
        Json::Bool(value) => Ok(*value),
        _ => Err(format!("report field {name:?} must be a boolean")),
    }
}

fn as_digest(value: &Json) -> Result<Digest, String> {
    Digest::parse(as_string(value)?).ok_or_else(|| "invalid report digest".into())
}

fn digest(fields: &Object, name: &str) -> Result<Digest, String> {
    as_digest(field(fields, name)?)
}
