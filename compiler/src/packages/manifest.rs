use crate::external::json::{self, Json};
use std::{collections::BTreeMap, path::Path};

const MANIFEST_BYTES: usize = 256 * 1024;
const DEPENDENCY_LIMIT: usize = 128;
pub(super) const SOURCE_LIMIT: usize = 1024;

#[derive(Clone, Debug)]
pub enum Dependency {
    Path(String),
    Git { url: String, revision: String },
}
#[derive(Clone, Debug)]
pub struct Manifest {
    pub name: String,
    pub version: String,
    pub sources: Vec<String>,
    pub dependencies: BTreeMap<String, Dependency>,
}

pub(crate) fn read(path: &Path) -> Result<(Manifest, String), String> {
    let text = super::resolve::read_bounded(path, MANIFEST_BYTES, None)?;
    let manifest = parse(&text).map_err(|error| format!("{}:{error}", path.display()))?;
    Ok((manifest, text))
}

pub fn parse(text: &str) -> Result<Manifest, String> {
    let mut input = Input { text, rest: text };
    let mut section = None;
    let mut package = PackageFields::default();
    let mut dependencies = BTreeMap::new();
    input.skip_trivia();
    while !input.rest.is_empty() {
        if input.take("[") {
            section = Some(input.section()?);
        } else {
            let key = input.assignment()?;
            match section {
                Some(Section::Package) => package.read(key, &mut input)?,
                Some(Section::Dependencies) => read_dependency(key, &mut dependencies, &mut input)?,
                None => {
                    return Err(input.error("manifest values require [package] or [dependencies]"));
                }
            }
        }
        input.end_line()?;
        input.skip_trivia();
    }
    package
        .finish(dependencies)
        .map_err(|error| input.error(error))
}

#[derive(Clone, Copy)]
enum Section {
    Package,
    Dependencies,
}

#[derive(Default)]
struct PackageFields {
    name: Option<String>,
    version: Option<String>,
    edition: Option<String>,
    sources: Option<Vec<String>>,
}

impl PackageFields {
    fn read(&mut self, key: &str, input: &mut Input<'_>) -> Result<(), String> {
        let previous = match key {
            "name" => self.name.replace(input.string()?).is_some(),
            "version" => self.version.replace(input.string()?).is_some(),
            "edition" => self.edition.replace(input.string()?).is_some(),
            "sources" => self.sources.replace(input.sources()?).is_some(),
            _ => return Err(input.error(&format!("unsupported package field '{key}'"))),
        };
        if previous {
            return Err(input.error("duplicate package member"));
        }
        Ok(())
    }

    fn finish(self, dependencies: BTreeMap<String, Dependency>) -> Result<Manifest, &'static str> {
        let name = self.name.ok_or("package requires name")?;
        let version = self.version.ok_or("package requires version")?;
        if !identifier(&name)
            || version.split('.').count() != 3
            || !version
                .split('.')
                .all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
        {
            return Err(
                "package name must be an identifier and version must be numeric major.minor.patch",
            );
        }
        if self.edition.is_some_and(|edition| edition != "0.1") {
            return Err("unsupported Cavo edition");
        }
        Ok(Manifest {
            name,
            version,
            sources: self.sources.unwrap_or_default(),
            dependencies,
        })
    }
}

fn read_dependency(
    key: &str,
    dependencies: &mut BTreeMap<String, Dependency>,
    input: &mut Input<'_>,
) -> Result<(), String> {
    if dependencies.len() == DEPENDENCY_LIMIT {
        return Err(input.error("package dependency limit exceeded"));
    }
    let dependency = input.dependency()?;
    if dependencies.insert(key.to_owned(), dependency).is_some() {
        return Err(input.error("duplicate dependency alias"));
    }
    Ok(())
}

fn dependency(mut fields: BTreeMap<&str, String>) -> Result<Dependency, &'static str> {
    let dependency = if let Some(path) = fields.remove("path") {
        Dependency::Path(path)
    } else {
        let url = fields
            .remove("git")
            .ok_or("dependency requires path or git")?;
        let revision = fields
            .remove("rev")
            .ok_or("Git dependency requires an exact revision")?;
        if !url.starts_with("https://")
            || url[8..].contains(['@', '?', '#', '\\'])
            || url.bytes().any(|b| b.is_ascii_whitespace())
            || !matches!(revision.len(), 40 | 64)
            || !revision
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        {
            return Err(
                "Git dependencies require an HTTPS URL without credentials and a full lowercase commit ID",
            );
        }
        Dependency::Git { url, revision }
    };
    if !fields.is_empty() {
        return Err("unknown or conflicting dependency source member");
    }
    Ok(dependency)
}

pub(crate) fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes
        .next()
        .is_some_and(|b| b == b'_' || b.is_ascii_alphabetic())
        && bytes.all(|b| b == b'_' || b.is_ascii_alphanumeric())
}

struct Input<'a> {
    text: &'a str,
    rest: &'a str,
}

impl<'a> Input<'a> {
    fn error(&self, message: &str) -> String {
        let prefix = &self.text[..self.text.len() - self.rest.len()];
        let line = prefix.bytes().filter(|&byte| byte == b'\n').count() + 1;
        let column = prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1;
        format!("{line}:{column}: {message}")
    }

    fn take(&mut self, token: &str) -> bool {
        if let Some(rest) = self.rest.strip_prefix(token) {
            self.rest = rest;
            true
        } else {
            false
        }
    }

    fn require(&mut self, token: &str) -> Result<(), String> {
        if self.take(token) {
            Ok(())
        } else {
            Err(self.error(&format!("expected '{token}'")))
        }
    }

    fn space(&mut self) {
        self.rest = self.rest.trim_start_matches([' ', '\t']);
    }

    fn comment(&mut self) {
        if self.rest.starts_with('#') {
            let end = self.rest.find(['\r', '\n']).unwrap_or(self.rest.len());
            self.rest = &self.rest[end..];
        }
    }

    fn newline(&mut self) -> bool {
        self.take("\n") || self.take("\r\n")
    }

    fn skip_trivia(&mut self) {
        loop {
            self.space();
            self.comment();
            if !self.newline() {
                break;
            }
        }
    }

    fn end_line(&mut self) -> Result<(), String> {
        self.space();
        self.comment();
        if self.rest.is_empty() || self.newline() {
            Ok(())
        } else {
            Err(self.error("expected end of manifest entry"))
        }
    }

    fn key(&mut self) -> Result<&'a str, String> {
        let length = self
            .rest
            .bytes()
            .take_while(|b| *b == b'_' || b.is_ascii_alphanumeric())
            .count();
        let (key, rest) = self.rest.split_at(length);
        if !identifier(key) {
            return Err(self.error("manifest keys must be identifiers"));
        }
        self.rest = rest;
        Ok(key)
    }

    fn section(&mut self) -> Result<Section, String> {
        self.space();
        let name = self.key()?;
        self.space();
        self.require("]")?;
        match name {
            "package" => Ok(Section::Package),
            "dependencies" => Ok(Section::Dependencies),
            _ => Err(self.error(&format!("unsupported manifest section [{name}]"))),
        }
    }

    fn assignment(&mut self) -> Result<&'a str, String> {
        let key = self.key()?;
        self.space();
        self.require("=")?;
        self.space();
        Ok(key)
    }

    fn delimited(
        &mut self,
        close: &str,
        mut entry: impl FnMut(&mut Self) -> Result<(), String>,
    ) -> Result<(), String> {
        self.skip_trivia();
        while !self.take(close) {
            entry(self)?;
            self.skip_trivia();
            if self.take(close) {
                break;
            }
            self.require(",")?;
            self.skip_trivia();
        }
        Ok(())
    }

    fn sources(&mut self) -> Result<Vec<String>, String> {
        if !self.take("[") {
            return Err(self.error("sources requires an array of relative paths"));
        }
        let mut sources = Vec::new();
        self.delimited("]", |input| {
            if sources.len() == SOURCE_LIMIT {
                return Err(input.error(&format!(
                    "package must contain 1..{SOURCE_LIMIT} Cavo sources"
                )));
            }
            sources.push(input.string()?);
            Ok(())
        })?;
        Ok(sources)
    }

    fn dependency(&mut self) -> Result<Dependency, String> {
        if !self.take("{") {
            return Err(
                self.error("dependencies require { path = ... } or { git = ..., rev = ... }")
            );
        }
        let mut fields = BTreeMap::new();
        self.delimited("}", |input| {
            let key = input.assignment()?;
            if fields.insert(key, input.string()?).is_some() {
                return Err(input.error("duplicate dependency member"));
            }
            Ok(())
        })?;
        dependency(fields).map_err(|error| self.error(error))
    }

    fn string(&mut self) -> Result<String, String> {
        let mut chars = self.rest.char_indices();
        let Some((_, quote @ ('"' | '\''))) = chars.next() else {
            return Err(self.error("manifest value must be a quoted string"));
        };
        while let Some((index, ch)) = chars.next() {
            if ch == quote {
                let (quoted, rest) = self.rest.split_at(index + 1);
                let value = decode_string(quoted, quote).map_err(|error| self.error(&error))?;
                self.rest = rest;
                return Ok(value);
            }
            if matches!(ch, '\r' | '\n')
                || quote == '"'
                    && ch == '\\'
                    && !chars
                        .next()
                        .is_some_and(|(_, next)| !matches!(next, '\r' | '\n'))
            {
                break;
            }
        }
        Err(self.error("unterminated manifest string"))
    }
}

fn decode_string(text: &str, quote: char) -> Result<String, String> {
    if quote == '\'' {
        let value = &text[1..text.len() - 1];
        if value
            .bytes()
            .any(|byte| byte.is_ascii_control() && byte != b'\t')
        {
            return Err("control character in manifest string".into());
        }
        return Ok(value.into());
    }
    match json::parse_bounded(text, MANIFEST_BYTES, 1)? {
        Json::String(value) => Ok(value),
        _ => Err("manifest value must be a quoted string".into()),
    }
}
