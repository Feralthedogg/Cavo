use crate::{packages, syntax::token::Keyword};
use std::{
    ffi::OsString,
    fs::{self, OpenOptions},
    io::{self, ErrorKind, Write},
    path::{Component, Path, PathBuf},
};

const NEW_USAGE: &str = "Usage: cavoite new [--bin|--lib] [--name NAME] DIR";
const INIT_USAGE: &str = "Usage: cavoite init [--bin|--lib] [--name NAME] [DIR]";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Command {
    New,
    Init,
}

impl Command {
    fn usage(self) -> &'static str {
        match self {
            Self::New => NEW_USAGE,
            Self::Init => INIT_USAGE,
        }
    }

    fn verb(self) -> &'static str {
        match self {
            Self::New => "created",
            Self::Init => "initialized",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Template {
    Bin,
    Lib,
}

impl Template {
    fn label(self) -> &'static str {
        match self {
            Self::Bin => "binary",
            Self::Lib => "library",
        }
    }
}

struct Options {
    directory: PathBuf,
    template: Template,
    name: Option<String>,
}

enum Parsed {
    Help,
    Run(Options),
}

enum ParseError {
    Usage,
    Message(String),
}

pub(super) fn run(
    command: Command,
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let options = match parse(command, arguments) {
        Ok(Parsed::Help) => {
            writeln!(output, "{}", command.usage())?;
            return Ok(0);
        }
        Ok(Parsed::Run(options)) => options,
        Err(ParseError::Usage) => {
            writeln!(error, "{}", command.usage())?;
            return Ok(2);
        }
        Err(ParseError::Message(message)) => {
            writeln!(error, "cavoite: {message}")?;
            return Ok(2);
        }
    };
    let name = match resolve_name(&options.directory, options.name.as_deref()) {
        Ok(name) => name,
        Err(message) => {
            writeln!(error, "cavoite: {message}")?;
            return Ok(2);
        }
    };
    let files = template_files(options.template, &name);
    if let Err(message) = write_project(command, &options.directory, &files) {
        writeln!(error, "cavoite: {message}")?;
        return Ok(2);
    }
    writeln!(
        output,
        "{} {} package `{name}` in {}",
        command.verb(),
        options.template.label(),
        options.directory.display()
    )?;
    Ok(0)
}

#[derive(Default)]
struct Builder {
    directory: Option<PathBuf>,
    template: Option<Template>,
    name: Option<String>,
    literal: bool,
}

impl Builder {
    fn set_template(&mut self, next: Template) -> Result<(), ParseError> {
        if self.template.is_some_and(|current| current != next) {
            return Err(ParseError::Message(
                "cannot specify both --bin and --lib".into(),
            ));
        }
        self.template = Some(next);
        Ok(())
    }

    fn set_name(&mut self, value: &OsString) -> Result<(), ParseError> {
        if self.name.is_some() {
            return Err(ParseError::Message("duplicate --name option".into()));
        }
        let text = value
            .to_str()
            .ok_or_else(|| ParseError::Message("package name must be valid UTF-8".into()))?;
        self.name = Some(text.to_owned());
        Ok(())
    }

    fn set_directory(&mut self, value: &OsString) -> Result<(), ParseError> {
        if value.is_empty() || self.directory.is_some() {
            return Err(ParseError::Usage);
        }
        self.directory = Some(PathBuf::from(value));
        Ok(())
    }

    fn finish(self, command: Command) -> Result<Options, ParseError> {
        let directory = match (self.directory, command) {
            (Some(directory), _) => directory,
            (None, Command::Init) => PathBuf::from("."),
            (None, Command::New) => return Err(ParseError::Usage),
        };
        Ok(Options {
            directory,
            template: self.template.unwrap_or(Template::Bin),
            name: self.name,
        })
    }
}

fn parse(command: Command, arguments: &[OsString]) -> Result<Parsed, ParseError> {
    let mut builder = Builder::default();
    let mut iter = arguments.iter();
    while let Some(argument) = iter.next() {
        if builder.literal {
            builder.set_directory(argument)?;
            continue;
        }
        match argument.to_str() {
            Some("--help" | "-h") => return Ok(Parsed::Help),
            Some("--") => builder.literal = true,
            Some("--bin") => builder.set_template(Template::Bin)?,
            Some("--lib") => builder.set_template(Template::Lib)?,
            Some("--name") => {
                let value = iter.next().ok_or(ParseError::Usage)?;
                builder.set_name(value)?;
            }
            Some(flag) if flag.starts_with("--name=") => {
                builder.set_name(&OsString::from(&flag["--name=".len()..]))?;
            }
            _ if argument.as_encoded_bytes().starts_with(b"-") => return Err(ParseError::Usage),
            _ => builder.set_directory(argument)?,
        }
    }
    builder.finish(command).map(Parsed::Run)
}

fn resolve_name(directory: &Path, explicit: Option<&str>) -> Result<String, String> {
    if let Some(name) = explicit {
        validate_name(name, false)?;
        return Ok(name.to_owned());
    }
    let raw = directory_stem(directory)?;
    let normalized = raw.replace('-', "_");
    validate_name(&normalized, true)?;
    Ok(normalized)
}

fn directory_stem(directory: &Path) -> Result<String, String> {
    let absolute = if directory.is_absolute() {
        directory.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|problem| format!("cannot determine current directory: {problem}"))?
            .join(directory)
    };
    let mut normalized = PathBuf::new();
    for component in absolute.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                normalized.pop();
            }
            other => normalized.push(other.as_os_str()),
        }
    }
    let Some(name) = normalized.file_name() else {
        return Err(format!(
            "cannot infer package name from '{}'; pass --name NAME",
            directory.display()
        ));
    };
    name.to_str().map(str::to_owned).ok_or_else(|| {
        format!(
            "directory name '{}' is not valid UTF-8; pass --name NAME",
            directory.display()
        )
    })
}

fn validate_name(name: &str, inferred: bool) -> Result<(), String> {
    let hint = if inferred { "; pass --name NAME" } else { "" };
    if name == "_" || !packages::is_identifier(name) {
        return Err(format!(
            "invalid package name '{name}': expected an ASCII identifier matching [A-Za-z_][A-Za-z0-9_]*{hint}"
        ));
    }
    if Keyword::from_text(name).is_some() || matches!(name, "std" | "Self") {
        return Err(format!(
            "invalid package name '{name}': conflicts with a reserved Cavo name{hint}"
        ));
    }
    Ok(())
}

fn template_files(template: Template, name: &str) -> Vec<(&'static str, String)> {
    let manifest_text =
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"0.1\"\n");
    match template {
        Template::Bin => vec![
            ("Cavo.toml", manifest_text),
            (
                "src/main.cavo",
                format!(
                    "module {name};\nimport std::io;\n\ni32 main() {{\n    _ = io::println(\"hello, {name}\");\n    return 0;\n}}\n"
                ),
            ),
        ],
        Template::Lib => vec![
            ("Cavo.toml", manifest_text),
            (
                "src/lib.cavo",
                format!(
                    "module {name};\n\n@effects(panic) @bounded\npub i32 add(i32 left, i32 right) {{\n    return left + right;\n}}\n"
                ),
            ),
            (
                "tests/basic.cavo",
                format!(
                    "import {name};\n\ni32 main() {{\n    if ({name}::add(2, 3) != 5) {{\n        return 1;\n    }}\n    return 0;\n}}\n"
                ),
            ),
        ],
    }
}

fn write_project(command: Command, root: &Path, files: &[(&str, String)]) -> Result<(), String> {
    let mut guard = Rollback::default();
    match command {
        Command::New => guard.create_new_dir(root)?,
        Command::Init => prepare_init_root(root, files, &mut guard)?,
    }
    for (relative, content) in files {
        let target = root.join(relative);
        if let Some(parent) = target.parent().filter(|parent| *parent != root) {
            guard.ensure_dir(parent)?;
        }
        guard.create_new_file(&target, content.as_bytes())?;
    }
    guard.commit();
    Ok(())
}

fn prepare_init_root(
    root: &Path,
    files: &[(&str, String)],
    guard: &mut Rollback,
) -> Result<(), String> {
    match fs::metadata(root) {
        Ok(meta) if !meta.is_dir() => Err(format!(
            "destination '{}' is not a directory",
            root.display()
        )),
        Ok(_) => ensure_targets_absent(root, files),
        Err(problem) if problem.kind() == ErrorKind::NotFound => guard.create_new_dir(root),
        Err(problem) => Err(format!("cannot access '{}': {problem}", root.display())),
    }
}

fn ensure_targets_absent(root: &Path, files: &[(&str, String)]) -> Result<(), String> {
    for (relative, _) in files {
        let target = root.join(relative);
        match fs::symlink_metadata(&target) {
            Ok(_) => {
                return Err(format!(
                    "refusing to overwrite existing file '{}'",
                    target.display()
                ));
            }
            Err(problem) if problem.kind() == ErrorKind::NotFound => {}
            Err(problem) => {
                return Err(format!("cannot inspect '{}': {problem}", target.display()));
            }
        }
    }
    Ok(())
}

#[derive(Default)]
struct Rollback {
    files: Vec<PathBuf>,
    dirs: Vec<PathBuf>,
    committed: bool,
}

impl Rollback {
    fn create_new_dir(&mut self, path: &Path) -> Result<(), String> {
        match fs::create_dir(path) {
            Ok(()) => {
                self.dirs.push(path.to_path_buf());
                Ok(())
            }
            Err(problem) if problem.kind() == ErrorKind::AlreadyExists => {
                Err(format!("destination '{}' already exists", path.display()))
            }
            Err(problem) => Err(format!("cannot create '{}': {problem}", path.display())),
        }
    }

    fn ensure_dir(&mut self, path: &Path) -> Result<(), String> {
        match fs::metadata(path) {
            Ok(meta) if meta.is_dir() => Ok(()),
            Ok(_) => Err(format!(
                "'{}' exists and is not a directory",
                path.display()
            )),
            Err(problem) if problem.kind() == ErrorKind::NotFound => self.create_new_dir(path),
            Err(problem) => Err(format!("cannot access '{}': {problem}", path.display())),
        }
    }

    fn create_new_file(&mut self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .map_err(|problem| {
                if problem.kind() == ErrorKind::AlreadyExists {
                    format!("refusing to overwrite existing file '{}'", path.display())
                } else {
                    format!("cannot create '{}': {problem}", path.display())
                }
            })?;
        self.files.push(path.to_path_buf());
        file.write_all(bytes)
            .map_err(|problem| format!("cannot write '{}': {problem}", path.display()))
    }

    fn commit(mut self) {
        self.committed = true;
    }
}

impl Drop for Rollback {
    fn drop(&mut self) {
        if self.committed {
            return;
        }
        for file in self.files.iter().rev() {
            let _ = fs::remove_file(file);
        }
        for dir in self.dirs.iter().rev() {
            let _ = fs::remove_dir(dir);
        }
    }
}
