use crate::native;
use std::fmt;

#[derive(Clone, Debug)]
pub(in crate::driver) enum BuildError {
    Retry(String),
    Native(Box<native::Error>),
}

pub(in crate::driver::incremental) type BuildResult<T> = Result<T, BuildError>;

impl BuildError {
    pub(super) fn is_terminal(&self) -> bool {
        matches!(self, Self::Native(_))
    }
}

impl From<native::Error> for BuildError {
    fn from(error: native::Error) -> Self {
        if error.may_need_wider_unit() {
            Self::Retry(format!("{}: {}", error.code, error.message))
        } else {
            Self::Native(Box::new(error))
        }
    }
}

// Source preparation runs against a restricted view. Its errors request a
// wider check that can reproduce source diagnostics with the original inputs.
impl From<String> for BuildError {
    fn from(reason: String) -> Self {
        Self::Retry(reason)
    }
}

impl From<&str> for BuildError {
    fn from(reason: &str) -> Self {
        Self::Retry(reason.into())
    }
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Retry(reason) => f.write_str(reason),
            Self::Native(error) => write!(f, "{}: {}", error.code, error.message),
        }
    }
}
