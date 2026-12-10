//! Side outputs whose default filename appends a suffix to the final image path.
use std::borrow::Cow;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Default)]
pub enum SideOutput {
    #[default]
    Disabled,
    BesideImage,
    Named(PathBuf),
}

impl SideOutput {
    /// A time-trace request replaces any previous destination. Both a bare
    /// flag and an empty operand request the default path.
    pub fn set_trace(&mut self, name: &str) {
        *self = if name.is_empty() { Self::BesideImage } else { Self::Named(name.into()) };
    }

    /// A bare separate-debug-file flag enables the file and keeps an explicit name.
    pub fn enable(&mut self) {
        if matches!(self, Self::Disabled) {
            *self = Self::BesideImage;
        }
    }

    pub fn enabled(&self) -> bool {
        !matches!(self, Self::Disabled)
    }

    /// A borrowed lookup leaves an explicit name in place for later relinks.
    pub fn path<'a>(&'a self, image: &Path, suffix: &str) -> Option<Cow<'a, Path>> {
        match self {
            Self::Disabled => None,
            Self::BesideImage => Some(Cow::Owned(beside(image, suffix))),
            Self::Named(path) => Some(Cow::Borrowed(path)),
        }
    }

    /// The native backend takes ownership of an explicit name without copying it.
    pub fn into_path(self, image: &Path, suffix: &str) -> Option<PathBuf> {
        match self {
            Self::Disabled => None,
            Self::BesideImage => Some(beside(image, suffix)),
            Self::Named(path) => Some(path),
        }
    }
}

pub fn beside(image: &Path, suffix: &str) -> PathBuf {
    let mut name = image.as_os_str().to_owned();
    name.push(suffix);
    name.into()
}
