//! Side outputs whose default filename depends on the final image path.
use std::borrow::Cow;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Default)]
pub struct SideOutput(Destination);

#[derive(Clone, Debug, Default)]
enum Destination {
    #[default]
    Disabled,
    BesideImage,
    Named(PathBuf),
}

impl SideOutput {
    /// A bare flag or empty operand replaces any earlier name with the default.
    pub fn set_name(&mut self, name: &str) {
        self.0 = if name.is_empty() { Destination::BesideImage } else { Destination::Named(name.into()) };
    }

    pub fn enabled(&self) -> bool {
        !matches!(self.0, Destination::Disabled)
    }

    /// Wasm can look up the trace for a relink while retaining a named path.
    pub fn trace_path(&self, image: &Path) -> Option<Cow<'_, Path>> {
        match &self.0 {
            Destination::Disabled => None,
            Destination::BesideImage => Some(Cow::Owned(default_trace(image))),
            Destination::Named(path) => Some(Cow::Borrowed(path)),
        }
    }

    pub fn into_trace(self, image: &Path) -> Option<PathBuf> {
        match self.0 {
            Destination::Disabled => None,
            Destination::BesideImage => Some(default_trace(image)),
            Destination::Named(path) => Some(path),
        }
    }

    /// The final image is already under the chroot. Only an explicit debug
    /// path needs rebasing before it goes to the writer.
    pub fn into_debug(self, image: &Path, rebase: impl FnOnce(&mut PathBuf)) -> Option<PathBuf> {
        match self.0 {
            Destination::Disabled => None,
            Destination::BesideImage => Some(beside(image, ".dbg")),
            Destination::Named(mut path) => {
                rebase(&mut path);
                Some(path)
            }
        }
    }
}

fn default_trace(image: &Path) -> PathBuf {
    // LLVM uses "out" for a stream image. "./-" names a regular file.
    let base = if image.as_os_str() == "-" { Path::new("out") } else { image };
    beside(base, ".time-trace.json")
}

pub fn beside(image: &Path, suffix: &str) -> PathBuf {
    let mut name = image.as_os_str().to_owned();
    name.push(suffix);
    name.into()
}
