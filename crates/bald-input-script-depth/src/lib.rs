//! Active implicit-script identities, separate from reusable scripts or siblings.
#![forbid(unsafe_code)]
use anyhow::{Context, Result, ensure};
use bald_par::Mutex;
use rustc_hash::FxHashSet;
use std::path::{Path, PathBuf};

/// The most scripts one input may expand. Scripts that each name the next one
/// twice would otherwise double them with every level.
const MAX_EXPANSIONS: usize = 100_000;

/// The scripts open now, and how many were opened.
#[derive(Default)]
pub struct Active(Mutex<(FxHashSet<PathBuf>, usize)>);

impl Active {
    /// Open the script `path`: a name alone if its text is `held` in memory.
    pub fn enter(&self, path: &Path, held: bool) -> Result<Guard<'_>> {
        let path = if held { Ok(path.to_owned()) } else { path.canonicalize() }
            .or_else(|error| {
                // Procfs pipe descriptors have no canonical filesystem path.
                if path.metadata().is_ok_and(|m| !m.is_file()) { Ok(path.to_owned()) } else { Err(error) }
            })
            .with_context(|| format!("opening script {}", path.display()))?;
        let (inserted, opened) = self.0.with(|(active, opened)| {
            *opened += 1;
            (active.insert(path.clone()), *opened)
        });
        ensure!(inserted, "implicit linker script cycle at {}", path.display());
        ensure!(
            opened <= MAX_EXPANSIONS,
            "implicit linker scripts name each other over {MAX_EXPANSIONS} times, at {}",
            path.display()
        );
        Ok(Guard { active: self, path })
    }
}

pub struct Guard<'a> {
    active: &'a Active,
    path: PathBuf,
}
impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.active.0.with(|(active, _)| active.remove(&self.path));
    }
}

#[cfg(test)]
mod tests {
    use super::Active;
    #[test]
    fn an_active_file_is_a_cycle_but_a_later_sibling_is_not() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("script");
        std::fs::write(&path, b"INPUT(x)").unwrap();
        let active = Active::default();
        let guard = active.enter(&path, false).unwrap();
        assert!(active.enter(&dir.path().join("./script"), false).is_err());
        drop(guard);
        assert!(active.enter(&path, false).is_ok());
    }

    #[test]
    fn a_script_in_memory_needs_no_file_and_can_be_a_cycle() {
        let active = Active::default();
        let path = std::path::Path::new("no/such/script");
        assert!(active.enter(path, false).is_err());
        let _guard = active.enter(path, true).unwrap();
        assert!(active.enter(path, true).is_err());
    }

    #[test]
    fn the_scripts_of_one_input_have_a_limit() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("script");
        std::fs::write(&path, b"INPUT(x)").unwrap();
        let active = Active::default();
        for _ in 0..super::MAX_EXPANSIONS {
            active.enter(&path, false).unwrap();
        }
        let error = active.enter(&path, false).err().unwrap().to_string();
        assert!(error.contains("over 100000 times"), "{error}");
        assert!(Active::default().enter(&path, false).is_ok());
    }
}
