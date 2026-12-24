//! The relink path a link took, as tests read it from `--stats`.

pub mod failure;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Verdict {
    /// The output already stood for the inputs.
    Null,
    /// The output was patched in place.
    Patch,
    /// Changed objects were laid out again within the output.
    Replace,
    /// The link ran in full.
    Full,
}

impl Verdict {
    /// The relink path a `--stats` diagnostic reports.
    pub fn reported(stderr: &str) -> Self {
        // ELF's re-placing patch reports its own phase.
        if stderr.contains("replace-link") {
            return Self::Replace;
        }
        if stderr.contains("patch-link") {
            // PE's re-placing patch reports its own phase when it succeeds, and
            // another when it wrote the edit where the old bytes were after all.
            let replaced = stderr.contains(" pe-replace:") && !stderr.contains(" pe-narrow:");
            if replaced { Self::Replace } else { Self::Patch }
        } else if stderr.contains("null-link") {
            Self::Null
        } else {
            Self::Full
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Null => "null",
            Self::Patch => "patch",
            Self::Replace => "replace",
            Self::Full => "full",
        }
    }
}

impl std::fmt::Display for Verdict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

#[cfg(test)]
mod tests {
    use super::Verdict;

    #[test]
    fn a_narrow_patch_is_in_place() {
        assert_eq!(
            Verdict::reported("bald: pe-narrow: 1 ms\nbald: pe-replace: 1 ms\nbald: patch-link: 2 ms"),
            Verdict::Patch
        );
        assert_eq!(Verdict::reported("bald: pe-replace: 1 ms\nbald: patch-link: 2 ms"), Verdict::Replace);
    }
}
