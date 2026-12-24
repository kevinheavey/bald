//! What the link does with one name that nothing defines, apart from the texts.
use bald_args_elf::{UndefAction, Unresolved};
use bald_input_types::FileId;
use bald_resolve_types::StrongReference;

/// A forced root affects extraction but is not itself a diagnostic site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DiagnosticOrigin {
    File(FileId),
    Expression,
}
impl DiagnosticOrigin {
    fn from_reference(reference: StrongReference, live_file: Option<usize>) -> Option<Self> {
        match reference {
            StrongReference::Forced => live_file.map(|file| Self::File(FileId::from_usize_unchecked(file))),
            StrongReference::File(file) => Some(Self::File(file)),
            StrongReference::Expression => Some(Self::Expression),
        }
    }
}

/// The options that decide.
pub(crate) struct Policy {
    pub ld_lld: bool,
    pub gc_sections: bool,
    pub shared: bool,
    pub unresolved: Unresolved,
    pub action: UndefAction,
}

pub(crate) struct Name {
    pub visibility: u8,
    /// It has an `@VERSION`.
    pub versioned: bool,
    /// `--ignore-unresolved-symbol` names it.
    pub ignored: bool,
}

/// The relocations that name it.
pub(crate) struct Uses {
    /// A file with one in a section that stays.
    pub live: Option<usize>,
    /// There is one in a section that COMDAT selection discarded.
    pub discarded: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Verdict {
    /// The link does not mention it.
    Accepted,
    /// The file that needed it has no use of it left.
    Dropped,
    /// This file uses it, but no reference was recorded as strong.
    Unrooted(usize),
    /// `UndefAction::Fail` stops the link.
    Undefined { origin: DiagnosticOrigin, action: UndefAction },
}

pub(crate) fn judge(policy: &Policy, name: &Name, uses: &Uses, reference: Option<StrongReference>) -> Verdict {
    let Some(reference) = reference else {
        return match uses.live {
            Some(file) => Verdict::Unrooted(file),
            None => Verdict::Accepted,
        };
    };
    // A plain -u only roots extraction and collection; ld and mold leave
    // an unsatisfied one undefined without complaint. A live reference
    // from an object is still one, as in ld and lld.
    let Some(origin) = DiagnosticOrigin::from_reference(reference, uses.live) else { return Verdict::Accepted };
    let in_object = matches!(origin, DiagnosticOrigin::File(_));
    let default_visibility = name.visibility == 0;
    if in_object && uses.live.is_none() && (default_visibility || policy.ld_lld || policy.gc_sections || uses.discarded)
    {
        return Verdict::Dropped;
    }
    let action = policy.action.diagnostic(policy.ld_lld);
    if !default_visibility {
        // No option of GNU ld waives these, and only a report of LLD's does.
        let warns = policy.ld_lld && policy.action == UndefAction::ReportOnly;
        return Verdict::Undefined { origin, action: if warns { action } else { UndefAction::Fail } };
    }
    // A shared library cannot record an unprovided version requirement.
    if policy.shared && name.versioned {
        return Verdict::Undefined { origin, action: UndefAction::Fail };
    }
    let ignored = match policy.unresolved {
        Unresolved::IgnoreAll => true,
        Unresolved::IgnoreInObjectFiles => in_object,
        Unresolved::Default | Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs => false,
    };
    if ignored || name.ignored { Verdict::Accepted } else { Verdict::Undefined { origin, action } }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostics_require_an_actual_origin() {
        use DiagnosticOrigin::{Expression, File};
        let from_reference = DiagnosticOrigin::from_reference;
        let original = FileId::from_usize_unchecked(7);
        assert_eq!(from_reference(StrongReference::Forced, None), None);
        assert_eq!(from_reference(StrongReference::Forced, Some(7)), Some(File(original)));
        assert_eq!(from_reference(StrongReference::File(original), Some(1)), Some(File(original)));
        assert_eq!(from_reference(StrongReference::Expression, Some(1)), Some(Expression));
    }
}
