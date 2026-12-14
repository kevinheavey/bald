//! Borrow the argument groups consumed by the selected parser. A replay can
//! rewrite a whole group or one of its values without redispatching a value.
use super::ResponseSyntax;
use bald_driver_options::{Driver, scan};

pub(super) enum Group<'a, 'arg> {
    Words { head: &'arg str, values: &'a [&'arg str] },
    LiteralTail(&'a [&'arg str]),
}

impl ResponseSyntax {
    pub(super) fn groups<'a, 'arg>(self, mut words: &'a [&'arg str]) -> impl Iterator<Item = Group<'a, 'arg>> + Clone {
        std::iter::from_fn(move || {
            let (&head, rest) = words.split_first()?;
            if head == "--" && matches!(self, Self::Wasm | Self::Linker { driver: Driver::Native, .. }) {
                words = &[];
                return Some(Group::LiteralTail(rest));
            }
            let count = match self {
                Self::Linker { driver, .. } => scan::operand_count(driver, head, rest.first().copied()),
                Self::Wasm => usize::from(bald_args_spelling::wasm::separate_value(head)),
            };
            let (values, remaining) = rest.split_at(count.min(rest.len()));
            words = remaining;
            Some(Group::Words { head, values })
        })
    }
}

#[cfg(kani)]
mod proofs;

/// The separate operands of Mach-O options taking two or more words.
/// Only the final file in a section-input triple is relocated in the archive.
#[derive(Clone, Copy)]
pub(super) enum MachOOperands {
    Literals,
    SectionInput,
}

impl MachOOperands {
    pub(super) fn for_option(head: &str) -> Option<Self> {
        match head {
            "-sectcreate" | "-segcreate" | "-sectorder" => Some(Self::SectionInput),
            "-add_empty_section"
            | "-alias"
            | "-move_to_ro_segment"
            | "-move_to_rw_segment"
            | "-platform_version"
            | "-rename_section"
            | "-rename_segment"
            | "-sectalign"
            | "-section_order"
            | "-sectobjectsymbols"
            | "-seg_page_size"
            | "-segaddr"
            | "-segprot" => Some(Self::Literals),
            _ => None,
        }
    }

    pub(super) fn replay<'a>(self, index: usize, value: &'a str, relocate: impl FnOnce(&'a str) -> &'a str) -> &'a str {
        match self {
            Self::SectionInput if index == 2 => relocate(value),
            Self::Literals | Self::SectionInput => value,
        }
    }
}

impl Group<'_, '_> {
    #[inline(always)]
    pub(super) fn for_response(&self) -> bool {
        let Self::Words { head, .. } = *self else { return true };
        // A `--cache` path belongs to the original build: a replay that kept
        // it would read and rewrite that build's cache, outside the archive
        // (and the reference linkers refuse it). The cache never changes
        // what a link writes.
        !(matches!(
            head,
            "--rsp-quoting"
                | "-rsp-quoting"
                | "--reproduce"
                | "-reproduce"
                | "--repro"
                | "-repro"
                | "--chroot"
                | "-chroot"
                | "--cache"
        ) || ["--rsp-quoting=", "-rsp-quoting=", "--reproduce=", "-reproduce=", "--chroot=", "-chroot=", "--cache="]
            .iter()
            .any(|prefix| head.starts_with(prefix))
            || super::lld_link_reproduce(head))
    }
}

#[cfg(kani)]
mod cache {
    include!("../tests/kani/cache.rs");
}

#[cfg(test)]
mod tests {
    use super::MachOOperands;
    use std::collections::BTreeSet;

    #[test]
    fn every_compound_macho_option_declares_its_replay_policy() {
        let schema = include_str!("../../bald-driver-options/src/macho.txt");
        let mut section_inputs = BTreeSet::new();
        for line in schema.lines().filter(|line| !line.starts_with('#')) {
            let Some((kind, name)) = line.split_once(' ') else { continue };
            let policy = MachOOperands::for_option(name);
            assert_eq!(policy.is_some(), matches!(kind, "6" | "7" | "8"), "{line}");
            if matches!(policy, Some(MachOOperands::SectionInput)) {
                assert_eq!(kind, "7", "{line}");
                section_inputs.insert(name);
            }
        }
        assert_eq!(section_inputs, BTreeSet::from(["-sectcreate", "-sectorder", "-segcreate"]));
    }
}
