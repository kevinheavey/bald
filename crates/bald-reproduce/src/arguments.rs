//! Borrow the argument groups consumed by the selected parser. A replay can
//! rewrite a whole group or one of its values without redispatching a value.
use super::ResponseSyntax;
use bald_driver_options::{Driver, scan};

pub(super) enum Group<'a, 'arg> {
    Words { head: &'arg str, values: &'a [&'arg str] },
    LiteralTail(&'a [&'arg str]),
}

/// Take the next option with the separate words that it owns. A delimiter that
/// no option owns takes everything after it.
fn next_group<'a, 'arg>(
    words: &mut &'a [&'arg str],
    delimiter: bool,
    count: impl FnOnce(&str, Option<&str>) -> usize,
) -> Option<Group<'a, 'arg>> {
    let (&head, rest) = words.split_first()?;
    if delimiter && head == "--" {
        *words = &[];
        return Some(Group::LiteralTail(rest));
    }
    let (values, remaining) = rest.split_at(count(head, rest.first().copied()).min(rest.len()));
    *words = remaining;
    Some(Group::Words { head, values })
}

impl ResponseSyntax {
    /// Replace a searched binary with its selected spelling. Keep option values
    /// and literal words after the delimiter out of the search order.
    pub fn pin_inputs(self, argv: &[&str], lld: bool, mut take: impl FnMut(&str) -> Option<String>) -> Vec<String> {
        let mut args = Vec::new();
        let mut remaps = Vec::new();
        for group in self.groups(argv) {
            let (head, values) = match group {
                Group::Words { head, values } => (head, values),
                Group::LiteralTail(rest) => ("--", rest),
            };
            let name = match head {
                "-l" | "--library" | "-library" => values.first().copied(),
                _ if values.is_empty() => head
                    .strip_prefix("--library=")
                    .or_else(|| head.strip_prefix("-library="))
                    .or_else(|| head.strip_prefix("-l")),
                _ => None,
            };
            if let Some(path) = name.and_then(&mut take) {
                args.push(path);
            } else {
                // LLD applies even later remaps to earlier files. Emit those before the archive's overrides.
                let out = if lld && head.starts_with("--remap-inputs") { &mut remaps } else { &mut args };
                out.push(head.to_owned());
                out.extend(values.iter().map(|arg| (*arg).to_owned()));
            }
        }
        remaps.extend(args);
        remaps
    }

    pub(super) fn groups<'a, 'arg>(self, mut words: &'a [&'arg str]) -> impl Iterator<Item = Group<'a, 'arg>> + Clone {
        let delimiter = matches!(self, Self::Wasm | Self::Linker { driver: Driver::Native, .. });
        std::iter::from_fn(move || {
            next_group(&mut words, delimiter, |head, next| match self {
                Self::Linker { driver, .. } => scan::operand_count(driver, head, next),
                Self::Wasm => usize::from(bald_args_spelling::wasm::separate_value(head)),
            })
        })
    }
}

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

#[cfg(test)]
mod tests {
    use super::{Group, MachOOperands, ResponseSyntax};
    use bald_driver_options::Driver;
    use std::collections::BTreeSet;

    fn split<'a>(syntax: ResponseSyntax, words: &[&'a str]) -> Vec<Vec<&'a str>> {
        let group = |group| match group {
            Group::Words { head, values } => [&[head], values].concat(),
            Group::LiteralTail(rest) => [&["tail"], rest].concat(),
        };
        syntax.groups(words).map(group).collect()
    }

    #[test]
    fn output_and_search_operands_may_look_like_options() {
        let choices = ["--", "--reproduce", "-L", "-filelist", "--rsp-quoting", "-o", ""];
        for driver in [Driver::Elf, Driver::Gnu, Driver::GnuPe, Driver::Macho, Driver::Mingw] {
            let syntax = ResponseSyntax::Linker { driver, coff_output: false };
            for output in choices {
                for directory in choices {
                    assert_eq!(
                        split(syntax, &["-o", output, "-L", directory]),
                        [["-o", output], ["-L", directory]],
                        "{driver:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn wasm_literal_tail_starts_at_the_first_unclaimed_delimiter() {
        let choices = ["--", "--reproduce", "--rsp-quoting", "-L", "-o", "file"];
        for operand in choices {
            for file in choices {
                assert_eq!(
                    split(ResponseSyntax::Wasm, &["--export-if-defined", operand, "--", file, "--reproduce"]),
                    [vec!["--export-if-defined", operand], vec!["tail", file, "--reproduce"]]
                );
            }
        }
    }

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
