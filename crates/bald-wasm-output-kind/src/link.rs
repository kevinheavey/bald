//! Checks which output requests can coexist once the driver proceeds to link.
use super::{OutputKind, Requests, table};
use std::borrow::Cow;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Strip {
    #[default]
    None,
    Debug,
    All,
}

impl Strip {
    pub fn strip_debug(&mut self) {
        if *self == Self::None {
            *self = Self::Debug;
        }
    }
}

/// Compression changes code offsets. It is only valid when debug information
/// has been stripped.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Sections {
    #[default]
    Keep,
    StripDebug {
        compress: bool,
    },
    StripAll {
        compress: bool,
    },
}

impl Sections {
    pub fn strips_all(self) -> bool {
        matches!(self, Self::StripAll { .. })
    }

    pub fn strips_debug(self) -> bool {
        self != Self::Keep
    }

    pub fn compressed(self) -> bool {
        matches!(self, Self::StripAll { compress: true } | Self::StripDebug { compress: true })
    }
}

#[derive(Clone, Copy, Default, Debug)]
pub struct LinkOptions<'a> {
    pub strip: Strip,
    pub compress: bool,
    pub missing_output: bool,
    /// Last entry operand. No operand inherits the output default. An empty
    /// operand (including `--no-entry`) explicitly disables it.
    pub entry: Option<&'a str>,
    pub gc: Option<bool>,
    pub force_undefined: bool,
    pub shared_memory: bool,
    pub global_base: bool,
    pub table_base: bool,
}

pub struct Validated {
    pub kind: OutputKind,
    pub gc: bool,
    pub entry: Option<Cow<'static, str>>,
    pub sections: Sections,
    pub table: table::Policy,
}

#[derive(Debug)]
pub struct Errors<'a> {
    options: LinkOptions<'a>,
    output: Requests,
    table_conflict: bool,
}

impl<'a> LinkOptions<'a> {
    fn names_entry(&self) -> bool {
        self.entry.is_some_and(|name| !name.is_empty())
    }

    fn collects(&self, output: Requests) -> bool {
        self.gc.unwrap_or(!output.relocatable)
    }

    pub fn validate(self, output: Requests, table: table::Configured) -> Result<Validated, Errors<'a>> {
        let sections = match self.strip {
            Strip::None if self.compress => None,
            Strip::None => Some(Sections::Keep),
            Strip::Debug => Some(Sections::StripDebug { compress: self.compress }),
            Strip::All => Some(Sections::StripAll { compress: self.compress }),
        };
        let kind = output.resolve();
        let table = table.for_link();
        let gc = self.collects(output);
        let invalid_partial = output.relocatable
            && (self.names_entry()
                || gc
                || self.compress
                || self.force_undefined
                || self.shared_memory
                || self.global_base);
        let invalid_base = output.prefer_shared_libraries() && (self.global_base || self.table_base);
        match (kind, sections, table) {
            (Ok(kind), Some(sections), Ok(table)) if !(self.missing_output || invalid_partial || invalid_base) => {
                let entry = match self.entry {
                    Some(name) => (!name.is_empty()).then(|| Cow::Owned(name.to_owned())),
                    None => kind.default_entry().map(Cow::Borrowed),
                };
                Ok(Validated { kind, sections, table, entry, gc })
            }
            _ => Err(Errors { options: self, output, table_conflict: table.is_err() }),
        }
    }
}

impl Errors<'_> {
    fn rules(self) -> [(bool, &'static str); 13] {
        let opts = self.options;
        let output = self.output;
        let reloc = output.relocatable;
        let pic = output.prefer_shared_libraries();
        [
            (
                opts.compress && opts.strip == Strip::None,
                "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all",
            ),
            (output.shared && output.pie, "-shared and -pie may not be used together"),
            (opts.missing_output, "no output file specified"),
            (self.table_conflict, "--import-table and --export-table may not be used together"),
            (reloc && opts.names_entry(), "entry point specified for relocatable output file"),
            (reloc && opts.collects(output), "-r and --gc-sections may not be used together"),
            (reloc && opts.compress, "-r -and --compress-relocations may not be used together"),
            (reloc && opts.force_undefined, "-r -and --undefined may not be used together"),
            (reloc && output.pie, "-r and -pie may not be used together"),
            (reloc && opts.shared_memory, "-r and --shared-memory may not be used together"),
            (reloc && opts.global_base, "-r and --global-base may not by used together"),
            (pic && opts.global_base, "--global-base may not be used with -shared/-pie"),
            (pic && opts.table_base, "--table-base may not be used with -shared/-pie"),
        ]
    }

    pub fn messages(self) -> impl Iterator<Item = &'static str> {
        Self::with_workers(Some(self), std::iter::empty())
    }

    /// wasm-ld checks worker operands after debug compression and before output conflicts.
    pub fn with_workers<T: From<&'static str>>(
        errors: Option<Self>,
        workers: impl Iterator<Item = T>,
    ) -> impl Iterator<Item = T> {
        let mut rules = errors.map(Self::rules).unwrap_or([(false, ""); 13]).into_iter();
        let message = |(applies, text): (bool, &'static str)| applies.then(|| T::from(text));
        rules.next().and_then(message).into_iter().chain(workers).chain(rules.filter_map(message))
    }
}

#[cfg(kani)]
mod proofs;
