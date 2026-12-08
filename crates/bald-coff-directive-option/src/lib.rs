//! The MSVC linker options a `.drectve` section may give.

/// A `.drectve` option, which its section spells in any case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectiveOption {
    Include,
    Export,
    AlternateName,
    DefaultLib,
    NoDefaultLib,
    FailIfMismatch,
    ManifestDependency,
    Section,
    Merge,
    DisallowLib,
    Entry,
    Subsystem,
    Stack,
    Release,
    ExcludeSymbols,
    AlignComm,
    EditAndContinue,
    GuardSym,
    ThrowingNew,
    InferAsanLibs,
    /// `/INCREMENTAL[:NO]` from `#pragma comment(linker, ...)`, which
    /// link.exe accepts; the command line alone decides incremental linking.
    Incremental,
    Heap,
    Attr,
}

impl DirectiveOption {
    const ALL: [Self; 23] = [
        Self::Include,
        Self::Export,
        Self::AlternateName,
        Self::DefaultLib,
        Self::NoDefaultLib,
        Self::FailIfMismatch,
        Self::ManifestDependency,
        Self::Section,
        Self::Merge,
        Self::DisallowLib,
        Self::Entry,
        Self::Subsystem,
        Self::Stack,
        Self::Release,
        Self::ExcludeSymbols,
        Self::AlignComm,
        Self::EditAndContinue,
        Self::GuardSym,
        Self::ThrowingNew,
        Self::InferAsanLibs,
        Self::Incremental,
        Self::Heap,
        Self::Attr,
    ];

    /// The option's name, lowercase.
    pub const fn name(self) -> &'static [u8] {
        match self {
            Self::Include => b"include",
            Self::Export => b"export",
            Self::AlternateName => b"alternatename",
            Self::DefaultLib => b"defaultlib",
            Self::NoDefaultLib => b"nodefaultlib",
            Self::FailIfMismatch => b"failifmismatch",
            Self::ManifestDependency => b"manifestdependency",
            Self::Section => b"section",
            Self::Merge => b"merge",
            Self::DisallowLib => b"disallowlib",
            Self::Entry => b"entry",
            Self::Subsystem => b"subsystem",
            Self::Stack => b"stack",
            Self::Release => b"release",
            Self::ExcludeSymbols => b"exclude-symbols",
            Self::AlignComm => b"aligncomm",
            Self::EditAndContinue => b"editandcontinue",
            Self::GuardSym => b"guardsym",
            Self::ThrowingNew => b"throwingnew",
            Self::InferAsanLibs => b"inferasanlibs",
            Self::Incremental => b"incremental",
            Self::Heap => b"heap",
            Self::Attr => b"attr",
        }
    }

    /// Whether a directive's `name` spells this option.
    #[inline]
    pub fn is(self, name: &[u8]) -> bool {
        name.eq_ignore_ascii_case(self.name())
    }

    /// The directive `/OPTION:value`, as the linker writes the ones it makes.
    pub fn spell(self, value: impl AsRef<[u8]>) -> Vec<u8> {
        [b"/", self.name(), b":", value.as_ref()].concat()
    }

    /// [`DirectiveOption::spell`] for a value that is text.
    pub fn spell_str(self, value: &str) -> String {
        // The names are ASCII, so the bytes stay UTF-8.
        String::from_utf8(self.spell(value)).expect("an ASCII option name")
    }

    /// The option a directive's `name` spells, if it is one of these.
    pub fn of(name: &[u8]) -> Option<Self> {
        Self::ALL.into_iter().find(|option| option.is(name))
    }

    /// The options `names` give, as [`DirectiveOption::mask`] bits; a
    /// name that is no option sets the top bit. A run of one name, as
    /// rustc writes its `-exclude-symbols`, is matched once.
    pub fn mask_of<'n>(names: impl IntoIterator<Item = &'n [u8]>) -> u32 {
        let (mut mask, mut previous) = (0, None);
        for name in names {
            if previous != Some(name) {
                mask |= Self::of(name).map_or(1 << 31, Self::mask);
                previous = Some(name);
            }
        }
        mask
    }

    /// This option's bit in [`DirectiveOption::mask_of`].
    pub const fn mask(self) -> u32 {
        1 << self as u32
    }
}

#[cfg(test)]
mod tests {
    use super::DirectiveOption;

    #[test]
    fn mask_of_reads_each_name_in_any_case_and_marks_unknown_ones() {
        let names = [&b"exclude-symbols"[..], b"exclude-symbols", b"DEFAULTLIB", b"exclude-symbols", b"bogus"];
        let mask = DirectiveOption::mask_of(names);
        assert_eq!(mask, DirectiveOption::ExcludeSymbols.mask() | DirectiveOption::DefaultLib.mask() | 1 << 31);
        assert_eq!(mask & DirectiveOption::Include.mask(), 0);
        assert_eq!(DirectiveOption::mask_of([]), 0);
    }
}
