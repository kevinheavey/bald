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
    /// `/ARM64XSAMEADDRESS`, by which Microsoft's C runtime asks that a
    /// function have one address in both views of an ARM64X image.
    Arm64xSameAddress,
}

impl DirectiveOption {
    const ALL: [Self; 24] = [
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
        Self::Arm64xSameAddress,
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
            Self::Arm64xSameAddress => b"arm64xsameaddress",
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
    /// name that is no option sets the top bit.
    pub fn mask_of<'n>(names: impl IntoIterator<Item = &'n [u8]>) -> u32 {
        Self::kinds_of(names).fold(0, |mask, kind| mask | kind.map_or(1 << 31, Self::mask))
    }

    /// The option each of `names` spells. A run of one name, as rustc
    /// writes its `-exclude-symbols`, is matched once.
    pub fn kinds_of<'n>(names: impl IntoIterator<Item = &'n [u8]>) -> impl Iterator<Item = Option<Self>> {
        let mut previous = None;
        names.into_iter().map(move |name| {
            if let Some((_, kind)) = previous.filter(|&(previous, _)| previous == name) {
                return kind;
            }
            let kind = Self::of(name);
            previous = Some((name, kind));
            kind
        })
    }

    /// This option's bit in [`DirectiveOption::mask_of`].
    pub const fn mask(self) -> u32 {
        1 << self as u32
    }
}

/// The option of each directive of a list, so that finding those of one
/// option reads neither the list nor the names: a large link looks for some
/// option in every object a dozen times.
#[derive(Clone, Debug, Default)]
pub struct DirectiveKinds {
    mask: u32,
    /// Each one's `DirectiveOption::ALL` position, or `NO_OPTION`.
    kinds: Box<[u8]>,
}

const NO_OPTION: u8 = u8::MAX;

impl DirectiveKinds {
    pub fn of<'n>(names: impl IntoIterator<Item = &'n [u8]>) -> Self {
        let kinds_of = DirectiveOption::kinds_of(names);
        let mut mask = 0;
        let mut kinds = Vec::with_capacity(kinds_of.size_hint().0);
        for kind in kinds_of {
            mask |= kind.map_or(0, DirectiveOption::mask);
            kinds.push(kind.map_or(NO_OPTION, |kind| kind as u8));
        }
        let kinds = kinds.into_boxed_slice();
        Self { mask, kinds }
    }

    /// Where the list has any of `options` (their masks), in order.
    pub fn positions(&self, options: u32) -> impl Iterator<Item = (usize, DirectiveOption)> + '_ {
        let kinds = if self.mask & options != 0 { &self.kinds[..] } else { &[] };
        kinds.iter().enumerate().filter_map(move |(at, &kind)| {
            let option = *DirectiveOption::ALL.get(usize::from(kind))?;
            (options & option.mask() != 0).then_some((at, option))
        })
    }
}

/// The two sides of a `NAME=VALUE` argument at its first equals sign, unless
/// one of them is empty.
pub fn key_value(argument: &[u8]) -> Option<(&[u8], &[u8])> {
    let equal = argument.iter().position(|&byte| byte == b'=')?;
    let (key, value) = (&argument[..equal], &argument[equal + 1..]);
    (!key.is_empty() && !value.is_empty()).then_some((key, value))
}

/// The name and alignment of an `/ALIGNCOMM` value. LLD reads the base-two
/// logarithm as a C int in any of LLVM's radixes and shifts an int by it, as
/// x86 does: one that leaves no positive alignment has no effect.
pub fn common_alignment(value: &[u8]) -> Option<(&[u8], u64)> {
    let comma = value.iter().rposition(|&byte| byte == b',')?;
    let log2 = bald_args_spelling::numbers::llvm_signed::<0>(std::str::from_utf8(&value[comma + 1..]).ok()?)?;
    aligned(&value[..comma], i32::try_from(log2).ok()?)
}

/// Whether GNU ld, which skips a directive it cannot parse, takes the value.
pub fn gnu_common_alignment(value: &[u8]) -> bool {
    gnu_alignment(value).is_some()
}

/// The name and alignment as GNU ld reads them.
fn gnu_alignment(value: &[u8]) -> Option<(&[u8], u64)> {
    let comma = value.iter().rposition(|&byte| byte == b',')?;
    let (log2, rest) = bald_args_spelling::numbers::strtoul(std::str::from_utf8(value[comma + 1..].trim_ascii()).ok()?);
    aligned(value[..comma].trim_ascii(), log2.filter(|_| rest.is_empty())? as i32)
}

/// The alignment a link that accepted the directive uses: each linker has
/// already refused or passed over what it cannot parse itself.
pub fn accepted_common_alignment(value: &[u8]) -> Option<(&[u8], u64)> {
    common_alignment(value).or_else(|| gnu_alignment(value))
}

fn aligned(name: &[u8], log2: i32) -> Option<(&[u8], u64)> {
    let name = name.strip_prefix(b"\"").and_then(|name| name.strip_suffix(b"\"")).unwrap_or(name);
    (!name.is_empty()).then_some((name, 1i32.wrapping_shl(log2 as u32).max(1) as u64))
}

#[cfg(test)]
mod tests {
    use super::{DirectiveKinds, DirectiveOption};

    #[test]
    fn kinds_find_each_option_where_its_names_are() {
        assert!(DirectiveOption::ALL.iter().enumerate().all(|(at, &option)| option as usize == at));
        let names: [&[u8]; 6] = [b"INCLUDE", b"mystery", b"export", b"Export", b"", b"include"];
        let kinds = DirectiveKinds::of(names);
        let found = |options: u32| kinds.positions(options).map(|(at, option)| (at, option.name())).collect::<Vec<_>>();
        let (include, export) = (DirectiveOption::Include.mask(), DirectiveOption::Export.mask());
        assert_eq!(found(include), [(0, &b"include"[..]), (5, b"include")]);
        assert_eq!(found(include | export).iter().map(|found| found.0).collect::<Vec<_>>(), [0, 2, 3, 5]);
        assert!(found(DirectiveOption::Merge.mask()).is_empty());
    }

    #[test]
    fn mask_of_reads_each_name_in_any_case_and_marks_unknown_ones() {
        let names = [&b"exclude-symbols"[..], b"exclude-symbols", b"DEFAULTLIB", b"exclude-symbols", b"bogus"];
        let mask = DirectiveOption::mask_of(names);
        assert_eq!(mask, DirectiveOption::ExcludeSymbols.mask() | DirectiveOption::DefaultLib.mask() | 1 << 31);
        assert_eq!(mask & DirectiveOption::Include.mask(), 0);
        assert_eq!(DirectiveOption::mask_of([]), 0);
    }

    #[test]
    fn a_pair_is_cut_at_its_first_equals_sign_and_has_two_sides() {
        assert_eq!(super::key_value(b"a=b"), Some((&b"a"[..], &b"b"[..])));
        assert_eq!(super::key_value(b"a==b"), Some((&b"a"[..], &b"=b"[..])));
        for value in ["", "a", "=", "=b", "a="] {
            assert_eq!(super::key_value(value.as_bytes()), None, "{value}");
        }
    }

    #[test]
    fn common_alignments_read_the_logarithm_as_llvm_does() {
        for (value, align) in
            [("5", 32), ("0X5", 32), ("0b11", 8), ("0o5", 32), ("05", 32), ("0", 1), ("40", 256), ("-1", 1)]
        {
            assert_eq!(
                super::common_alignment(format!("\"x\",{value}").as_bytes()),
                Some((&b"x"[..], align)),
                "{value}"
            );
        }
        for value in ["", "x", "x,", ",5", "x,y", "x,08", "x,+5", "x, 5", "x,99999999999"] {
            assert_eq!(super::common_alignment(value.as_bytes()), None, "{value}");
        }
        for (value, align) in [("x, 5", Some(32)), ("x,+5", Some(32)), ("x", None), ("x,y", None)] {
            let read = super::gnu_alignment(value.as_bytes());
            assert_eq!(read, align.map(|align| (&b"x"[..], align)), "{value}");
            assert_eq!(super::gnu_common_alignment(value.as_bytes()), align.is_some(), "{value}");
        }
    }
}
