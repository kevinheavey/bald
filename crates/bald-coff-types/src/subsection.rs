//! COFF contribution order splits on the first dollar, even when the suffix
//! contains further dollars. An absent suffix differs from an empty suffix.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Namespace<'a>(&'a [u8]);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Suffix<'a>(&'a [u8]);

/// Both parts borrow the same grouped input name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubsectionName<'a> {
    namespace: Namespace<'a>,
    suffix: Suffix<'a>,
}

impl<'a> SubsectionName<'a> {
    #[inline]
    pub fn parse(name: &'a [u8]) -> Option<Self> {
        let at = name.iter().position(|&byte| byte == b'$')?;
        Some(Self { namespace: Namespace(&name[..at]), suffix: Suffix(&name[at + 1..]) })
    }

    #[inline]
    pub fn namespace(self) -> Namespace<'a> {
        self.namespace
    }

    #[inline]
    pub fn suffix(self) -> Suffix<'a> {
        self.suffix
    }
}

impl<'a> Namespace<'a> {
    /// An ungrouped name is its own output namespace.
    #[inline]
    pub fn of(name: &'a [u8]) -> Self {
        SubsectionName::parse(name).map_or(Self(name), SubsectionName::namespace)
    }

    #[inline]
    pub fn bytes(self) -> &'a [u8] {
        self.0
    }
}

impl<'a> Suffix<'a> {
    #[inline]
    pub fn bytes(self) -> &'a [u8] {
        self.0
    }
}

/// The flags of the first CodeView `S_COMPILE3` record in the contents of a
/// `.debug$S` section: the source language in the low byte, HotPatch at bit
/// 14. `None` when no compiler or assembler recorded one.
pub fn compile_flags(data: &[u8]) -> Option<u32> {
    const DEBUG_S_SYMBOLS: u32 = 0xf1;
    const S_COMPILE3: u16 = 0x113c;
    let u16_at = |bytes: &[u8], at: usize| bytes.get(at..at + 2).map(|b| u16::from_le_bytes([b[0], b[1]]));
    let u32_at = |bytes: &[u8], at: usize| bytes.get(at..at + 4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
    let mut at = 4;
    while let (Some(kind), Some(len)) = (u32_at(data, at), u32_at(data, at + 4)) {
        let start = at + 8;
        let end = start.saturating_add(len as usize).min(data.len());
        if kind == DEBUG_S_SYMBOLS {
            let mut record = start;
            while let (Some(size), Some(record_kind)) = (u16_at(data, record), u16_at(data, record + 2)) {
                if record + 2 + usize::from(size) > end || size < 2 {
                    break;
                }
                if record_kind == S_COMPILE3 {
                    return u32_at(data, record + 4);
                }
                record += 2 + usize::from(size);
            }
        }
        at = (end + 3) & !3;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_first_dollar_separates_the_output_name() {
        assert!(SubsectionName::parse(b".CRT").is_none());
        assert_eq!(Namespace::of(b".CRT").bytes(), b".CRT");
        for (input, namespace, suffix) in [
            (b".CRT$x$y".as_slice(), b".CRT".as_slice(), b"x$y".as_slice()),
            (b".CRT$", b".CRT", b""),
            (b"$$x", b"", b"$x"),
            (b"\xff$\x80", b"\xff", b"\x80"),
        ] {
            let name = SubsectionName::parse(input).unwrap();
            assert_eq!(name.namespace().bytes(), namespace);
            assert_eq!(name.suffix().bytes(), suffix);
            assert_eq!(name.namespace(), Namespace::of(input));
        }
    }
}
