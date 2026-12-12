//! First mark in the GC graph. The cache stores these words verbatim.
#[derive(Clone, Copy, Debug, PartialEq, Eq, bytemuck::Pod, bytemuck::Zeroable)]
#[repr(transparent)]
pub struct ParentWord(u32);

#[derive(Debug, PartialEq, Eq)]
pub enum Parent {
    Unknown,
    Root,
    Section(u32),
    File(usize),
}

impl ParentWord {
    pub const UNKNOWN: Self = Self(0);
    pub const ROOT: Self = Self(1);
    const SECTION: u32 = 2;
    const FILE: u32 = 1 << 31;

    /// Check once before allocating the table. Every flattened section
    /// index in a recorded graph then fits below the file tag.
    pub const fn fits(count: u32) -> bool {
        count < Self::FILE - Self::SECTION
    }
    #[inline]
    pub fn section(index: u32) -> Self {
        debug_assert!(Self::fits(index));
        Self(Self::SECTION + index)
    }
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }
    #[inline]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
    #[inline]
    pub fn decode(self) -> Parent {
        match self {
            Self::UNKNOWN => Parent::Unknown,
            Self::ROOT => Parent::Root,
            Self(word) if word & Self::FILE != 0 => Parent::File((word & !Self::FILE) as usize),
            Self(word) => Parent::Section(word - Self::SECTION),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Parent, ParentWord};
    #[test]
    fn every_tag_uses_the_existing_four_byte_format() {
        assert_eq!(std::mem::size_of::<ParentWord>(), 4);
        assert_eq!(ParentWord::from_raw(0).decode(), Parent::Unknown);
        assert_eq!(ParentWord::from_raw(1).decode(), Parent::Root);
        assert_eq!(ParentWord::section(0).raw(), 2);
        assert_eq!(ParentWord::from_raw(0x7fff_ffff).decode(), Parent::Section(0x7fff_fffd));
        assert_eq!(ParentWord::from_raw(0x8000_0000).decode(), Parent::File(0));
        assert_eq!(ParentWord::from_raw(u32::MAX).decode(), Parent::File(0x7fff_ffff));
        assert!(!ParentWord::fits(0x7fff_fffe));
    }
}
