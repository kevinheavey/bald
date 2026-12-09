//! A plain global's compact form in `bald_global_table`: its definition's
//! symbol and a plain word stand for its state and name.
use bald_elf_abi::Sym;
use bald_global_record::Definition;

/// An input file's symbols and string table, where its plain globals'
/// names are.
#[derive(Clone, Copy)]
pub struct Source<'link> {
    pub symbols: &'link [Sym],
    pub strtab: &'link [u8],
}

/// A plain word's marker and bits: the value written, weak binding,
/// visibility (2 bits) and the name's length (24 bits).
pub const PLAIN: u32 = 1 << 31;
pub const PLAIN_VALUE: u32 = 1 << 30;
pub const PLAIN_WEAK: u32 = 1 << 29;
pub const PLAIN_VISIBILITY: u32 = 27;
pub const PLAIN_LEN: u32 = (1 << 24) - 1;

/// The plain word of a strong or weak (`weak`) section definition with
/// `visibility` and a name of `len` bytes; None when the name is too long.
pub fn plain_word(weak: bool, visibility: u8, len: usize) -> Option<u32> {
    let len = u32::try_from(len).ok().filter(|&len| len <= PLAIN_LEN)?;
    Some(PLAIN | if weak { PLAIN_WEAK } else { 0 } | u32::from(visibility & 3) << PLAIN_VISIBILITY | len)
}

/// A plain global's name: its defining symbol's, of the word's length.
#[inline]
pub fn plain_name<'link>(def: &Definition, plain: u32, sources: &[Source<'link>]) -> &'link [u8] {
    let Definition::Section(at) = def else { unreachable!("a plain global's definition is a section's") };
    let source = sources[at.file.index()];
    let start = source.symbols[at.sym.index()].st_name as usize;
    &source.strtab[start..start + (plain & PLAIN_LEN) as usize]
}
