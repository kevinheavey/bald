//! Rules on symbol names that resolution applies: `__start_`/`__stop_` and
//! other linker-defined spellings, and `--wrap` renames.
use rustc_hash::FxHashMap;

/// `__start_SECNAME` / `__stop_SECNAME` encapsulation symbols: if SECNAME is a valid C identifier, the linker defines them as the bounds of the output
/// section of that name. Returns the section name.
pub fn start_stop_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_"))?;
    c_identifier(sec)
}

/// `__phys_start_SECNAME` / `__phys_stop_SECNAME`: under
/// `--physical-image-base`, the bounds of that section's load image.
pub fn phys_start_stop_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b"__phys_start_").or_else(|| name.strip_prefix(b"__phys_stop_"))?;
    c_identifier(sec)
}

/// `.startof.SECNAME` / `.sizeof.SECNAME` (GNU ld's `lang_init_startof_sizeof`):
/// the address and size of the output section of any name, defined hidden.
pub fn startof_sizeof_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b".startof.").or_else(|| name.strip_prefix(b".sizeof."))?;
    (!sec.is_empty()).then_some(sec)
}

fn c_identifier(sec: &[u8]) -> Option<&[u8]> {
    let mut bytes = sec.iter();
    let first = bytes.next()?;
    if !(first.is_ascii_alphabetic() || *first == b'_') {
        return None;
    }
    bytes.all(|b| b.is_ascii_alphanumeric() || *b == b'_').then_some(sec)
}

/// The part of a `__start_`/`__stop_` name after the prefix, whatever it is.
pub fn start_stop_suffix(name: &[u8]) -> Option<&[u8]> {
    name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_")).filter(|suffix| !suffix.is_empty())
}

/// Does mold's `--start-stop` spell `section` as `suffix`? It drops one
/// leading dot and writes every byte that is not ASCII alphanumeric as `_`.
pub fn start_stop_spells(section: &[u8], suffix: &[u8]) -> bool {
    let section = section.strip_prefix(b".").unwrap_or(section);
    section.len() == suffix.len()
        && section
            .iter()
            .zip(suffix)
            .all(|(&byte, &spelled)| spelled == if byte.is_ascii_alphanumeric() { byte } else { b'_' })
}

/// Is `name` the IRELATIVE table's bound in the spelling of the other
/// record form? GNU ld and lld define `__rela_iplt_*` where the records
/// are RELA and `__rel_iplt_*` where they are REL, and leave the other
/// undefined, so a weak reference to it reads 0.
pub fn is_other_iplt_bound(name: &[u8], rela: bool) -> bool {
    if rela {
        matches!(name, b"__rel_iplt_start" | b"__rel_iplt_end")
    } else {
        matches!(name, b"__rela_iplt_start" | b"__rela_iplt_end")
    }
}

/// The default-visibility names the linker defines at the image's standard
/// bounds when anything names them, a shared library's definition
/// included (LLD's `addReservedSymbols`; GNU ld's default script). An
/// executable defines its own and exports it, as both linkers do.
pub const STANDARD_LINKER_SYMBOLS: [&[u8]; 8] =
    [b"__bss_start", b"end", b"_end", b"etext", b"_etext", b"__etext", b"edata", b"_edata"];

/// Exact wrap mappings with a conservative name-length rejection filter.
pub struct WrapRenames<'link> {
    names: FxHashMap<&'link [u8], &'link [u8]>,
    lengths: u64,
    max_len: usize,
}

impl<'link> WrapRenames<'link> {
    pub fn new(names: FxHashMap<&'link [u8], &'link [u8]>) -> Self {
        let (lengths, max_len) = names
            .keys()
            .fold((0u64, 0usize), |(bits, max), name| (bits | (1 << (name.len() % 64)), max.max(name.len())));
        Self { names, lengths, max_len }
    }
    pub fn iter(&self) -> impl Iterator<Item = (&&'link [u8], &&'link [u8])> {
        self.names.iter()
    }

    #[inline]
    pub fn get(&self, name: &[u8]) -> Option<&&'link [u8]> {
        if name.len() > self.max_len || self.lengths & (1 << (name.len() % 64)) == 0 {
            return None;
        }
        self.lookup(name)
    }

    /// Out of line, so the length filter above inlines into hot name loops
    /// and the hash lookup does not.
    #[inline(never)]
    fn lookup(&self, name: &[u8]) -> Option<&&'link [u8]> {
        self.names.get(name)
    }

    pub fn remove(&mut self, name: &[u8]) {
        // Stale length bits only admit extra exact lookups.
        self.names.remove(name);
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}
