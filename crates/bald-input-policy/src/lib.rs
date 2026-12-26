pub mod versions;
pub mod warnings;
use anyhow::{Result, bail};
use bald_elf_abi::Sym;
use bald_elf_types::{SHN_LORESERVE, SHN_UNDEF, SHN_XINDEX};
use std::sync::atomic::AtomicBool;

#[derive(Default)]
pub struct ParsePolicy {
    pub gc_names: AtomicBool,
    /// Validate compressed debug headers now, decode stripped payloads only on demand.
    pub defer_debug: AtomicBool,
    /// May overlap large debug streams from expansion with final ELF layout.
    pub overlap_debug: AtomicBool,
    pub dependent_libraries: AtomicBool,
    /// A GCC input can require device code generation even with native host code.
    pub gcc_offload: AtomicBool,
    /// Some input defines a global `STT_GNU_IFUNC` symbol.
    pub ifunc_definitions: AtomicBool,
    pub lld: AtomicBool,
    pub relocatable_lto: AtomicBool,
    pub relocatable_output: AtomicBool,
    pub native_names: bald_par::Once<bald_par::Mutex<Vec<bald_input_origin::native::Registration>>>,
    /// The link's name classifier (its version script's), applied to each
    /// defined global while parse has its name in cache.
    pub name_classes: bald_par::Once<NameClassifier>,
    /// An implicit VERSION block changed the classifier after input parsing.
    pub stale_name_classes: AtomicBool,
    /// The link's section placement classifier, applied to each named
    /// section while parse has its header and name in cache, with the
    /// keep-text-prefix setting it was built for.
    pub section_hints: bald_par::Once<(bool, SectionHinter)>,
    /// The archive-name table keys extraction resolved for each lazy
    /// member's global rows (see `bald_resolve_name_keys`).
    pub name_keys: bald_par::Mutex<NameKeys>,
    /// The archive-name tables themselves: resolution probes the latest for
    /// names no row key covers.
    pub name_tables: Published,
}

/// Values of one type kept until this is dropped, the latest current.
#[derive(Default)]
pub struct Published {
    value: bald_par::Once<Box<dyn std::any::Any + Send + Sync>>,
    newer: bald_par::Once<Box<Published>>,
}

impl Published {
    pub fn publish<T: Send + Sync + 'static>(&self, value: T) -> &T {
        let mut slot = self;
        let mut value: Box<dyn std::any::Any + Send + Sync> = Box::new(value);
        while let Err(refused) = slot.value.set(value) {
            value = refused;
            slot = slot.newer.get_or_init(Box::default);
        }
        slot.value.get().and_then(|value| value.downcast_ref()).expect("the slot was just set")
    }

    pub fn latest<T: 'static>(&self) -> Option<&T> {
        let mut slot = self;
        while let Some(newer) = slot.newer.get().filter(|newer| newer.value.get().is_some()) {
            slot = newer;
        }
        slot.value.get()?.downcast_ref()
    }
}

/// Archive-name table keys by member: each member's global metadata
/// address maps to the address and length of its rows' key words (the
/// table's packed entry handles, zero for none) in link storage, all from
/// one table whose keys stay below `key_bound`.
#[derive(Default)]
pub struct NameKeys {
    pub key_bound: usize,
    pub members: std::collections::HashMap<usize, (usize, usize)>,
}

/// A section's placement hint from its header, name, machine and file name
/// and the link's keep-text-prefix setting (see `bald_section_hints`); zero
/// asks the full classification. The setting is stored separately from this
/// stateless function, so registering it needs no allocation.
pub type SectionHinter = fn(&bald_elf_abi::Shdr, &[u8], u16, &str, bool) -> u32;

/// A name's version-script class as a nonzero code (see `bald_version_script`).
pub type NameClass = dyn Fn(&[u8]) -> u32 + Send + Sync;

/// The link's [`NameClass`]. A type of its own keeps the trait object out of
/// `ParsePolicy` in the Lean translation.
pub struct NameClassifier(pub Box<NameClass>);

/// OS- and processor-specific symbol bindings remain valid extensions.
#[inline]
pub fn symbol(name: &str, symbol: &Sym) -> Result<()> {
    if (3..10).contains(&symbol.binding()) {
        bail!("{name}: symbol has invalid binding {}", symbol.binding());
    }
    if symbol.st_shndx == bald_elf_types::SHN_COMMON
        && (!symbol.st_value.is_power_of_two() || symbol.st_value > u64::from(u32::MAX))
    {
        let alignment = symbol.st_value;
        bail!("{name}: common symbol has invalid alignment {alignment}");
    }
    Ok(())
}

pub fn missing_symtab(name: &str, sections: &[bald_elf_abi::Shdr]) -> Result<()> {
    if sections.iter().any(|s| s.sh_type == bald_elf_types::SHT_GNU_VERSYM) {
        bail!("{name}: version symbol section has no symbol table");
    }
    Ok(())
}

/// One bit per section, set for allocated SHF_MERGE sections; empty when
/// there are none.
#[inline(always)]
pub fn merge_section_bits(sections: &[bald_elf_abi::Shdr]) -> Vec<u64> {
    let merge = bald_elf_types::SHF_MERGE | bald_elf_types::SHF_ALLOC;
    let mut bits = Vec::new();
    for (index, section) in sections.iter().enumerate() {
        if section.sh_flags & merge == merge {
            if bits.is_empty() {
                bits.resize(sections.len().div_ceil(64), 0);
            }
            bits[index / 64] |= 1 << (index % 64);
        }
    }
    bits
}

/// Whether `symbol` is defined in an allocated SHF_MERGE section under a
/// name the output keeps: neither an empty nor a `.L` local. `merge_sections`
/// has one bit per section, set for the allocated SHF_MERGE ones.
#[inline]
pub fn names_merge_bytes(merge_sections: &[u64], symbol: &Sym, ext: Option<&u32>, strtab: &[u8]) -> bool {
    let st_shndx = symbol.st_shndx;
    let shndx = match st_shndx {
        SHN_XINDEX => ext.map_or(usize::MAX, |&index| index as usize),
        SHN_UNDEF => return false,
        index if index >= SHN_LORESERVE => return false,
        index => index as usize,
    };
    if merge_sections.get(shndx / 64).is_none_or(|word| word >> (shndx % 64) & 1 == 0) {
        return false;
    }
    let name = &strtab[symbol.st_name as usize..];
    let local = symbol.binding() == bald_elf_types::STB_LOCAL;
    !(local && (name.first().is_none_or(|&byte| byte == 0) || name.starts_with(b".L")))
}

/// Linker-only intermediate representation never contributes final payload bytes.
#[inline]
pub fn is_linker_ir_section(name: &[u8]) -> bool {
    name.starts_with(b".gnu.lto_") || name == b".llvmbc" || name == b".llvmcmd"
}
