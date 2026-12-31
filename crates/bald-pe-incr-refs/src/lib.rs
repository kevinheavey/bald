#![forbid(unsafe_code)]

mod exception;
pub mod implicit;
pub mod policy;

use bald_binary_read::{read_u32_le, read_u64_le};
use bald_coff_types::{
    IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_AMD64_ABSOLUTE, IMAGE_REL_AMD64_ADDR64, IMAGE_REL_AMD64_SECTION,
    IMAGE_REL_ARM64_ABSOLUTE, IMAGE_REL_ARM64_ADDR32, IMAGE_REL_ARM64_ADDR32NB, IMAGE_REL_ARM64_ADDR64,
    IMAGE_REL_ARM64_BRANCH14, IMAGE_REL_ARM64_BRANCH19, IMAGE_REL_ARM64_BRANCH26, IMAGE_REL_ARM64_PAGEBASE_REL21,
    IMAGE_REL_ARM64_PAGEOFFSET_12A, IMAGE_REL_ARM64_PAGEOFFSET_12L, IMAGE_REL_ARM64_REL21, IMAGE_REL_ARM64_REL32,
    IMAGE_REL_ARM64_SECREL, IMAGE_REL_ARM64_SECREL_HIGH12A, IMAGE_REL_ARM64_SECREL_LOW12A,
    IMAGE_REL_ARM64_SECREL_LOW12L, IMAGE_REL_ARM64_SECTION, Reloc,
};
use bald_pe_write_types::InputSectionRef;

/// Optional proofs collected by the full image's existing relocation pass.
#[derive(Clone, Copy)]
pub struct RelocationOptions<'a> {
    pub machine: u16,
    pub mingw: bool,
    /// GNU ld's driver (not lld-link's or ld.lld's MinGW driver's),
    /// which refuses a field out of reach instead of truncating it.
    pub gnu: bool,
    pub fixed: bool,
    pub image_base: u64,
    pub data_crcs: Option<&'a bald_pe_data_crcs::DataCrcs>,
    pub interiors: Option<&'a InteriorTargets>,
}

/// Targets whose addresses cannot follow an entry thunk. Own private
/// labels in rewritten contributions can move; a retained COMDAT cannot.
pub struct InteriorTargets {
    // Per object, so parallel relocation workers do not serialize on one
    // lock: every addend-carrying code reference lands here.
    entry: Vec<bald_par::Mutex<Vec<u64>>>,
    retained: Vec<bald_par::Mutex<Vec<u64>>>,
    data: Vec<std::sync::atomic::AtomicBool>,
    external: Vec<bald_par::RaceOnce<Vec<bool>>>,
}

impl InteriorTargets {
    pub fn new(objects: usize) -> Self {
        Self {
            entry: (0..objects).map(|_| Default::default()).collect(),
            retained: (0..objects).map(|_| Default::default()).collect(),
            data: (0..objects).map(|_| Default::default()).collect(),
            external: (0..objects).map(|_| bald_par::RaceOnce::new()).collect(),
        }
    }

    /// One worker's table for an object is another's.
    fn defines_external(&self, input: InputSectionRef, symbols: &bald_coff_index::symbols::Symbols<'_>) -> bool {
        let object = &self.external[input.object().index()];
        _ = object.get().is_some() || object.set(symbols.externally_defined()).is_ok();
        object.get().is_some_and(|external| external.get(input.section().index()) == Some(&true))
    }

    pub fn into_targets(self) -> CodeReferences {
        let mut targets = CodeReferences::default();
        for object in self.entry {
            targets.entry.extend(object.into_inner());
        }
        for object in self.retained {
            targets.retained.extend(object.into_inner());
        }
        targets.data_objects =
            self.data.into_iter().enumerate().filter_map(|(oi, flag)| flag.into_inner().then_some(oi as u64)).collect();
        targets.normalize();
        targets
    }
}

impl<'a> RelocationOptions<'a> {
    pub fn proof<'s>(
        &self,
        object: &'s bald_coff::CoffObject<'_>,
        input: InputSectionRef,
        roles: &'s [Option<bald_pe_comdat::Comdat>],
    ) -> Option<SectionProof<'a, 's>> {
        let si = input.section().index();
        Some(SectionProof {
            targets: self.interiors?,
            machine: self.machine,
            source: object.section_data(&object.sections[si]),
            symbols: &object.symbols,
            roles,
            input,
            unwind: unwind(object.section_name_at(si)),
            shared: None,
            entry: Vec::new(),
            retained: Vec::new(),
        })
    }
}

pub struct SectionProof<'a, 's> {
    targets: &'a InteriorTargets,
    machine: u16,
    source: &'s [u8],
    symbols: &'s bald_coff_index::symbols::Symbols<'s>,
    roles: &'s [Option<bald_pe_comdat::Comdat>],
    input: InputSectionRef,
    unwind: bool,
    shared: Option<bool>,
    /// What the section adds to its object's targets: they take its lock
    /// once, when the proof is done, not once per relocation.
    entry: Vec<u64>,
    retained: Vec<u64>,
}

impl Drop for SectionProof<'_, '_> {
    fn drop(&mut self) {
        for (found, targets) in [(&mut self.entry, &self.targets.entry), (&mut self.retained, &self.targets.retained)] {
            if !found.is_empty() {
                targets[self.input.object().index()].with(|targets| targets.append(found));
            }
        }
    }
}

impl SectionProof<'_, '_> {
    pub fn record(&mut self, relocation: Reloc, local: u64, target: u64, code: bool) {
        if !is_address(self.machine, relocation.rtype) {
            return;
        }
        let own = local != bald_pe_write_plan::NO_RVA;
        if own && self.unwind {
            return;
        }
        let private = own
            && self.symbols.at(relocation.symbol.index()).storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
        if private {
            // One data dependency proves the object must not retain a shared
            // contribution. Avoid recording every relocation to the same pool.
            if !code && self.targets.data[self.input.object().index()].load(std::sync::atomic::Ordering::Relaxed) {
                return;
            }
            let shared = self.shared.get_or_insert_with(|| {
                // Both eligibility and classification are immutable for this section.
                // Leader classification already proves an external definition;
                // only associative sections need a symbol-table search.
                shareable(self.roles, self.input.section().index())
                    && (matches!(self.roles[self.input.section().index()], Some(bald_pe_comdat::Comdat::Leader { .. }))
                        || self.targets.defines_external(self.input, self.symbols))
            });
            if *shared {
                // Independent objects must not serialize on the entry proof.
                if code {
                    if self.retained.last() != Some(&target) {
                        self.retained.push(target);
                    }
                } else {
                    self.targets.data[self.input.object().index()].store(true, std::sync::atomic::Ordering::Relaxed);
                }
            }
        } else if code && has_addend(self.machine, relocation, self.source) {
            self.entry.push(target);
        }
    }
}

fn shareable(roles: &[Option<bald_pe_comdat::Comdat>], mut si: usize) -> bool {
    for _ in 0..roles.len() {
        match roles[si] {
            Some(bald_pe_comdat::Comdat::Leader { selection, .. }) => {
                return selection != bald_pe_comdat::LeaderMode::NO_DUPLICATES;
            }
            Some(
                bald_pe_comdat::Comdat::Associative { parent }
                | bald_pe_comdat::Comdat::LocalOnlyAssociative { parent },
            ) => si = parent.index(),
            _ => return false,
        }
    }
    false
}

/// Canonical entry addresses with displacements, and private contribution addresses
/// which a COMDAT contribution may retain after its provider changes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CodeReferences {
    pub entry: Vec<u64>,
    pub retained: Vec<u64>,
    /// Objects whose shared contributions address their own private data.
    pub data_objects: Vec<u64>,
}

impl CodeReferences {
    pub fn append(&mut self, mut other: Self) {
        self.entry.append(&mut other.entry);
        self.retained.append(&mut other.retained);
        self.data_objects.append(&mut other.data_objects);
    }
    pub fn normalize(&mut self) {
        self.entry.sort_unstable();
        self.entry.dedup();
        self.retained.sort_unstable();
        self.retained.dedup();
        self.data_objects.sort_unstable();
        self.data_objects.dedup();
    }
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for targets in [&self.entry, &self.retained, &self.data_objects] {
            bald_cache_codec::write_usize(&mut out, targets.len());
            for target in targets {
                out.extend_from_slice(&target.to_le_bytes());
            }
        }
        out
    }
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut c = bald_cache_codec::Cursor::new(bytes);
        let mut read = || {
            let targets =
                (0..c.count::<8>()?).map(|_| Some(u64::from_le_bytes(c.array::<8>()?))).collect::<Option<Vec<_>>>()?;
            targets.is_sorted().then_some(targets)
        };
        let refs = Self { entry: read()?, retained: read()?, data_objects: read()? };
        c.is_done().then_some(refs)
    }
}

pub fn is_address(machine: u16, kind: u16) -> bool {
    if machine == IMAGE_FILE_MACHINE_ARM64 {
        !matches!(kind, IMAGE_REL_ARM64_ABSOLUTE | IMAGE_REL_ARM64_SECTION)
    } else {
        !matches!(kind, IMAGE_REL_AMD64_ABSOLUTE | IMAGE_REL_AMD64_SECTION)
    }
}

/// Does this relocation carry a nonzero displacement from its target?
/// A function-entry jump preserves the entry address, but cannot preserve
/// an address inside or before the function. Unknown/malformed fields are
/// conservative; a full relocation pass reports them.
#[inline]
pub fn has_addend(machine: u16, relocation: Reloc, data: &[u8]) -> bool {
    let at = relocation.virtual_address as usize;
    let kind = relocation.rtype;
    if machine != IMAGE_FILE_MACHINE_ARM64 {
        return match kind {
            IMAGE_REL_AMD64_ABSOLUTE | IMAGE_REL_AMD64_SECTION => false,
            IMAGE_REL_AMD64_ADDR64 => read_u64_le(data, at).is_none_or(|v| v != 0),
            _ => read_u32_le(data, at).is_none_or(|v| v != 0),
        };
    }
    let mask = match kind {
        IMAGE_REL_ARM64_ABSOLUTE | IMAGE_REL_ARM64_SECTION => return false,
        IMAGE_REL_ARM64_ADDR64 => return read_u64_le(data, at).is_none_or(|v| v != 0),
        IMAGE_REL_ARM64_ADDR32 | IMAGE_REL_ARM64_ADDR32NB | IMAGE_REL_ARM64_REL32 | IMAGE_REL_ARM64_SECREL => u32::MAX,
        IMAGE_REL_ARM64_BRANCH26 => 0x03ff_ffff,
        IMAGE_REL_ARM64_BRANCH19 => 0x00ff_ffe0,
        IMAGE_REL_ARM64_BRANCH14 => 0x0007_ffe0,
        IMAGE_REL_ARM64_PAGEBASE_REL21 | IMAGE_REL_ARM64_REL21 => 0x60ff_ffe0,
        IMAGE_REL_ARM64_PAGEOFFSET_12A
        | IMAGE_REL_ARM64_PAGEOFFSET_12L
        | IMAGE_REL_ARM64_SECREL_HIGH12A
        | IMAGE_REL_ARM64_SECREL_LOW12A
        | IMAGE_REL_ARM64_SECREL_LOW12L => 0x003f_fc00,
        _ => return true,
    };
    read_u32_le(data, at).is_none_or(|v| v & mask != 0)
}

/// Unwind tables, whose code addresses must follow a moved function's body,
/// not the jump left at its public address: `.pdata` and `.xdata`, their
/// per-function pieces (`.pdata$f`, GCC's `.pdata.startup`) and i386 MinGW's
/// `.eh_frame`.
pub fn unwind(name: &[u8]) -> bool {
    [b".pdata".as_slice(), b".xdata", b".eh_frame"]
        .iter()
        .any(|prefix| name.strip_prefix(*prefix).is_some_and(|tail| tail.is_empty() || matches!(tail[0], b'$' | b'.')))
}

#[cfg(test)]
mod tests {
    use super::has_addend;
    use bald_coff_types::{
        IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_AMD64_ADDR64, IMAGE_REL_ARM64_BRANCH14,
        IMAGE_REL_ARM64_BRANCH19, IMAGE_REL_ARM64_BRANCH26, IMAGE_REL_ARM64_PAGEBASE_REL21,
        IMAGE_REL_ARM64_PAGEOFFSET_12L, Reloc, SymbolId,
    };

    #[test]
    fn arm_instructions_do_not_confuse_registers_and_opcodes_with_addends() {
        for (rtype, instruction, displacement) in [
            (IMAGE_REL_ARM64_BRANCH26, 0x9400_0000u32, 2),
            (IMAGE_REL_ARM64_BRANCH19, 0x5400_0001, 2 << 5),
            (IMAGE_REL_ARM64_BRANCH14, 0x3718_0007, 2 << 5),
            (IMAGE_REL_ARM64_PAGEBASE_REL21, 0x9000_0007, 1 << 29),
            (IMAGE_REL_ARM64_PAGEOFFSET_12L, 0xf940_00e7, 1 << 10),
        ] {
            let relocation = Reloc { virtual_address: 0, symbol: SymbolId::from_u32(0), rtype };
            assert!(!has_addend(IMAGE_FILE_MACHINE_ARM64, relocation, &instruction.to_le_bytes()));
            assert!(has_addend(IMAGE_FILE_MACHINE_ARM64, relocation, &(instruction | displacement).to_le_bytes()));
        }
    }

    #[test]
    fn wide_and_truncated_fields_are_not_lost() {
        let relocation = Reloc { virtual_address: 0, symbol: SymbolId::from_u32(0), rtype: IMAGE_REL_AMD64_ADDR64 };
        assert!(!has_addend(IMAGE_FILE_MACHINE_AMD64, relocation, &[0; 8]));
        assert!(has_addend(IMAGE_FILE_MACHINE_AMD64, relocation, &0x1_0000_0000u64.to_le_bytes()));
        assert!(has_addend(IMAGE_FILE_MACHINE_AMD64, relocation, &[0; 4]));
    }
}
