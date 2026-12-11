use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR64, IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_UNINITIALIZED_DATA,
    IMAGE_SCN_LNK_COMDAT, IMAGE_SYM_CLASS_EXTERNAL, Symbol,
};

const MAGIC: u64 = 0xa273_0000_0000_0000;
const TAG_MASK: u64 = 0xffff_0000_0000_0000;
const UBSAN_MAGIC: u32 = 0xc105_cafe;

pub(crate) fn has_prefix(object: &CoffObject<'_>, section: usize, leader: &Symbol) -> bool {
    leader.value >= 8
        && object.header.machine == IMAGE_FILE_MACHINE_AMD64
        && leader.sym_type & 0x30 == 0x20
        && tagged_address(object, section, leader.value)
}

#[cold]
fn tagged_address(object: &CoffObject<'_>, section: usize, entry: u32) -> bool {
    let header = &object.sections[section];
    if header.number_of_relocations == 0
        || header.characteristics & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_CNT_UNINITIALIZED_DATA) != IMAGE_SCN_CNT_CODE
    {
        return false;
    }
    let bytes = object.section_data(header);
    let entry = entry as usize;
    if entry >= bytes.len() {
        return false;
    }
    let word = |at| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let mut at = entry - 8;
    let last = word(at);
    // AutoRTFM's Windows runtime also accepts its pointer before the UBSan type hash.
    if last & TAG_MASK != MAGIC {
        if last as u32 != UBSAN_MAGIC || at < 8 {
            return false;
        }
        at -= 8;
        if word(at) & TAG_MASK != MAGIC {
            return false;
        }
    }
    object.relocs(section).any(|reloc| {
        if reloc.virtual_address as usize != at || reloc.rtype != IMAGE_REL_AMD64_ADDR64 {
            return false;
        }
        let Some(target) = object.symbols.get(reloc.symbol.index()) else { return false };
        // A compiler can name a local code contribution via its section symbol.
        let Some(index) = usize::try_from(target.section_number).ok().and_then(|n| n.checked_sub(1)) else {
            return target.section_number == 0
                && target.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                && target.sym_type & 0x30 == 0x20;
        };
        object.sections.get(index).is_some_and(|section| section.characteristics & IMAGE_SCN_CNT_CODE != 0)
    })
}

pub(crate) fn in_object(object: &CoffObject<'_>) -> bool {
    object.header.machine == IMAGE_FILE_MACHINE_AMD64
        && object.symbols.iter().any(|symbol| {
            if symbol.value < 8 || symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.sym_type & 0x30 != 0x20 {
                return false;
            }
            let Some(si) = usize::try_from(symbol.section_number).ok().and_then(|n| n.checked_sub(1)) else {
                return false;
            };
            object.sections.get(si).is_some_and(|section| {
                section.characteristics & IMAGE_SCN_LNK_COMDAT != 0 && tagged_address(object, si, symbol.value)
            })
        })
}
