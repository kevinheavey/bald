//! The order in which the loader has to apply the dynamic relocations of a
//! patched image.

use bald_elf_replace_arch::Machine;
use bald_elf_replace_elf::{Rela, SYMBOL_SIZE, Symbol};
use bald_elf_replace_image::Image;
use bald_elf_types::{SHN_UNDEF, STT_GNU_IFUNC};

/// When the loader may apply a record. A resolver that it runs for one may
/// read any word that a record of an earlier stage fills in: the order a
/// full link sorts by (`bald-output-reloc-order`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Stage {
    Relative,
    Ordinary,
    Ifunc,
    Irelative,
}

/// The stage of a record that names a symbol of `image`.
pub fn stage(image: &Image<'_>, record: &Rela) -> Stage {
    let Some(machine) = image.machine else { return Stage::Ordinary };
    let kinds = machine.kinds();
    // R_AARCH64_AUTH_IRELATIVE runs a resolver too.
    let signed = machine == Machine::Aarch64 && record.kind == 1044;
    if record.kind == kinds.relative {
        Stage::Relative
    } else if record.kind == kinds.irelative || signed {
        Stage::Irelative
    } else if record.sym != 0 && defines_ifunc(image, record.sym) {
        Stage::Ifunc
    } else {
        Stage::Ordinary
    }
}

/// Whether the image itself defines dynamic symbol `sym` as an IFUNC, whose
/// resolver the loader runs for every record that binds it.
fn defines_ifunc(image: &Image<'_>, sym: u32) -> bool {
    let row = || {
        let table = image.elf.bytes(image.dynsym?)?;
        Symbol::read(table, (sym as usize).checked_mul(SYMBOL_SIZE)?)
    };
    row().is_some_and(|symbol| symbol.kind() == STT_GNU_IFUNC && symbol.shndx != u32::from(SHN_UNDEF))
}

/// Records that come go before the ones the loader runs a resolver for.
/// Nothing else changes places.
pub fn resolvers_last(image: &Image<'_>, records: &mut [Rela]) {
    records.sort_by_key(|record| stage(image, record));
}
