//! Identical code folding for Mach-O (`--icf`).
//!
//! ATOMS. Clang puts every function of a translation unit in one `__text`,
//! with `MH_SUBSECTIONS_VIA_SYMBOLS` promising each symbol-delimited piece is
//! independently relocatable, so `split_atoms` first cuts code sections into
//! one synthetic section per symbol and ICF folds those.
//!
//! EQUALITY. Mach-O is REL: the addend lives in the field, so equivalent
//! atoms have identical bytes and the content is compared exactly. The
//! subtlety is in deciding when two relocations point at "the same" thing;
//! mutually referencing atoms make that a fixpoint, so classes are refined
//! until they stop splitting.
//!
//! `Deduplicate` is ld64's default unless `-O0` or `-no_deduplicate` turns
//! it off. It folds only atoms no other image can see: local and hidden
//! functions that are only called, and auto-hidden weak definitions. A
//! function whose address anything takes keeps it, as in ld64: the program
//! may compare it with another.
//!
//! `safe` folds, as ld64.lld does, any atom whose names clang's `-faddrsig`
//! tables (`__DATA,__llvm_addrsig`) leave out: no object takes their
//! addresses to compare them. An object without a table makes everything it
//! defines or names significant elsewhere, and `safe` folds none of its
//! atoms, as ld64.lld does. Deduplication's rule would fold its local and
//! hidden functions even when the program compares their pointers, which
//! is what `safe` promises not to change. `all` may
//! change the result of comparing two function pointers, the flag's
//! documented contract.

use bald_macho_atoms::{Folds, IcfMode};
use bald_macho_input::MachoObject;
use bald_macho_names::ObjectNames;

pub fn compute(
    par: &bald_par::Par,
    objects: &[MachoObject],
    mode: IcfMode,
    object_names: &ObjectNames,
    flat_namespace: bool,
    literals: &Folds,
    aliased: bool,
) -> Folds {
    if !mode.folds_code() {
        return Folds::default();
    }
    let Some(candidates) =
        bald_macho_icf_candidates::build(par, objects, object_names, mode, flat_namespace, literals, aliased)
    else {
        return Folds::default();
    };
    bald_macho_icf_refine::fold(par, objects, candidates)
}
