//! Identical code folding where files may get a TOC each.
//!
//! A file calls its own functions without a `nop` to restore r2 at, and an
//! ELFv1 descriptor names its file's TOC pointer. So a function that needs r2
//! cannot stand in for another file's, should the two files' TOCs differ.
//! Which files share one is known only after layout, and folds come before it.

use bald_elf_ppc64::toc_relative16;
use bald_elf_types::SHF_EXECINSTR;
use bald_input_types::{FileRef, SectionFold};
use rayon::prelude::*;

/// Bytes of `.toc` below which one TOC is taken to do. `bald-ppc64-toc-plan`
/// refuses a link this misjudges.
const ONE_TOC: u64 = 0x8000;

/// Drop from `folds` the ones that several TOCs would break, if the link's
/// small-model code may need several.
pub fn keep_apart(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    folds: &mut Vec<SectionFold>,
) {
    if folds.is_empty() || toc_bytes(files, discarded) <= ONE_TOC {
        return;
    }
    let small = |file: &FileRef<'_>| {
        (0..file.sections.len())
            .filter(|&index| file.sections[index].sh_flags & SHF_EXECINSTR != 0)
            .any(|index| file.relas_for(index).is_ok_and(|relas| relas.iter().any(|r| toc_relative16(r.rtype()))))
    };
    if !par.iter(files).any(small) {
        return;
    }
    folds.retain(|fold| {
        let (kept, file) = (fold.representative(), fold.removed().file());
        let object = files[kept.file().index()];
        let section = kept.section().index();
        kept.file() == file
            || object.sections[section].sh_flags & SHF_EXECINSTR == 0
            || object.relas_for(section).is_ok_and(|relas| relas.iter().next().is_none())
    });
}

fn toc_bytes(files: &[FileRef<'_>], discarded: &[Option<Vec<bool>>]) -> u64 {
    let of = |(file, object): (usize, &FileRef<'_>)| {
        let live = |index: usize| discarded[file].as_ref().is_none_or(|gone| !gone[index]);
        (object.sections.iter().enumerate())
            .filter(|&(index, section)| live(index) && object.section_name(section) == b".toc")
            .fold(0, |sum: u64, (_, section)| sum.saturating_add(section.sh_size))
    };
    files.iter().enumerate().map(of).fold(0, u64::saturating_add)
}
