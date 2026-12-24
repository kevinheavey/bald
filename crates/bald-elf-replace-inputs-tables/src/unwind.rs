//! What an object's unwind records name, told by the functions they describe.
use bald_elf_replace_elf::Rela;

/// Each function's section in `eh`, an `.eh_frame` section, with the symbols
/// its records name: a personality is its CIE's, which other functions share.
/// `section` tells where a symbol is defined. `None` if a record is unreadable.
pub fn users(eh: &[u8], relas: &[Rela], section: impl Fn(u32) -> Option<usize>) -> Option<Vec<(usize, Vec<u32>)>> {
    let frames = bald_elf_replace_eh::parse(eh).ok()?;
    let mut starts: Vec<usize> = frames.fdes().iter().flat_map(|fde| [fde.start, fde.cie]).collect();
    starts.sort_unstable();
    starts.dedup();
    let mut named: Vec<Vec<u32>> = vec![Vec::new(); starts.len()];
    let mut begins = rustc_hash::FxHashMap::default();
    for rela in relas {
        let offset = usize::try_from(rela.offset).ok()?;
        begins.entry(offset).or_insert(rela.sym);
        if let Some(record) = starts.partition_point(|&start| start <= offset).checked_sub(1) {
            named[record].push(rela.sym);
        }
    }
    let of = |start: usize| starts.binary_search(&start).ok().map(|record| named[record].iter().copied());
    (frames.fdes().iter())
        .map(|fde| Some((section(*begins.get(&fde.begin)?)?, of(fde.start)?.chain(of(fde.cie)?).collect())))
        .collect()
}
