use bald_coff::CoffObject;
use bald_pe_externals::Externals;
use bald_pe_write_types::CommonAlignment;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
pub type Chunk<'a> = (&'a [u8], u64, u64, bool);

// LLD retains every common chunk that prevailed when it was read, even
// after a larger common or a real definition supersedes its public name.
pub fn collect<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    externals: &Externals<'_>,
    alignment: CommonAlignment,
    strict_absolutes: bool,
) -> anyhow::Result<Vec<Chunk<'a>>> {
    // Only names some object makes COMMON matter.
    let common: FxHashSet<u32> = (objects.iter().zip(&externals.objects))
        .filter(|(object, _)| object.symbol_index().common)
        .flat_map(|(object, found)| {
            let common = |at: u32| object.symbols.at(at as usize).common_size().is_some();
            found.others.iter().filter(move |&&(at, _)| common(at)).map(|&(_, id)| id)
        })
        .collect();
    if common.is_empty() {
        return Ok(Vec::new());
    }
    // Each object's relevant symbols, in order.
    let relevant: Vec<Vec<bald_coff_types::Symbol>> = (par.iter(objects).zip(&externals.objects))
        .map(|(object, found)| {
            let live = found.live.iter().map(|live| (live.symbol, live.id));
            let mut relevant: Vec<u32> = live
                .chain(found.others.iter().copied())
                .filter(|(_, id)| common.contains(id))
                .map(|(at, _)| at)
                .collect();
            relevant.sort_unstable();
            relevant.into_iter().map(|at| object.symbols.at(at as usize)).collect()
        })
        .collect();
    let mut chunks: Vec<(&[u8], u64, u64, bool)> = Vec::new();
    let mut active: FxHashMap<&[u8], usize> = FxHashMap::default();
    let mut strong = FxHashSet::default();
    for (oi, object) in objects.iter().enumerate() {
        for symbol in &relevant[oi] {
            let name = object.symbol_name(symbol);
            if let Some(size) = symbol.common_size() {
                let size = u64::from(size);
                if strong.contains(name) || active.get(name).is_some_and(|&i| chunks[i].1 >= size) {
                    continue;
                }
                if let Some(old) = active.insert(name, chunks.len()) {
                    chunks[old].3 = false;
                }
                chunks.push((name, size, alignment.for_size(size), true));
            } else if symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE || symbol.section_number > 0 {
                strong.insert(name);
                if let Some(old) = active.remove(name) {
                    if strict_absolutes && symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE {
                        return Err(bald_error::resolution(format!(
                            "duplicate symbol `{}`: absolute definition in {} follows a common definition",
                            String::from_utf8_lossy(name),
                            object.name
                        )));
                    }
                    chunks[old].3 = false;
                }
            }
        }
    }
    Ok(chunks)
}

pub fn gnu<'a>(
    objects: &'a [CoffObject<'a>],
    defined: impl Fn(&[u8]) -> bool,
    alignment: CommonAlignment,
) -> Vec<Chunk<'a>> {
    let mut commons: Vec<(&[u8], u64, u64, bool)> = Vec::new();
    let mut indices: FxHashMap<&[u8], usize> = FxHashMap::default();
    for object in objects {
        for symbol in object.symbols.iter() {
            let Some(size) = symbol.common_size() else {
                continue;
            };
            let name = object.symbol_name(&symbol);
            if defined(name) {
                continue;
            }
            let size = size as u64;
            let align = alignment.for_size(size);
            match indices.get(name) {
                Some(&index) => {
                    commons[index].1 = commons[index].1.max(size);
                    commons[index].2 = commons[index].2.max(align);
                }
                None => {
                    indices.insert(name, commons.len());
                    commons.push((name, size, align, true));
                }
            }
        }
    }
    commons
}
