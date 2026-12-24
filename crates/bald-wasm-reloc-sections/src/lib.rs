//! Encode `reloc.*` sections. With `--emit-relocs` a debug link has tens of
//! millions of relocations, so jobs translate and encode them in parallel.

use anyhow::Result;
use bald_par::Par;
use bald_wasm_binary::binary::{sint, uint};
use bald_wasm_object::object::Reloc;
use rayon::prelude::*;
use std::collections::BTreeMap;

/// Relocations that a thread encodes at once, once they had to be sorted.
const CHUNK: usize = 1 << 16;

/// The index of the section that relocations apply to, and its name.
pub type Target<'n> = (u32, &'n str);

/// The payload of a relocation section for section `section`.
pub fn payload(section: u32, relocs: &[Reloc]) -> Result<Vec<u8>> {
    let mut p = header(section, relocs.len())?;
    encode(&mut p, relocs)?;
    Ok(p)
}

fn header(section: u32, count: usize) -> Result<Vec<u8>> {
    let mut p = vec![];
    uint(&mut p, section);
    uint(&mut p, count.try_into()?);
    Ok(p)
}

fn encode(p: &mut Vec<u8>, relocs: &[Reloc]) -> Result<()> {
    for rel in relocs {
        p.push(rel.kind);
        uint(p, rel.offset.try_into()?);
        uint(p, rel.index);
        if matches!(rel.kind, 3..=5 | 8 | 9 | 11 | 21 | 23) {
            sint(p, rel.addend.try_into()?);
        } else if matches!(rel.kind, 14..=17 | 22 | 25 | 27) {
            bald_binary_write::write_sleb128(p, rel.addend);
        }
    }
    Ok(())
}

/// The payload of each target's relocation section, in pieces, by target.
/// `relocs` adds the relocations of a job; those of one target are listed by
/// offset and then in the order of the jobs. A target without any has no
/// section. Runs on this thread alone without a `par`; the result, and which
/// error is returned, are the same.
pub fn sections<'n, J: Send>(
    par: Option<&Par>,
    jobs: Vec<(Target<'n>, J)>,
    relocs: impl Fn(J, &mut Vec<Reloc>) -> Result<()> + Send + Sync,
) -> Result<Vec<(Target<'n>, Vec<Vec<u8>>)>> {
    let translated = map(par, jobs, |(target, job)| {
        let mut found = Vec::new();
        relocs(job, &mut found).map(|()| (target, found))
    });
    let mut targets = BTreeMap::<Target<'n>, Vec<Vec<Reloc>>>::new();
    for translated in translated {
        let (target, found) = translated?;
        if !found.is_empty() {
            targets.entry(target).or_default().push(found);
        }
    }
    let mut sections = Vec::with_capacity(targets.len());
    for (target, parts) in targets {
        let parts = by_offset(par, parts);
        let mut payload = vec![header(target.0, parts.iter().map(Vec::len).sum())?];
        let encoded = map(par, parts, |part| {
            let mut p = Vec::with_capacity(part.len() * 8);
            encode(&mut p, &part).map(|()| p)
        });
        for piece in encoded {
            payload.push(piece?);
        }
        sections.push((target, payload));
    }
    Ok(sections)
}

/// The same relocations sorted by offset, stably. Compilers list them in
/// order, and jobs follow the layout, so they mostly are.
fn by_offset(par: Option<&Par>, parts: Vec<Vec<Reloc>>) -> Vec<Vec<Reloc>> {
    let sorted = |part: &Vec<Reloc>| part.is_sorted_by_key(|rel| rel.offset);
    let joined = parts.windows(2).all(|pair| match (pair[0].last(), pair[1].first()) {
        (Some(last), Some(first)) => last.offset <= first.offset,
        _ => true,
    });
    let Some(par) = par else {
        if joined && parts.iter().all(sorted) {
            return parts;
        }
        let mut all: Vec<Reloc> = parts.into_iter().flatten().collect();
        all.sort_by_key(|rel| rel.offset);
        return vec![all];
    };
    if joined && par.iter(&parts).all(sorted) {
        return parts;
    }
    let mut all = bald_parallel_write::par_flatten(par, parts);
    par.sort_by_key(&mut all, |rel| rel.offset);
    par.chunks(&all, CHUNK).map(<[Reloc]>::to_vec).collect()
}

/// `f` of each of `items`, on the pool if there is one.
fn map<T: Send, R: Send>(par: Option<&Par>, items: Vec<T>, f: impl Fn(T) -> R + Send + Sync) -> Vec<R> {
    match par {
        Some(par) => par.into_iter(items).map(f).collect(),
        None => items.into_iter().map(f).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn joined(sections: Vec<(Target<'_>, Vec<Vec<u8>>)>) -> Vec<(Target<'_>, Vec<u8>)> {
        sections.into_iter().map(|(target, pieces)| (target, pieces.concat())).collect()
    }

    /// Jobs of several targets, in and out of order, give the payloads that
    /// sorting each target's relocations stably gives.
    #[test]
    fn sections_match_a_stable_sort_of_each_target() {
        for ordered in [true, false] {
            let targets = [(3, "CODE"), (9, ".debug_info"), (4, "DATA"), (5, "empty")];
            let relocs = |job: usize, found: &mut Vec<Reloc>| -> Result<()> {
                for i in 0..if job % 4 == 3 { 0 } else { 5000 } {
                    let at = job / 4 * 5000 + i;
                    let offset = if ordered { at } else { at * 7919 % 4001 };
                    let kind = [0, 4, 5, 14][i % 4];
                    found.push(Reloc { kind, offset, index: at as u32, addend: at as i64 - 900 });
                }
                Ok(())
            };
            let jobs = || (0..160).map(|job| (targets[job % 4], job)).collect::<Vec<_>>();
            let mut expected = Vec::new();
            for (at, target) in [(0, targets[0]), (2, targets[2]), (1, targets[1])] {
                let mut all = Vec::new();
                (at..160).step_by(4).for_each(|job| relocs(job, &mut all).unwrap());
                all.sort_by_key(|rel| rel.offset);
                expected.push((target, payload(target.0, &all).unwrap()));
            }
            assert!(joined(sections(None, jobs(), relocs).unwrap()) == expected);
            bald_test_support_par::par(|par| {
                assert!(joined(sections(Some(par), jobs(), relocs).unwrap()) == expected);
            });
        }
    }

    #[test]
    fn the_first_error_is_returned() {
        let jobs: Vec<_> = (0..100).map(|job| ((0, "CODE"), job)).collect();
        let fail = |job: usize, _: &mut Vec<Reloc>| if job % 30 == 29 { anyhow::bail!("job {job}") } else { Ok(()) };
        let error = bald_test_support_par::par(|par| sections(Some(par), jobs, fail)).unwrap_err();
        assert_eq!(error.to_string(), "job 29");
    }
}
