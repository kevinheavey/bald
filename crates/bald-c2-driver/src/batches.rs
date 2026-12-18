//! Keep independent per-file compilations parallel, including when several
//! inputs use the same compiler PDB. Results are consumed in selection order.
use anyhow::{Result, ensure};
use bald_c2_inputs::CONVERSION_BATCH;
use bald_c2_inputs::producer::{TypeSource, type_source};
use bald_par::Par;
use rayon::iter::ParallelIterator;
use std::collections::BTreeMap;

// C2 starts threads internally. Cap live processes independently of pool size.
const WORKERS: usize = 4;
type Module<'a> = (usize, &'a [u8]);

fn schedule(types: &[TypeSource]) -> [Vec<usize>; WORKERS] {
    let mut groups: [Vec<usize>; WORKERS] = Default::default();
    // An unknown type stream could alias any of the external PDBs.
    // Keep those sessions together. Embedded streams remain independent.
    let unknown = types.contains(&TypeSource::Unknown);
    let mut owners = BTreeMap::new();
    for (i, &source) in types.iter().enumerate() {
        let next = (0..WORKERS).min_by_key(|&w| groups[w].len()).unwrap_or(0);
        let worker = match source {
            TypeSource::Embedded => next,
            TypeSource::Server(guid) if !unknown => *owners.entry(Some(guid)).or_insert(next),
            TypeSource::Server(_) | TypeSource::Unknown => *owners.entry(None).or_insert(next),
        };
        groups[worker].push(i);
    }
    groups
}

pub fn run(
    par: &Par,
    modules: &[Module<'_>],
    lower: impl Fn(&[Module<'_>]) -> Result<Vec<Vec<u8>>> + Sync,
) -> Result<Vec<Vec<u8>>> {
    let types: Vec<_> = modules.iter().map(|&(_, bytes)| type_source(bytes)).collect();
    let groups = schedule(&types);
    let results: Vec<_> = par
        .iter(&groups)
        .map(|group| {
            let mut objects = Vec::with_capacity(group.len());
            for indices in group.chunks(CONVERSION_BATCH) {
                let batch: Vec<_> = indices.iter().map(|&i| modules[i]).collect();
                let output = lower(&batch)?;
                ensure!(indices.len() == output.len(), "missing /GL conversion result");
                objects.extend(output);
            }
            Ok::<_, anyhow::Error>(objects)
        })
        .collect();
    // Completion order cannot decide which COMDAT is kept.
    let mut ordered = vec![Vec::new(); modules.len()];
    for (indices, objects) in groups.into_iter().zip(results) {
        for (i, object) in indices.into_iter().zip(objects?) {
            ordered[i] = object;
        }
    }
    Ok(ordered)
}

#[cfg(test)]
mod tests {
    use super::schedule;
    use bald_c2_inputs::producer::TypeSource::{Embedded, Server, Unknown};

    #[test]
    fn shared_pdb_stays_in_order_across_batches() {
        let (a, b) = (Server([1; 16]), Server([2; 16]));
        let groups = schedule(&[a, b, Embedded, a, Embedded, b, a]);
        assert_eq!(groups, [vec![0, 3, 6], vec![1, 5], vec![2], vec![4]]);
        let mixed = schedule(&[a, Embedded, Unknown, b, a]);
        assert_eq!(mixed, [vec![0, 2, 3, 4], vec![1], vec![], vec![]]);
        assert_eq!(schedule(&[a; 19])[0], (0..19).collect::<Vec<_>>());
    }
}
