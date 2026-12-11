use bald_input_types::FileRef;
use bald_lto_extraction_history::Provenance;

pub fn order(files: &mut [FileRef<'_>], inputs: &mut [usize], extracted: &[u32], provenance: Option<&Provenance<'_>>) {
    let ranks = provenance.and_then(|provenance| provenance.placements(inputs, extracted));
    let key = |slot: usize, file: FileRef<'_>, input: usize| {
        if let Some(ranks) = &ranks {
            ranks[slot]
        } else {
            let rank = file.origin.load_order();
            if rank != 0 { rank as usize } else { extracted[input] as usize }
        }
    };
    let ordered = files
        .iter()
        .zip(&*inputs)
        .enumerate()
        .map(|(slot, (&file, &input))| key(slot, file, input))
        .filter(|&rank| rank != 0)
        .is_sorted();
    if ordered {
        return;
    }
    // Generated files retain their plugin insertion point.
    let mut loaded: Vec<_> = files
        .iter()
        .copied()
        .zip(inputs.iter().copied())
        .enumerate()
        .filter_map(|(slot, (file, input))| {
            let rank = key(slot, file, input);
            (rank != 0).then_some((rank, file, input))
        })
        .collect();
    loaded.sort_by_key(|&(rank, _, _)| rank);
    let mut loaded = loaded.into_iter();
    for (slot, (file, input)) in files.iter_mut().zip(inputs).enumerate() {
        if key(slot, *file, *input) != 0 {
            let (_, next_file, next_input) = loaded.next().unwrap();
            (*file, *input) = (next_file, next_input);
        }
    }
}
