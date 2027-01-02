use bald_input_storage::LinkStorage;
use bald_input_types::InputSectionId;
use bald_layout_merge_types::{FragMap, MergeFrag, OutputSectionId};
use bald_layout_placement::{MERGE_SEC, Placement, Placements, merge::MergeRows};
use rayon::prelude::*;

#[test]
fn same_sized_sources_stay_with_their_maps_through_duplication_and_rebasing() {
    let storage = LinkStorage::new();
    let output = OutputSectionId::from_u32(0);
    let fragments = [12, 8, 24].map(|out_off| MergeFrag { in_off: 0, out_off, len: 4, owned: true, shard: 0 });
    let inputs = [1, 0, 2].map(|index| InputSectionId::from_u32(0, index));
    let values = [Placement { out_sec: MERGE_SEC, offset: 2 }; 3];
    let mut placed = [Placements::from_values(&values)];
    let mut merge = MergeRows::finish(inputs[..2].to_vec(), &mut placed, |index| {
        FragMap::new(&storage, output, &fragments[index..=index], false)
    });
    merge.push_script(inputs[2], &storage, output, &fragments[2..]);
    for (index, input) in inputs.iter().enumerate() {
        assert_eq!(placed[0].at(input.section().index()).merge_map().index(), index);
    }
    let bytes = [*b"AAAA", *b"BBBB", *b"CCCC"];
    let render = |rows: &MergeRows<'_>| {
        let mut output = [0; 28];
        for (input, map) in rows.rows() {
            let at = map.map_offset(0).unwrap() as usize;
            output[at..at + 4].copy_from_slice(&bytes[input.section().index()]);
        }
        output
    };
    let mut copy = bald_test_support_par::par(|par| {
        assert_eq!(merge.par_rows(par).map(|(&id, _)| id).collect::<Vec<_>>(), inputs);
        merge.duplicate(par, &storage)
    });
    assert_eq!(render(&copy), render(&merge));
    copy.rebase(&storage, 2, output, (24, 16)).unwrap();
    assert_eq!(&render(&copy)[8..20], b"AAAABBBBCCCC");
    assert_eq!(&render(&merge)[24..], b"CCCC");
    assert!(copy.rebase(&storage, 2, output, (0, u32::MAX)).is_err());
    assert_eq!(&render(&copy)[8..20], b"AAAABBBBCCCC");
}
