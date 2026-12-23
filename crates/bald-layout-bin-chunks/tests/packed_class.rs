use bald_layout_bin_chunks::{ChunkId, FileMergeId, PackedClass, SecClass};

#[test]
fn offsets_past_4_gib_survive_packing() {
    for rel in [0, 1, u64::from(u32::MAX), 1 << 32, 6 << 30, u64::MAX] {
        let packed = PackedClass::new(SecClass::Normal { chunk: ChunkId::from_u32(7), rel });
        let SecClass::Normal { chunk, rel: read } = packed.get() else { panic!("another class") };
        assert_eq!((chunk.get(), read), (7, rel));
    }
    let SecClass::Merge(id) = PackedClass::new(SecClass::Merge(FileMergeId::from_u32(u32::MAX))).get() else {
        panic!("another class")
    };
    assert_eq!(id.get(), u32::MAX);
}
