use bald_macho_types::{SectionKind, Segment};

#[test]
fn names_round_trip() {
    use SectionKind as K;
    let kinds = [
        K::CompactUnwind,
        K::EhFrame,
        K::ObjcImageInfo,
        K::ModInitFunc,
        K::ModTermFunc,
        K::InitOffsets,
        K::CgProfile,
        K::Stubs,
        K::StubHelper,
        K::ObjcStubs,
        K::Got,
        K::ThreadPtrs,
        K::UnwindInfo,
    ];
    for kind in kinds {
        assert_eq!(SectionKind::of(kind.name().unwrap()), kind);
        assert!(kind.is(kind.name().unwrap()) && !kind.is("__text"));
    }
    for segment in [Segment::Text, Segment::Ld, Segment::Llvm, Segment::Dwarf] {
        assert_eq!(Segment::of(segment.name().unwrap()), segment);
    }
    assert!(SectionKind::Other.is("__text") && !SectionKind::Other.is("__got"));
    assert!(Segment::Other.is("__DATA") && !Segment::Other.is("__TEXT"));
}
