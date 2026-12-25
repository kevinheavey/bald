use bald_macho_ids::InputSectionId;
use bald_macho_input::MachoObject;

#[test]
fn weak_anchors_are_the_labels_before_a_loser_at_their_place() {
    let mut object = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
    let mut state = 1u64;
    for _ in 0..500 {
        let mut next = |limit: u64| {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % limit
        };
        (object.symbols, object.sym_sect) = (0..20)
            .map(|_| {
                let symbol = bald_macho_types::Nlist64 { n_strx: 0, n_type: 0, n_sect: 0, n_desc: 0, n_value: next(4) };
                (symbol, InputSectionId::from_u32(next(3) as u32))
            })
            .unzip();
        let losers: Vec<_> = (0..20).filter(|_| next(4) == 0).collect();
        object.lto_weak_losers = Some(Box::new(losers.clone()));
        let anchor = object.lto_weak_anchors();
        for index in 0..20 {
            let place = |index: usize| (object.sym_sect[index], object.symbols[index].n_value);
            assert_eq!(anchor(index), losers.iter().any(|&loser| index < loser && place(index) == place(loser)));
        }
    }
}
