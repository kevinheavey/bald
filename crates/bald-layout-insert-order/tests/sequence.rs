use bald_elf_types::{SHF_ALLOC, SHT_PROGBITS};
use bald_layout_insert_order::sequence::Sequence;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::OutSecs;

#[test]
fn sections_move_as_in_a_vector() {
    let mut seed = 1u32;
    let mut random = |limit: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit
    };
    for round in 0..1_000 {
        let count = 1 + random(12);
        let mut outputs = OutSecs::default();
        let mut order = Vec::new();
        for index in 0..count {
            let id = outputs.add_unique(format!(".s{}", random(8)).as_bytes(), SHF_ALLOC, SHT_PROGBITS);
            if random(2) == 0 {
                outputs.secs[id].set_script_index(random(6));
            }
            // The last may have no place in the order.
            if index + 1 < count || random(2) == 0 {
                order.insert(random(order.len() + 1), id);
            }
        }
        let outputs = &outputs.secs;
        let mut sequence = Sequence::new(outputs, &order, if round % 2 == 0 { 1 } else { 9 });
        for _ in 0..8 {
            let out: Option<OutputSectionId> = (!order.is_empty()).then(|| order.remove(random(order.len())));
            out.into_iter().for_each(|id| sequence.remove(id));
            assert!(sequence.iter().eq(order.iter().copied()));
            for name in (0..8).map(|index| format!(".s{index}").into_bytes()) {
                let named = |id: &OutputSectionId| outputs[*id].name.as_ref() == name;
                assert_eq!(sequence.first_named(&name), order.iter().copied().find(named));
                assert_eq!(sequence.last_named(&name), order.iter().copied().rfind(named));
                let owned = |id: &OutputSectionId| named(id) && outputs[*id].script_index().is_some();
                assert_eq!(sequence.any_named(&name, |s| s.script_index().is_some()), order.iter().any(owned));
            }
            for command in 0..6 {
                let of = |id: &OutputSectionId| outputs[*id].script_index() == Some(command);
                assert_eq!(sequence.first_of(command), order.iter().copied().find(of));
            }
            if let Some(id) = out {
                let at = random(order.len() + 1);
                let place = if at == 0 { sequence.start() } else { order[at - 1].index() };
                sequence.insert_after(place, id);
                order.insert(at, id);
                assert_eq!(sequence.before(id.index()), place);
                assert_eq!(sequence.after(id.index()), order.get(at + 1).copied());
            }
        }
        assert!(sequence.iter().eq(order.iter().copied()));
    }
}
