use super::{BoundTarget, FieldTarget, Member, Scalar, Writes};
use bald_elf_incr_endbr_codec::Binding;

fn row(index: u32, addend: i64) -> [u8; 24] {
    let mut row = [0; 24];
    row[8..12].copy_from_slice(&bald_elf_types::R_X86_64_64.to_le_bytes());
    row[12..16].copy_from_slice(&index.to_le_bytes());
    row[16..].copy_from_slice(&addend.to_le_bytes());
    row
}

// A whole ET_EXEC absolute field. Binding 3 is deliberately absent.
// Use the actual prior field as input to the next repair, including no-ops.
#[kani::proof]
#[kani::unwind(4)]
fn two_repairs_use_the_selected_binding_and_addend() {
    let addresses: [u64; 2] = kani::any();
    let binding = |index, address| Binding { index, address, gnu_hidden: false };
    let member = Member {
        bindings: vec![binding(1, addresses[0]), binding(2, addresses[1])],
        name: String::new(),
        heads: vec![],
        references: vec![],
        owner: None,
    };
    let mut symbol = 1;
    let mut addend: i64 = kani::any();
    let mut image = addresses[0].wrapping_add_signed(addend);
    let offset: u64 = kani::any();
    for step in 0..2 {
        let index = kani::any_where(|i: &u32| (1..=3).contains(i));
        let next: i64 = kani::any();
        let old = BoundTarget::resolve(&member, &row(symbol, addend)).unwrap();
        let target = BoundTarget::resolve(&member, &row(index, next));
        assert_eq!(target.is_some(), index != 3);
        let Some(target) = target else {
            kani::cover!(step == 1, "second edit has no binding");
            return;
        };
        let fresh = (i128::from(addresses[index as usize - 1]) + i128::from(next)) as u64;
        let writes = target.repair(old, Scalar::Absolute64, &image.to_le_bytes(), offset).unwrap();
        assert_eq!(writes.changed(), image != fresh);
        match writes {
            Writes::Empty => {}
            Writes::One(w) => {
                assert!(w.target == FieldTarget::Section);
                assert_eq!(w.output_offset, offset);
                assert_eq!(w.width, 8);
                image = w.value;
            }
            Writes::Fragments(_) => panic!("whole field fragmented"),
        }
        assert_eq!(image, fresh);
        kani::cover!(step == 1 && symbol != index && addend == next, "second edit changes symbol");
        kani::cover!(step == 1 && symbol == index && addend != next, "second edit changes addend");
        symbol = index;
        addend = next;
    }
}
