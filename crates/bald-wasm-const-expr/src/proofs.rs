use super::{Body, Decoded, Expression, Reference};
#[kani::proof]
#[kani::unwind(3)]
fn binding_is_atomic_and_ordered() {
    let kinds = kani::any::<[u8; 2]>().map(|k| [0, 2, 6][usize::from(k % 3)]);
    let ids: [u32; 2] = kani::any();
    let lookup = |(kind, id): (u8, u32)| (id < 2).then_some(id).map(|x| x.wrapping_add(u32::from(kind) + 3));
    let make = |i: usize| Reference {
        start: i,
        end: i + 1,
        kind: match kinds[i] {
            0 => super::Operand::Function,
            2 => super::Operand::Global,
            _ => {
                if kani::any() {
                    super::Operand::TypeIndex
                } else {
                    super::Operand::SignedHeapType
                }
            }
        },
        index: ids[i],
    };
    let mut expr = Expression {
        body: Body::Decoded(Box::new(Decoded { bytes: vec![1, 2], references: vec![make(0), make(1)] })),
        symbols: vec![(0, 42)],
    };
    let success = ids[0] < 2 && ids[1] < 2;
    assert_eq!(expr.bind_with(lookup, 2).is_ok(), success);
    let Body::Decoded(body) = expr.body else { panic!() };
    let mut next = 0;
    for i in 0..2 {
        let mut index = ids[i];
        if success && kinds[i] != 6 {
            index += 3 + u32::from(kinds[i]);
            assert_eq!(expr.symbols[next], (kinds[i], index));
            next += 1;
        }
        assert_eq!(body.references[i].index, index);
        assert_eq!(body.references[i].kind.code(), kinds[i]);
    }
    if success {
        assert_eq!(expr.symbols.len(), next);
    } else {
        assert_eq!(expr.symbols.as_slice(), &[(0, 42)]);
    }
    kani::cover!(kinds[0] != 6 && ids[0] < 2 && ids[1] >= 2, "late failure");
    kani::cover!(success && kinds == [6, 2], "type and global");
}
