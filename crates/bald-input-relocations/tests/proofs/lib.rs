use super::{Rela, RelaTables, Relocations, TableBuilder, VacantTarget};

fn check(view: RelaTables<'_>, expected: &[Option<u64>; 4]) {
    let section = kani::any_where(|i: &usize| *i < 4);
    let rows = view.get(section);
    assert_eq!(rows.len(), usize::from(expected[section].is_some()));
    assert_eq!(rows.get(0).map(|r| r.r_offset), expected[section]);
    assert!(view.get(4).is_empty());
}

#[kani::proof]
#[kani::unwind(5)]
fn installed_prefix_and_replacement_preserve_section_identity() {
    let rows = [1, 2, 3, 4].map(|r_offset| Rela { r_offset, r_info: 0, r_addend: 0 });
    let mut slots = [0; 4];
    let mut buf = [std::mem::MaybeUninit::uninit(); 3];
    let mut builder = TableBuilder { buf: &mut buf, len: 0 };
    let mut expected = [None; 4];
    let count = kani::any_where(|n: &usize| *n <= 3);
    for i in 0..count {
        let section = kani::any_where(|n: &usize| (1..=3).contains(n));
        let target = VacantTarget::check(&slots, section);
        assert_eq!(target.is_some(), expected[section].is_none());
        if let Some(target) = target {
            builder.install(&mut slots, target, Relocations::Full(std::slice::from_ref(&rows[i])));
            expected[section] = Some(rows[i].r_offset);
            assert_eq!(builder.len, i + 1);
            assert_eq!(slots[section], (i + 1) as u32);
        } else {
            kani::cover!(i == 2, "duplicate rejected before finish");
            return;
        }
    }
    let tables = builder.finish();
    assert_eq!(tables.len(), count);
    let view = RelaTables { slots: &slots, tables, deferred: kani::any() };
    check(view, &expected);
    let replace = kani::any_where(|n: &usize| (1..=3).contains(n));
    let mut updated = [0; 4];
    let new = view.replace_into(&mut updated, replace, &rows[3..]);
    assert_eq!(new.len(), count + 1);
    assert_eq!(updated[replace], (count + 1) as u32);
    kani::cover!(count == 3 && slots[1] == 3 && slots[2] == 2 && slots[3] == 1, "full reverse order");
    kani::cover!(expected[replace].is_none() && count == 2, "install missing table");
    expected[replace] = Some(4);
    check(RelaTables { slots: &updated, tables: &new, deferred: view.deferred }, &expected);
}
