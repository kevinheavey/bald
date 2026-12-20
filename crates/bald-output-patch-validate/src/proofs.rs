//! Check field admission and compare selective reads with eager restoration of all original writes.
use crate::{ValidatedPatchOperation, ValidatedRange, ValidatedWrite, original_field};
use bald_input_cache_patch::{FieldTarget, FieldWrite, PatchMode, PatchPlan};

#[kani::proof]
#[kani::unwind(10)]
fn original_field_matches_eager_restoration() {
    let image: [u8; 24] = kani::any();
    let start = usize::from(kani::any::<u8>());
    let width = usize::from(kani::any::<u8>());
    kani::assume(matches!(width, 1 | 2 | 4 | 8));
    let range = start..start + width;
    let count: usize = kani::any();
    kani::assume(count <= 2);

    // code_writes validates the length, order and disjointness of originals.
    let repairs: [ValidatedWrite; 2] = std::array::from_fn(|_| {
        let start = usize::from(kani::any::<u8>());
        let len = usize::from(kani::any::<u8>());
        kani::assume((1..=8).contains(&len) && start + len <= image.len());
        ValidatedWrite { output: ValidatedRange { start, end: start + len }, bytes: kani::any() }
    });
    kani::assume(count < 2 || repairs[0].output.end <= repairs[1].output.start);
    let originals = &repairs[..count];

    let mut eager = image;
    for repair in originals {
        let destination = repair.output.as_range();
        eager[destination.clone()].copy_from_slice(&repair.bytes[..destination.len()]);
    }
    let mut scratch = [0; 8];
    let actual = original_field(&image, range.clone(), crate::Originals(originals), &mut scratch);
    assert_eq!(actual, eager.get(range.clone()));
    kani::cover!(count == 0 && actual.is_some(), "direct read with no repairs");
    kani::cover!(
        count == 2
            && repairs[0].output.start < range.start
            && range.start < repairs[0].output.end
            && repairs[1].output.start < range.end
            && range.end < repairs[1].output.end,
        "both ends of the field are partially repaired"
    );
}

/// One data field at most. Keep the production admission, range and byte checks.
pub fn data_fields(plan: &PatchPlan, limit: usize) -> anyhow::Result<Vec<ValidatedPatchOperation<'_>>> {
    assert!(plan.files.len() == 1 && plan.metadata.is_none() && plan.build_id.is_none());
    assert!(plan.repairs.is_empty() && plan.originals.is_empty() && plan.code_rewrites.is_empty());
    super::check_pending(plan)?;
    Ok(match plan.files[0].secs.as_slice() {
        [] => vec![],
        [sec] => {
            let mode = &sec.output.as_ref().unwrap().mode;
            let PatchMode::FieldWrites { writes } = mode else { panic!("expected field") };
            let [write] = writes.as_slice() else { panic!("expected one field") };
            vec![ValidatedPatchOperation::FieldWrite(super::field_repair(write, limit)?)]
        }
        _ => panic!("unexpected sections"),
    })
}

fn admission<const OVERLAPS: bool>() {
    let strings: bool = kani::any();
    let writes: [FieldWrite; 3] = std::array::from_fn(|_| FieldWrite {
        output_offset: kani::any(),
        width: kani::any_where(|w: &u8| *w <= 9),
        value: kani::any(),
        target: if kani::any() { FieldTarget::SymbolName } else { FieldTarget::Section },
    });
    // The two adjacent sections own distinct ranges. A repair crossing
    // the boundary is invalid even though each byte has an owner.
    let end = |w: FieldWrite| u128::from(w.output_offset) + u128::from(w.width);
    let mut valid = true;
    let mut conflict = false;
    let mut duplicate = false;
    for (i, &w) in writes.iter().enumerate() {
        let name = w.target == FieldTarget::SymbolName;
        valid &= name == strings && if name { w.width == 1 } else { (1..=8).contains(&w.width) };
        valid &= w.output_offset >= 1 && (end(w) <= 12 || w.output_offset >= 12 && end(w) <= 24);
        for &v in &writes[..i] {
            let same = (w.output_offset, w.width, w.value) == (v.output_offset, v.width, v.value);
            duplicate |= same;
            conflict |= !same && u128::from(w.output_offset) < end(v) && u128::from(v.output_offset) < end(w);
        }
    }
    let result = super::checked_writes::<OVERLAPS>(24, &writes, strings, &[(1, 12), (12, 24)]);
    assert_eq!(result.is_ok(), valid && (OVERLAPS || !conflict));
    if let Ok(rows) = &result {
        let same = |w: &FieldWrite, v: &ValidatedWrite| {
            w.output_offset == v.output.start as u64
                && end(*w) == v.output.end as u128
                && w.value == u64::from_le_bytes(v.bytes)
        };
        assert!(writes.iter().all(|w| rows.iter().any(|v| same(w, v))));
        assert!(rows.iter().all(|v| writes.iter().any(|w| same(w, v))));
        for p in rows.windows(2) {
            assert!(p[0].output.start <= p[1].output.start);
            assert!(OVERLAPS || p[0].output.end <= p[1].output.start);
        }
        kani::cover!(duplicate && rows.len() == 2 && strings, "name duplicate");
        kani::cover!(!strings && rows.len() == 3, "three code repairs");
    }
    kani::cover!(valid && conflict, "conflicting owners");
    kani::cover!(end(writes[0]) > u128::from(u64::MAX), "end overflow");
    kani::cover!(writes[0].width == 0, "empty");
    kani::cover!(writes[0].width == 9, "too wide");
}

#[kani::proof]
#[kani::unwind(4)]
fn disjoint_repairs_agree_with_ownership() {
    admission::<false>();
}

#[kani::proof]
#[kani::unwind(4)]
fn overlapping_repairs_still_require_valid_fields() {
    admission::<true>();
}
