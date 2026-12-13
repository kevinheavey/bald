// Empty prefix and one arbitrary extension. Use a wider independent sum and
// an exact executable count, including prefixes longer than the u8 counter.
#[kani::proof]
fn induction_preserves_checked_span_and_executable_count() {
    use crate::ImageSpan;

    let (branches, extra): (u64, u64) = kani::any();
    let start = ImageSpan::start(branches, extra);
    let islands = u128::from(branches) * 24;
    let max = u128::from(u64::MAX);
    assert!(start.is_some() == (islands <= max));
    if let Some(empty) = start {
        assert!(u128::from(empty.bytes) == (islands + u128::from(extra)).min(max));
        assert!(empty.code_outputs == 0 && empty.upper(true) == empty.bytes);
    }

    let (bytes, count, size, align, chars, unit): (u64, u64, u64, u64, u32, u64) = kani::any();
    let prefix = ImageSpan { bytes, code_outputs: count.min(255) as u8 };
    let result = prefix.append(size, align, chars, unit);
    let sum = u128::from(bytes) + u128::from(size) + u128::from(if align > unit { align } else { unit });
    let code = u128::from(count) + u128::from((chars >> 29) & 1);
    assert!(result.is_some() == (sum <= max));
    if let Some(next) = result {
        assert!(u128::from(next.bytes) == sum);
        assert!(u128::from(next.code_outputs) == code.min(255));
        assert!(next.upper(false) == next.bytes);
        assert!(next.upper(true) == if code >= 2 { u64::MAX } else { next.bytes });
        kani::cover!(count == 1 && code == 2 && sum < 32768, "second code output in a short span");
        kani::cover!(count == 255 && code == 256, "saturated executable count");
        kani::cover!(sum == max && align > unit, "last representable span");
    }
    kani::cover!(islands > max, "thunk count overflow");
    kani::cover!(sum > max && bytes.checked_add(size).is_some(), "alignment overflows");
}

// An arbitrary local site can witness the initial any(), pass retain(), and
// defeat the final all() independently of all other branches. Supply decoded
// offsets and a resolved target. Ordinary layouts obey the checked span;
// a tail between code outputs permits arbitrary post-growth PE addresses.
#[kani::proof]
fn induction_keeps_every_unreachable_local_site() {
    use crate::{BranchAddend, ImageSpan, OutputSectionId, Site, Target};
    use bald_pe_write_plan::Placement;

    let (bits, reach) = if kani::any() {
        (16, 32768_i64)
    } else if kani::any() {
        (21, 1048576_i64)
    } else {
        (28, 134217728_i64)
    };
    let (from, to, displacement): (u32, u32, i32) = kani::any();
    let (from, to, displacement) = (from & !3, to & !3, displacement & !3);
    let span = ImageSpan { bytes: kani::any(), code_outputs: kani::any() };
    let (cross, incremental): (bool, bool) = kani::any();
    kani::assume(span.code_outputs >= if cross { 2 } else { 1 });
    kani::assume((cross && incremental) || u64::from(from.abs_diff(to)) <= span.bytes);

    let addend = BranchAddend::new(displacement).unwrap();
    let source = Placement { out: OutputSectionId::from_usize_unchecked(0), ..Placement::default() };
    let out = OutputSectionId::from_usize_unchecked(usize::from(cross));
    let site = Site {
        object: 0,
        section: 0,
        relocation: 0,
        offset: u64::from(from),
        bits,
        #[cfg(target_pointer_width = "64")]
        addend,
        target: Target::Local(0, 0, addend),
    };
    let upper = span.upper(incremental);
    let first = site.needs_reservation(upper, 0, None);
    let retained = site.needs_reservation(upper, crate::THUNK_MARGIN, None);
    let direct = super::reaches_output(&site, source, Some(out), u64::from(to), 0);
    let delta = i64::from(to) + i64::from(displacement) - i64::from(from);
    if !(-reach..reach).contains(&delta) {
        assert!(first && retained && !direct);
    }
    assert!(direct == (!cross && (-reach..reach).contains(&delta)));
    assert!(!first || retained);
    kani::cover!(cross && incremental && span.bytes < 32768 && delta == -reach - 4, "grown backward branch");
    kani::cover!(!incremental && span.bytes < reach as u64 && delta == reach, "addend escapes a short span");
    kani::cover!(direct && delta == -reach, "inclusive negative boundary");
    kani::cover!(!first && retained, "margin alone keeps a site");
}
