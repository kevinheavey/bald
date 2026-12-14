// Start with the sorted, tie-resolved coverage supplied by finish. Three
// code boundaries and the end of text suffice for a dropped intermediate
// row to compete with the sentinel, even after a change of description.
#[allow(dead_code, reason = "called from Kani substitutions")]
mod diagnostics {
    pub(super) fn internal(_: impl Into<String>) -> anyhow::Error {
        panic!("invalid reservation")
    }
    pub(super) fn range(_: std::fmt::Arguments<'_>) -> anyhow::Error {
        panic!("unexpected range rejection")
    }
    pub(super) fn drop(_: &mut anyhow::Error) {
        panic!("unexpected error")
    }
}

fn description() -> u32 {
    if kani::any() { 1 } else { 0x8000_0000 | kani::any::<u32>() }
}

// After any prefix of distinct, covered functions only the last
// description affects elision. None is the initial state. External
// references may have identical words but refer to different tables.
fn check_merge_step() {
    use super::{Description, Walk, unwind_kind};
    let prior = match kani::any::<u8>() {
        0 => None,
        1 => Some(Description::CantUnwind),
        2 => Some(Description::Table),
        _ => Some(Description::Inline(kani::any::<u32>() | 0x8000_0000)),
    };
    let (word, relocated, merge): (u32, bool, bool) = kani::any();
    let mut walk = Walk { last: prior, merge };
    let keep = walk.keeps(unwind_kind(word, relocated));
    let (next, expected) = if relocated || (word < 0x8000_0000 && word != 1) {
        (Description::Table, true)
    } else if word == 1 {
        (Description::CantUnwind, prior != Some(Description::CantUnwind))
    } else {
        let inline = Description::Inline(word);
        (inline, !merge || prior != Some(inline))
    };
    assert!(keep == expected);
    assert!(walk.last == Some(next) && walk.merge == merge);
    kani::cover!(
        merge && prior == Some(Description::Table) && relocated && word == 1 && keep,
        "a relocated CANTUNWIND word keeps a second table reference"
    );
}

#[kani::proof]
#[kani::stub(bald_error::internal, diagnostics::internal)]
#[kani::stub(anyhow::__private::format_err, diagnostics::range)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, diagnostics::drop)]
#[kani::unwind(5)]
fn exidx_merge_respects_every_boundary_and_terminal() {
    check_merge_step();
    let table = kani::any::<u32>();
    kani::assume(table <= u32::MAX - 31);
    let [a, b, c, end] = kani::any::<[u32; 4]>();
    kani::assume(a < b && b < c && c < end);
    // Every target fits PREL31 in any of the four row positions,
    // including displacements across the 32-bit address boundary.
    for addr in [a, b, c, end] {
        let delta = addr.wrapping_sub(table) as i32;
        kani::assume((-0x4000_0000 + 24..0x4000_0000).contains(&delta));
    }
    let (x, y, z) = (description(), description(), description());
    let (big, merge, lld) = kani::any::<(bool, bool, bool)>();
    // Identify all run starts, including equal inline words if merging
    // was disabled. GNU needs the end row only for a change to CANTUNWIND.
    let need_b = y != x || (!merge && y != 1);
    let need_c = z != y || (!merge && z != 1);
    let need_end = lld || z != 1;
    let count = 1 + usize::from(need_b) + usize::from(need_c) + usize::from(need_end);
    let slots = kani::any_where(|n: &usize| *n >= count && *n <= 4);
    let section = super::OutputSection {
        name: Default::default(),
        flags: 0,
        sh_type: 0,
        script_command: None,
        align: 4,
        size: 8 * slots as u64,
        entsize: 0,
        addr: table.into(),
        lma: Default::default(),
        offset: Default::default(),
        rank: 0,
        mbind_node: 0,
        inputs: Default::default(),
        script_name_primary: false,
        backend_metadata: Default::default(),
        script_input_policy: Default::default(),
    };
    let entries = vec![
        (u64::from(a), x, None, true),
        (u64::from(b), y, None, y != 1 || kani::any()),
        (u64::from(c), z, None, z != 1 || kani::any()),
        (u64::from(end), 1, None, false),
    ];
    let original: [u8; 36] = kani::any();
    let mut image = original;
    let result = super::write_table(&mut image, &section, &[], entries, (big, merge), lld.then_some(end.into()), None);
    assert!(result.is_ok());
    let probe = kani::any_where(|p: &usize| *p >= 8 * slots && *p < image.len());
    assert_eq!(image[probe], original[probe]);
    let i = kani::any_where(|p: &usize| *p < slots);
    let word = |at: usize| {
        let bytes = image[at..at + 4].try_into().unwrap();
        if big { u32::from_be_bytes(bytes) } else { u32::from_le_bytes(bytes) }
    };
    let raw = word(8 * i);
    assert!(raw < 0x8000_0000);
    let displacement = if raw >= 0x4000_0000 { raw | 0x8000_0000 } else { raw };
    let place = table + 8 * i as u32;
    let function = place.wrapping_add(displacement);
    let descriptor = word(8 * i + 4);
    if lld && i + 1 == slots {
        assert!(function == end);
        assert_eq!(descriptor, 1);
    }
    // Optional entries have increasing priority by address. Calculate
    // ranks independently of the writer's mutable row counter.
    let include_b = need_b || slots > count;
    let include_c = need_c || slots > count + usize::from(!need_b);
    let (target, expected) = if i == 0 {
        (a, x)
    } else if include_b && i == 1 {
        (b, y)
    } else if include_c && i == 1 + usize::from(include_b) {
        (c, z)
    } else {
        (end, 1)
    };
    assert_eq!(function, target);
    assert_eq!(descriptor, expected);
    kani::cover!(lld && x != 1 && y == 1 && z == 1 && slots == 3 && i == 2, "terminal wins over merged middle row");
    kani::cover!(!lld && x == 1 && y == 1 && z == 1 && slots == 1, "GNU omits redundant terminal");
    kani::cover!(lld && merge && x == y && y != 1 && slots > count, "spare inline row");
    kani::cover!(!merge && y == z && z != 1 && slots == 4, "repeated inline descriptions retained");
    kani::cover!(big && function < table && displacement < 0x4000_0000, "big-endian displacement through wrap");
    kani::cover!(!big && function > table && displacement >= 0x8000_0000, "little-endian displacement through wrap");
}
