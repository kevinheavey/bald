use super::{Bracket, Error, Grouping, InputGroups, LldBrackets, Position};

#[kani::proof]
#[kani::unwind(48)]
fn archive_group_transition() {
    let mut groups: InputGroups = kani::any();
    let ordinal = groups.ordinal.get();
    let (lld, depth) = match groups.grouping {
        Grouping::Gnu { depth } => (false, depth),
        Grouping::Lld => (true, 0),
    };
    let (grouped, lib) = match groups.lld.position {
        Position::Outside => (false, false),
        Position::Group => (true, false),
        Position::LibraryGroup => (true, true),
        Position::UngroupedLibrary => (false, true),
    };
    let coff_lazy = groups.coff_lazy;
    let prior_error = groups.lld_error();
    let (open, library): (bool, bool) = kani::any();
    let event = match (open, library) {
        (true, false) => Bracket::StartGroup,
        (false, false) => Bracket::EndGroup,
        (true, true) => Bracket::StartLib,
        (false, true) => Bracket::EndLib,
    };
    let allocate = open && if lld { !grouped } else { depth == 0 };
    let id_overflow = allocate && ordinal == u32::MAX;
    let depth_overflow = !lld && open && !library && depth == u32::MAX;
    let overflow = id_overflow || depth_overflow;
    let stray = !lld && !open && !library && depth == 0;
    let result = groups.advance(event);
    let expected_error = if id_overflow {
        Some("too many archive groups")
    } else if depth_overflow {
        Some("archive groups nested too deeply")
    } else if stray {
        Some("group ended before it began")
    } else {
        None
    };
    assert_eq!(result.err(), expected_error);
    if overflow {
        assert_eq!(groups.ordinal.get(), ordinal);
        assert_eq!(groups.coff_lazy, coff_lazy);
        assert_eq!(groups.lld.position.grouped(), grouped);
        assert_eq!(groups.lld.position.lazy(), lib);
        assert!(match groups.grouping {
            Grouping::Lld => lld,
            Grouping::Gnu { depth: after } => !lld && after == depth,
        });
        assert_eq!(groups.lld_error(), prior_error);
        kani::cover!(allocate && ordinal == u32::MAX, "the last group ID is exhausted");
        return;
    }
    let next_id = ordinal + u32::from(allocate);
    let next_depth = if library {
        depth
    } else if open {
        depth.saturating_add(1)
    } else {
        depth.saturating_sub(1)
    };
    let grouped_after = if lld { open } else { next_depth != 0 };
    let lazy = if library { open } else { coff_lazy.unwrap_or(lib) };
    assert_eq!(groups.ordinal.get(), next_id);
    assert_eq!(groups.lazy(), lazy);
    assert_eq!(groups.group(), if grouped_after { next_id } else { 0 });
    assert_eq!(groups.operand_group(), if grouped_after || !lld && lazy { next_id } else { 0 });
    if let Grouping::Gnu { depth } = groups.grouping {
        assert_eq!(depth, next_depth)
    }
    let error = match (open, library) {
        (true, true) if lib => Some("nested --start-lib"),
        (true, true) if grouped => Some("may not nest --start-lib in --start-group"),
        (true, false) if grouped => Some("nested --start-group"),
        (false, true) if !lib => Some("stray --end-lib"),
        (false, false) if !grouped => Some("stray --end-group"),
        _ => None,
    };
    assert_eq!(groups.lld_error(), prior_error.or(error));
}

// Used by input-scope proofs in bald-args-state. Keep arbitrary private counters
// available to verification without opening a state-construction API to callers.
impl kani::Arbitrary for InputGroups {
    fn any() -> Self {
        let (lld, grouped, lib, ordinal, depth): (bool, bool, bool, super::scan::Ordinal, u32) = kani::any();
        let position = match (grouped, lib) {
            (false, false) => Position::Outside,
            (true, false) => Position::Group,
            (false, true) => Position::UngroupedLibrary,
            (true, true) => Position::LibraryGroup,
        };
        let prior = match kani::any_where(|i: &u8| *i < 6) {
            0 => None,
            1 => Some(Error::NestedGroup),
            2 => Some(Error::StrayEndGroup),
            3 => Some(Error::NestedLib),
            4 => Some(Error::LibInGroup),
            _ => Some(Error::StrayEndLib),
        };
        let coff_lazy: Option<bool> = kani::any();
        InputGroups {
            grouping: if lld { Grouping::Lld } else { Grouping::Gnu { depth } },
            ordinal,
            coff_lazy,
            lld: LldBrackets { position, first_error: prior, lib_open: lib, lib_error: None },
        }
    }
}
