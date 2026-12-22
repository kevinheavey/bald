use super::{Error, Grouping, InputGroups, LldBrackets, Position};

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
