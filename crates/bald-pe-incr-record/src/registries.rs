/// Two data contributions need ordering even if their suffixes are equal.
/// Private code keeps its own slot in suffix order instead of entering a
/// table reflow that cannot account for its lack of public definitions.
#[derive(Default)]
struct Registries<'a>(FxHashMap<&'a [u8], bool>);

impl<'a> Registries<'a> {
    #[inline]
    fn join(&mut self, group: &'a [u8], repeated: bool) {
        self.0.entry(group).and_modify(|many| *many = true).or_insert(repeated);
    }

    #[inline(always)]
    fn note(&mut self, object: &'a CoffObject<'_>, placements: &[bald_pe_write_plan::Placement]) {
        for (si, placement) in placements.iter().enumerate() {
            if placement.dropped() || object.sections[si].characteristics & IMAGE_SCN_CNT_CODE != 0 {
                continue;
            }
            if let Some(group) = bald_pe_incr_refs::policy::group_of(object.section_name_at(si)) {
                self.join(group, false);
            }
        }
    }

    #[inline]
    fn merge(mut self, other: Self) -> Self {
        for (group, joined) in other.0 {
            self.join(group, joined);
        }
        self
    }

    #[inline]
    fn repeated(self) -> Vec<Vec<u8>> {
        self.0.into_iter().filter(|(_, joined)| *joined).map(|(group, _)| group.to_vec()).collect()
    }
}
