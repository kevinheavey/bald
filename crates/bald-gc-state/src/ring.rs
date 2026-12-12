/// A COMDAT group lives or dies as a unit, as in GNU ld and lld: each
/// member's slot names the next member, round the group, so marking one
/// marks them all. A file without any groups uses an empty vector.
pub struct GroupRing(Vec<u32>);
impl GroupRing {
    #[inline]
    pub fn next(&self, section: SectionId) -> Option<SectionId> {
        let &next = self.0.get(section.index())?;
        (next != u32::MAX).then(|| SectionId::from_u32(next))
    }
}
#[inline]
pub fn group_ring(obj: &FileRef) -> GroupRing {
    if obj.comdat_groups.is_empty() {
        return GroupRing(Vec::new());
    }
    let mut next = vec![u32::MAX; obj.sections.len()];
    for group in obj.comdat_groups {
        let members = group.members;
        for (index, member) in members.iter().enumerate() {
            if let Some(slot) = next.get_mut(member.index()) {
                *slot = members[(index + 1) % members.len()].get();
            }
        }
    }
    GroupRing(next)
}
