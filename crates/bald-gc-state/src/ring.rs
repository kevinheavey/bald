/// A COMDAT group lives or dies as a unit, as in GNU ld and lld: each
/// member's slot names the next member, round the group, so marking one
/// marks them all. Empty for a file without groups; `u32::MAX` outside one.
#[inline]
pub fn group_ring(obj: &FileRef) -> Vec<u32> {
    if obj.comdat_groups.is_empty() {
        return Vec::new();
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
    next
}
