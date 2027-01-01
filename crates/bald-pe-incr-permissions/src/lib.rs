//! Whether a re-placing PE patch's changed section permissions leave the
//! output sections' characteristics and routing as they are.
use bald_coff::CoffObject;
use bald_coff_types::subsection::Namespace;
use bald_pe_incr_model::{OutputState, permission_routing_changed};
use bald_pe_incr_place::place::{Layout, pdata_output};
use bald_pe_incr_section_flags::{combined_flags, flags_preserved, section_flags};
use bald_pe_incr_state::state::State;
use std::collections::BTreeMap;

#[inline]
fn paired<'a, O, L>(objects: &'a [O], layouts: &'a [L]) -> Result<impl Iterator<Item = (&'a O, &'a L)>, String> {
    if objects.len() != layouts.len() {
        return Err("permission checks lack corresponding object layouts".into());
    }
    Ok(objects.iter().zip(layouts))
}

const PERMISSIONS: u32 = 0xFE00_0000;

/// Whether a full link may route a section `name` with `chars` away from
/// `output`, which bears its name and whose inputs had the flags `before`:
/// LLD's makes another section of that name for other permissions. (GNU ld's
/// joins them, but which rule a link follows is not recorded.) `/section`
/// changes the output's own flags and `/merge` joins other names' to
/// `before`, so either may match. The names whose permissions LLD sets
/// itself keep theirs.
fn rerouted(output: &OutputState, name: &[u8], chars: u32, before: Option<u32>) -> bool {
    output.name == name
        && !matches!(name, b".idata" | b".edata" | b".rsrc" | b".CRT")
        && (output.chars ^ chars) & PERMISSIONS != 0
        && before.is_none_or(|before| (before ^ chars) & PERMISSIONS != 0)
}

/// The flags of the inputs of output `out` in a sorted summary.
fn flags_of(summary: &[u64], out: u32) -> Option<u32> {
    let word = *summary.get(summary.partition_point(|&word| word >> 32 < u64::from(out)))?;
    ((word >> 32) as u32 == out).then_some(word as u32)
}

#[inline(always)]
pub fn check(
    state: &mut State,
    objects: &[(usize, CoffObject<'_>)],
    layouts: &[Layout],
    headers: &bald_pe_incr_tables::headers::Headers,
    image: &mut bald_pe_incr_image::image::Image<'_>,
) -> Result<(), String> {
    let mut changed = BTreeMap::new();
    let pdata_out = pdata_output(state);
    for ((index, object), layout) in paired(objects, layouts)? {
        let sections = layout.placed.iter().map(|p| (p.out, object.sections[p.section].characteristics));
        let pdata = layout.pdata.iter().filter_map(|&si| Some((pdata_out?, object.sections[si].characteristics)));
        let now = section_flags(sections.chain(pdata));
        let old = &state.objects[*index].section_flags;
        for placed in &layout.placed {
            let chars = object.sections[placed.section].characteristics;
            let output = state.outputs.get(placed.out as usize).ok_or("a contribution has no output section")?;
            let name = Namespace::of(object.section_name_at(placed.section)).bytes();
            // The object's own earlier flags answer without reading them all.
            let own = flags_of(old.as_slice(), placed.out);
            // Of a name's outputs, `/merge` moves only the first, whose
            // permissions are not recorded: the object must keep its own.
            let moved = output.name != name
                && own
                    .zip(flags_of(now.as_slice(), placed.out))
                    .is_some_and(|(old, now)| (old ^ now) & PERMISSIONS != 0);
            if moved
                || rerouted(output, name, chars, own) && {
                    let all = combined_flags(state.objects.iter().map(|o| o.section_flags.as_slice()));
                    rerouted(output, name, chars, flags_of(all.as_slice(), placed.out))
                }
            {
                return Err("changed permissions alter physical output section routing".into());
            }
        }
        if permission_routing_changed(&state.outputs, old.as_slice(), now.as_slice()) {
            return Err("changed permissions alter physical output section routing".into());
        }
        if now != *old {
            changed.insert(*index, now);
        }
    }
    if changed.is_empty() {
        return Ok(());
    }
    let before = combined_flags(state.objects.iter().map(|o| o.section_flags.as_slice()));
    let after = combined_flags(
        state.objects.iter().enumerate().map(|(i, o)| changed.get(&i).unwrap_or(&o.section_flags).as_slice()),
    );
    let valid = !permission_routing_changed(&state.outputs, before.as_slice(), after.as_slice())
        && (before == after
            || flags_preserved(before.as_slice(), after.as_slice(), |out| {
                state.outputs.get(out as usize).map(|o| o.chars)
            }));
    if !valid && !bald_pe_incr_ordered::content::repair(state, before.as_slice(), after.as_slice(), headers, image)? {
        return Err("changed contributions alter output section characteristics".into());
    }
    for (index, now) in changed {
        state.objects[index].section_flags = now;
    }
    Ok(())
}

#[test]
fn permission_checks_cannot_skip_a_final_object() {
    let objects = [1, 2];
    assert!(paired(&objects, &[false]).is_err());
    assert!(paired(&objects[..1], &[false, true]).is_err());
    assert_eq!(paired(&objects, &[false, true]).unwrap().last(), Some((&2, &true)));
}

#[test]
fn flags_are_those_of_the_output_asked_for() {
    let summary = [(1 << 32) | 5, (4 << 32) | 6, (9 << 32) | 7];
    let flags = [0, 1, 3, 4, 9, 10].map(|out| flags_of(&summary, out));
    assert_eq!(flags, [None, Some(5), None, Some(6), Some(7), None]);
}
