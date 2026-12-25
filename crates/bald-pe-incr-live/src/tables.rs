//! Table entries that go with a collected COMDAT. Unused code and data that
//! stay do no harm, but an entry of a table that the program walks, such as
//! a `.CRT$XCU` initializer, takes effect by being in the image.
use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use bald_coff_types::subsection::SubsectionName;
use bald_pe_comdat::{Comdat, association_owner};
use bald_pe_incr_dependencies::{UserTraversal, each_user, names};
use bald_pe_incr_state::state::{PATCHED, State};
use rustc_hash::FxHashSet;

/// Whether `object` has such an entry among its `live` sections, which GC
/// could leave out. Compilers name the variable of an initializer in an
/// `/INCLUDE` directive, which keeps it whatever uses it.
pub(super) fn entry(
    object: &CoffObject<'_>,
    roles: &[Option<Comdat<'_>>],
    gnu_ld: bool,
    live: impl Fn(usize) -> bool,
) -> bool {
    let table = |name: &[u8]| {
        // GNU ld keeps the tables of its script and the names that are not a compiler's.
        if gnu_ld && (bald_pe_gnu_reach::keep::section(name, false) || !name.starts_with(b".")) {
            return false;
        }
        // Of ordinary sections with suffixes few are tables, and nothing tells which.
        const ORDINARY: [&[u8]; 9] =
            [b".text", b".rdata", b".data", b".bss", b".pdata", b".xdata", b".tls", b".debug", b".idata"];
        bald_pe_incr_refs::policy::runtime_list(name)
            || SubsectionName::parse(name).is_some_and(|name| !ORDINARY.contains(&name.namespace().bytes()))
    };
    (0..object.sections.len()).any(|section| {
        roles[section].is_some()
            && table(object.section_name_at(section))
            && live(section)
            && match association_owner(roles, section).and_then(|leader| roles[leader]) {
                Some(Comdat::Leader { key, .. }) => {
                    !object.directive_values(DirectiveOption::Include).any(|name| name == key)
                }
                role => role.is_some(),
            }
    })
}

/// Refuse a patch whose objects no longer reach (`reached`) a definition of
/// an unchanged object that they referred to before, where that may have been
/// all that kept such an entry.
pub(super) fn keep_their_users(state: &State<'_>, reached: &FxHashSet<u128>) -> Result<(), String> {
    let patched = |object: u32| state.in_patch.contains(&(object as usize));
    if !(state.collected.as_ref()).is_some_and(|table| table.entries().iter().any(|&object| !patched(object))) {
        return Ok(());
    }
    let lost = |key: u128| !reached.contains(&key) && super::held_outside(state, key);
    // What an object refers to is as the last patch of it recorded, or else the full link.
    let recorded = (state.referencer_objects.iter().enumerate())
        .filter(|&(_, &object)| patched(object) && !state.superseded(object))
        .map(|(at, _)| {
            let entry = state.referencers.partition_point(|entry| entry.1 as usize <= at) - 1;
            state.names.at(state.referencers[entry].0 as usize).0
        });
    // The names that many objects refer to, or that a root or an alias names.
    let many = names(&state.overflow_users)
        .filter(|&name| {
            let users = each_user(&state.overflow_users, name, state.objects.len(), |object| {
                !patched(object) || state.superseded(object)
            });
            !matches!(users, Some(UserTraversal::Complete { .. }))
        })
        .map(|name| state.names.at(name as usize).0);
    let since = (state.referenced.iter()).filter(|entry| entry.0 != PATCHED && patched(entry.1)).map(|entry| entry.0);
    if recorded.chain(many).chain(since).any(lost) {
        return Err("a full link may drop a table entry whose COMDAT the edit no longer uses".into());
    }
    Ok(())
}
