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
    roles: &[Option<Comdat>],
    gnu_ld: bool,
    live: impl Fn(usize) -> bool,
) -> bool {
    // The names of the symbols in each section.
    let names = std::cell::OnceCell::new();
    let named = |section: usize, suffix: &[u8]| {
        let names = names.get_or_init(|| {
            let mut names = FxHashSet::default();
            for symbol in object.symbols.iter() {
                names.insert((symbol.section_number, plain(object.symbol_name(&symbol))));
            }
            names
        });
        i32::try_from(section + 1).is_ok_and(|section| names.contains(&(section, plain(suffix))))
    };
    let table = |section: usize, leader: usize| {
        let name = object.section_name_at(section);
        // GNU ld keeps the tables of its script and the names that are not a compiler's.
        if gnu_ld && (bald_pe_gnu_reach::keep::section(name, false) || !name.starts_with(b".")) {
            return false;
        }
        const ORDINARY: [&[u8]; 8] =
            [b".text", b".bss", b".pdata", b".xdata", b".tls", b".idata", b".eh_frame", b".gcc_except_table"];
        if bald_pe_incr_refs::policy::runtime_list(name) {
            return true;
        }
        let Some(name) = SubsectionName::parse(name) else { return false };
        let namespace = name.namespace().bytes();
        // `.text.unlikely$NAME` and `.data.rel.ro$NAME` are of the kind before the second dot.
        let kind = namespace.iter().skip(1).position(|&byte| byte == b'.').map_or(namespace, |at| &namespace[..=at]);
        match kind {
            // Compilers name such a COMDAT's section after its leader, or put
            // it with the type information (`.rdata$r`, `.data$rs`).
            b".rdata" | b".data" => {
                let suffix = name.suffix().bytes();
                let own = matches!(roles[leader], Some(Comdat::Leader { key, .. }) if plain(key.name(object)) == plain(suffix));
                !matches!(suffix, b"r" | b"rs") && !own && !named(leader, suffix)
            }
            _ => !ORDINARY.contains(&kind) && !kind.starts_with(b".debug"),
        }
    };
    (0..object.sections.len()).any(|section| {
        let Some(leader) = association_owner(roles, section) else { return false };
        table(section, leader)
            && live(section)
            && match roles[leader] {
                Some(Comdat::Leader { key, .. }) => {
                    !object.directive_values(DirectiveOption::Include).any(|name| name == key.name(object))
                }
                role => role.is_some(),
            }
    })
}

/// A symbol's name without what the target or the compiler puts around it.
fn plain(name: &[u8]) -> &[u8] {
    let start = name.iter().position(|byte| !b"._@L\x01".contains(byte)).unwrap_or(name.len());
    let name = &name[start..];
    match name.iter().rposition(|byte| !byte.is_ascii_digit()) {
        Some(at) if name[at] == b'@' => &name[..at],
        _ => name,
    }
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
