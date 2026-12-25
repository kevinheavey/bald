//! Which code keeps no debug information once a patch emptied that of the object it was folded into.
use bald_elf_replace_elf::{SYMBOL_SIZE, Symbol};
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Laid, Old, Plan};
use bald_elf_replace_state::State;
use bald_elf_types::{STT_FILE, STT_SECTION, STT_TLS};

/// Where the relocated sections of `object` are, as its new debug information says.
fn described<'a>(object: &'a Object<'_>, old: &'a Old, laid: &'a Laid) -> impl Iterator<Item = (u64, u64)> + 'a {
    object.elf.sections.iter().enumerate().filter_map(|(i, section)| {
        let present = old.present.as_ref().and_then(|present| present.get(&i)).copied();
        let placed = laid.live.get(i).is_some_and(|&live| live) || laid.verify.contains(&i);
        let address = present.or_else(|| laid.address.get(i).copied().flatten().filter(|_| placed))?;
        Some((address, section.size.max(1)))
    })
}

/// Fail if nothing describes code of `symtab`, the patch's symbol table, any more. LLD marks a section it folded dead in
/// the debug information of its own object, since the one it was folded into describes the code. When an edit takes that
/// one away, the code stays for the others, whose objects still call it dead.
pub fn check(
    image: &Image<'_>,
    state: &State,
    objects: &[(&Object<'_>, &Old)],
    keys: &[&str],
    plan: &Plan,
    symtab: &[u8],
) -> Result<(), String> {
    let Some(folds) = image.folds.as_deref().filter(|_| image.elf.find(b".debug_info").is_some()) else {
        return Ok(());
    };
    let shared = |address: u64| image.elf.offset_of(address).is_some_and(|offset| folds.holds(offset, 1));
    let patched = |key: &str| state.objects.iter().any(|object| object.key == key);
    // What the objects laid out whole described at addresses that others share. Of a full link's copies those are the
    // kept ones; an object that a patch laid out described the folded ones, too.
    let mut left: Vec<(u64, u64)> = Vec::new();
    for ((_, old), key) in objects.iter().zip(keys).filter(|((_, old), _)| old.present.is_none()) {
        left.extend(&old.held);
        if patched(key) {
            let names = old.globals.values().filter(|pinned| pinned.shared).map(|pinned| pinned.address);
            let locals = old.outside.iter().map(|&(_, address)| address);
            left.extend(names.chain(locals).filter(|&address| shared(address)).map(|address| (address, 1)));
        }
    }
    if left.is_empty() {
        return Ok(());
    }
    let again = objects.iter().zip(&plan.objects).filter(|((_, old), laid)| crate::rewrite::described(old, laid));
    let holds = bald_elf_replace_spans::holding(again.flat_map(|((object, old), laid)| described(object, old, laid)));
    left.retain(|&(at, _)| !holds(at, 1));
    left.sort_unstable();
    left.dedup_by(|next, kept| {
        let same = next.0 == kept.0;
        kept.1 = if same { next.1 } else { kept.1 };
        same
    });
    // An object that an earlier patch laid out whole describes what it has there, too.
    let mut elsewhere = vec![false; left.len()];
    for object in state.objects.iter().filter(|object| object.present.is_none() && !keys.contains(&&*object.key)) {
        let names = object.names.iter().map(|name| name.address.0);
        for address in names.chain(object.outside.iter().map(|&(_, address)| address)) {
            if let Ok(found) = left.binary_search_by_key(&address, |&(at, _)| at) {
                elsewhere[found] = true;
            }
        }
    }
    let mut described = elsewhere.into_iter();
    left.retain(|_| described.next() == Some(false));
    let used = (0..symtab.len() / SYMBOL_SIZE).filter_map(|i| Symbol::read(symtab, i * SYMBOL_SIZE)).any(|symbol| {
        let before = left.partition_point(|&(at, _)| at <= symbol.value);
        symbol.in_section()
            && !matches!(symbol.kind(), STT_SECTION | STT_FILE | STT_TLS)
            && left[..before].last().is_some_and(|&(at, size)| symbol.value - at < size)
    });
    if used {
        return Err("folded code would lose its only debug information".into());
    }
    Ok(())
}
