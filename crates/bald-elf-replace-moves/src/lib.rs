use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_inputs_tables::Tables;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::{from_cache, from_state, stable};
use bald_elf_replace_plan::Old;
use bald_elf_replace_refused::Movement;
use bald_elf_replace_state::State;
use bald_input_cache_format::Loaded;
use bald_performance_policy::fast_relink::PRODUCTION;
use rustc_hash::FxHashSet;

pub const MOST_OBJECTS: usize = 2048;

/// Names that can move because every recorded object naming them is now fully adopted.
#[derive(Default)]
pub struct Closure {
    names: FxHashSet<Vec<u8>>,
    promotions: Vec<Vec<u8>>,
    rounds: u8,
}

impl Closure {
    pub fn names(&self) -> &FxHashSet<Vec<u8>> {
        &self.names
    }
    pub fn promotions(&self) -> &[Vec<u8>] {
        &self.promotions
    }

    #[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
    pub fn include<'a>(
        mut self,
        par: &bald_par::Par,
        request: Movement,
        ordinary: bool,
        required: &FxHashSet<Vec<u8>>,
        image: &Image<'_>,
        changed: &mut Vec<Changed<'a>>,
        (shelf, tables): (&'a Shelf<'_, '_, '_>, &std::cell::OnceCell<Tables<'a>>),
    ) -> Result<Self, String> {
        if self.rounds == 3 {
            return Err("moved data keeps reaching more objects".into());
        }
        let names = match request {
            Movement::Addresses(names) => names,
            Movement::Promote(name) => {
                // The cache and command must describe the same direct inputs. A path
                // ending in ')' is interpreted as an archive member by dependent discovery.
                let direct = |(key, entry): (&&[u8], &bald_input_cache_format::EntryView<'_>)| {
                    entry.nsyms > 0
                        && std::str::from_utf8(key)
                            .is_ok_and(|s| !s.ends_with(')') && stable(s) == s && shelf.order.contains_key(s))
                };
                let complete = || {
                    shelf.others.noted().is_some_and(|paths| {
                        paths.len() == shelf.loaded.index.len()
                            && paths.iter().all(|s| shelf.loaded.index.contains_key(s.as_bytes()))
                    })
                };
                if !ordinary
                    || image.elf.header.machine != bald_elf_types::EM_X86_64
                    || image.pie
                    || image.dynamic.is_some()
                    || self.promotions.contains(&name)
                    || !complete()
                    || !shelf.loaded.index.iter().all(direct)
                {
                    return Err(format!(
                        "a new strong definition of {} needs a full link",
                        String::from_utf8_lossy(&name)
                    ));
                }
                self.promotions.push(name.clone());
                vec![name]
            }
        };
        if names.iter().any(|name| required.contains(name)) {
            return Err("a name the link itself refers to would move".into());
        }
        self.names.extend(names);
        dependents(par, shelf.loaded, image, shelf.state, changed, shelf, tables, &self.names)?;
        self.rounds += 1;
        Ok(self)
    }
}

/// Add to `changed` the unchanged objects that name one of `names`, data
/// the patch moves: nothing forwards a read of data's old address, so each
/// is laid out again, as an edited object is, and reads it where it is.
/// A shared library finds it by name.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn dependents<'a>(
    par: &bald_par::Par,
    loaded: &Loaded<'_>,
    image: &Image<'_>,
    state: Option<&State>,
    changed: &mut Vec<Changed<'a>>,
    shelf: &'a Shelf<'_, '_, '_>,
    tables: &std::cell::OnceCell<Tables<'a>>,
    names: &FxHashSet<Vec<u8>>,
) -> Result<(), String> {
    let narrowed = std::cell::OnceCell::new();
    let tables = tables.get().unwrap_or_else(|| narrowed.get_or_init(|| shelf.holding(par, names)));
    let users = tables.users(par, names).ok_or("data moves, and an input that may read it is unreadable")?;
    let held: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let reached = held.len() + users.iter().filter(|(recorded, _)| !held.contains(stable(recorded).as_str())).count();
    let most = PRODUCTION.replace_sooner_objects(image.elf.data.len() as u64, bald_elf_replace_budget::rustc(loaded));
    if reached > most {
        return Err(format!("what moves reaches {reached} objects, more than {most}, which a full link places sooner"));
    }
    // Told before a user is read: laying them out is most of what this costs.
    let relocatable = |data: &[u8]| data.get(16..18) == Some(&bald_elf_types::ET_REL.to_le_bytes());
    let fresh = users.iter().filter(|(recorded, data)| relocatable(data) && !held.contains(stable(recorded).as_str()));
    sooner_bytes((image, loaded), "what moves", (fresh.map(|&(_, data)| data), changed))?;
    for (recorded, data) in users {
        adopt(par, loaded, image, state, changed, &recorded, data, &shelf.copies)?;
    }
    Ok(())
}

/// Add the unchanged object the link records as `recorded` to `changed`,
/// to be laid out again whole, unless it is there. A shared library is
/// not laid out: it finds what it reads by name.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn adopt<'a>(
    par: &bald_par::Par,
    loaded: &Loaded<'_>,
    image: &Image<'_>,
    state: Option<&State>,
    changed: &mut Vec<Changed<'a>>,
    recorded: &str,
    data: &'a [u8],
    copies: &'a bald_elf_replace_object::Copies,
) -> Result<(), String> {
    let key = stable(recorded);
    // One a patch placed in part, or adds to now, is laid out whole too.
    let at = changed.iter().position(|c| c.key == key);
    if at.is_some_and(|at| changed[at].old.present.is_none()) {
        return Ok(());
    }
    if data.get(16..18) != Some(&bald_elf_types::ET_REL.to_le_bytes()) {
        return Ok(());
    }
    let whole = |object: &Object<'a>| match state.and_then(|s| from_state(s, &key)) {
        Some(old) if old.present.is_some() => bald_elf_replace_old::whole(par, old, image, loaded, &key),
        Some(old) => Ok(old),
        // As the full link placed it, section by section.
        None => {
            let placed = from_cache(par, loaded, image, state, recorded, Some(object), data)?;
            Ok(Old {
                was: placed.present,
                folded: placed.folded,
                shrunk: placed.shrunk,
                ..from_cache(par, loaded, image, state, recorded, None, data)?
            })
        }
    };
    if let Some(at) = at {
        let takes = std::mem::take(&mut changed[at].old.takes);
        changed[at].old = Old { takes, ..whole(&changed[at].object)? };
        return Ok(());
    }
    let object = Object::parse_in(par, data, copies)?;
    let old = whole(&object)?;
    let hash = bald_input_fingerprint::probe_hash(data);
    changed.push(Changed { key, hash, object, old });
    if changed.len() > MOST_OBJECTS {
        return Err(format!("an edit that lays more than {MOST_OBJECTS} objects out again needs a full link"));
    }
    Ok(())
}

/// Refuse what `what` reaches, `changed` and `more` bytes, past what a full link writes while a patch lays it out
/// (a Rust edit of wild reached 111 MB, patched in 311 ms after the scan against a 110 ms link).
pub fn sooner_bytes<'a>(
    (image, loaded): (&Image<'_>, &bald_input_cache_format::Loaded<'_>),
    what: &str,
    (more, changed): (impl Iterator<Item = &'a [u8]>, &'a [Changed<'_>]),
) -> Result<(), String> {
    let weigh = bald_elf_replace_budget::weigher(loaded, image.elf.data.len());
    let bytes = more.chain(changed.iter().map(|c| c.object.elf.data)).map(weigh).sum::<usize>();
    let rustc = bald_elf_replace_budget::rustc(loaded);
    if bytes as u64 > PRODUCTION.replace_sooner_bytes(image.elf.data.len() as u64, rustc) {
        return Err(format!("{what} reaches {} MiB of objects, which a full link places sooner", bytes >> 20));
    }
    Ok(())
}
