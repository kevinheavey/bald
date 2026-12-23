//! Take out an import that nothing uses any more, as a full link leaves it out.
//!
//! Its GOT entry stops being a pointer, its undefined symbol goes, and its
//! chained-fixup record becomes another import's, so dyld does not look it
//! up. The room of its entry and stub stays unused until a full link.
use bald_macho_incr_image::{image::OutputImage, overlay::Overlay};
use bald_macho_incr_state::{ImportKind, IncrState, StateView};
use rustc_hash::{FxHashMap, FxHashSet};

/// The imports a patch takes out, by index in the state.
#[derive(Default)]
pub struct Released {
    imports: FxHashSet<usize>,
    /// The libraries something still uses strongly, once one is asked for.
    libraries: Option<FxHashSet<i64>>,
    /// Whether a changed object names a personality routine.
    personality: Option<bool>,
}

fn unreached(name: &str) -> String {
    format!("{name} is no longer reached, and a full link strips it with -dead_strip")
}

impl Released {
    /// Take out import `index`, whose last use went, or say why only a full
    /// link can. `uses` are the changes in live and strong references, and
    /// `held` tells that dead code this patch keeps names the import.
    pub fn add(
        &mut self,
        state: &StateView<'_>,
        uses: &FxHashMap<usize, (i64, i64)>,
        index: usize,
        held: bool,
    ) -> Result<(), String> {
        let import = state.import_at(index);
        let refuse = |why: &str| Err(format!("nothing uses {} any more, {why}", import.name));
        let ImportKind::Ordinary { ordinal: 1.., weak: false, weak_definition: false, .. } = import.kind else {
            return refuse("which the image imports weakly or by a flat lookup");
        };
        // Dead code the image keeps would bind the name again.
        if held || import.held() {
            return Err(unreached(import.name));
        }
        if import.tlv.is_some() {
            return refuse("which the image imports as a thread-local variable");
        }
        // An edit that drops the last `catch` of a C++ program drops
        // `__Unwind_Resume` and the personality routine. Only the unwind
        // table uses that routine, and the counts do not tell of it.
        let personality = *self.personality.get_or_insert_with(|| {
            uses.keys().map(|&used| state.import_at(used)).any(|used| used.name.contains("personality"))
        });
        if personality {
            return refuse("and the edited code names a personality routine, whose uses are not counted");
        }
        if state.global_index_bytes(import.name.as_bytes()).is_some() {
            return refuse("which the image also defines");
        }
        // Without another strong use, the full link might leave out its
        // library, or load it weakly.
        let libraries = self.libraries.get_or_insert_with(|| {
            (state.imports().enumerate())
                .filter(|(other, candidate)| {
                    let (live, strong) = uses.get(other).copied().unwrap_or_default();
                    !candidate.weak()
                        && i64::from(state.import_users(*other)) + live > 0
                        && i64::from(state.strong_import_users(*other)) + strong > 0
                })
                .map(|(_, candidate)| candidate.ordinal())
                .collect()
        });
        if !libraries.contains(&import.ordinal()) {
            return refuse("the last import from its library");
        }
        self.imports.insert(index);
        Ok(())
    }

    /// Every import of `lost`, which a full link would not bind, must go.
    pub fn check(&self, state: &StateView<'_>, lost: &[usize]) -> Result<(), String> {
        match lost.iter().find(|index| !self.imports.contains(index)) {
            Some(&index) => Err(unreached(state.import_at(index).name)),
            None => Ok(()),
        }
    }

    pub fn names(&self, state: &StateView<'_>) -> FxHashSet<String> {
        self.imports.iter().map(|&index| state.import_at(index).name.to_owned()).collect()
    }

    /// The GOT entries that hold no pointer now.
    pub fn cells(&self, state: &StateView<'_>) -> Vec<u64> {
        self.imports.iter().filter_map(|&index| state.import_at(index).got).collect()
    }
}

/// The unwind table reaches a personality routine through its GOT entry,
/// which the counts of uses may leave out.
pub fn check_unwind(image: &OutputImage, overlay: &mut Overlay<'_, '_>, cells: &[u64]) -> Result<(), String> {
    if cells.is_empty() {
        return Ok(());
    }
    let Some(table) = image.sections.iter().find(|section| section.sectname == "__unwind_info" && section.size != 0)
    else {
        return Ok(());
    };
    let unreadable = "the unwind table cannot be read";
    let at = image.file_offset(table.addr).ok_or(unreadable)?;
    let mut words = |at: u64, count: usize| -> Option<Vec<u32>> {
        let bytes = overlay.read(at, count.checked_mul(4)?)?;
        Some(bytes.as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect())
    };
    let header = words(at + 12, 2).ok_or(unreadable)?;
    // The array's encoding has room for three.
    let count = (header[1] <= 3).then_some(header[1] as usize).ok_or(unreadable)?;
    let personalities = words(at + u64::from(header[0]), count).ok_or(unreadable)?;
    if personalities.iter().any(|&offset| cells.contains(&(image.base() + u64::from(offset)))) {
        return Err("the unwind table names an import that nothing else uses any more".into());
    }
    Ok(())
}

/// What the GOT entries `cells` hold without their pointers, by file offset.
pub fn cleared(image: &OutputImage, cells: &[u64]) -> Result<Vec<(u64, Vec<u8>)>, String> {
    let empty = |&cell| Ok((image.file_offset(cell).ok_or("a GOT entry lies outside the file")?, vec![0; 8]));
    cells.iter().map(empty).collect()
}

/// Drop the symbols of the imports `released`. Returns where each old one
/// is now, or nothing if none goes.
pub fn keep<'a, S>(
    undefined: &mut Vec<S>,
    released: &FxHashSet<String>,
    name: impl Fn(&S) -> Option<&'a [u8]>,
) -> Result<Vec<Option<u32>>, String> {
    let mut places = Vec::new();
    if released.is_empty() {
        return Ok(places);
    }
    let mut kept = 0;
    for symbol in undefined.iter() {
        let name = name(symbol).ok_or("an import's name cannot be read")?;
        let stays = !std::str::from_utf8(name).is_ok_and(|name| released.contains(name));
        places.push(stays.then_some(kept));
        kept += u32::from(stays);
    }
    let mut stays = places.iter();
    undefined.retain(|_| stays.next().is_some_and(Option::is_some));
    Ok(places)
}

/// The indirect symbol table's entry for the old import `at`, whose kept
/// ones [`keep`] placed and now start at `first`.
pub fn moved(kept: &[Option<u32>], at: u32, first: u32) -> Option<u32> {
    match kept.get(at as usize) {
        // Nothing uses the entry of an import taken out.
        Some(None) => Some(bald_macho_types::INDIRECT_SYMBOL_LOCAL),
        Some(&Some(at)) => at.checked_add(first),
        None => at.checked_add(first),
    }
}

/// Record that the imports `released` have no entries. Dead code may still
/// name one, so it stays known.
pub fn forget_entries(next: &mut IncrState, released: &FxHashSet<String>) {
    for import in next.imports.iter_mut().filter(|import| released.contains(&import.name)) {
        import.got = None;
        if let ImportKind::Ordinary { stub, .. } = &mut import.kind {
            *stub = None;
        }
    }
}
