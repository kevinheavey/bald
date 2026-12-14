/// Disjoint public edits for aliases outside the auto-import ledger.
#[derive(Default)]
pub struct AliasEdits {
    added: Vec<Vec<u8>>,
    retired: rustc_hash::FxHashSet<u128>,
}

impl AliasEdits {
    pub fn apply(self, retired: &mut rustc_hash::FxHashSet<u128>) -> Vec<Vec<u8>> {
        retired.extend(self.retired);
        self.added
    }
}

/// An /alternatename fallback can exist before its first caller. Only
/// retire a public if this patch owns all its previous object references.
pub fn alias_edits(state: &State, objects: &[(usize, CoffObject<'_>)]) -> AliasEdits {
    let Some(roots) = state.roots.as_ref().filter(|r| r.has_aliases()) else { return AliasEdits::default() };
    let mut aliases = rustc_hash::FxHashSet::default();
    let mut previous = rustc_hash::FxHashSet::default();
    // The auto-import ledger already publishes these names, including
    // their transitions between an IAT slot and a real provider.
    let pseudo = state.pseudo.as_deref().and_then(bald_pe_incr_pseudo_state::View::parse);
    for key in roots.alias_keys() {
        if pseudo.is_some_and(|view| view.aliases().get(key).is_some()) {
            continue;
        }
        aliases.insert(key);
        if let Some(users) = bald_pe_incr_live_users::users(state, key)
            && !users.objects.is_empty()
            && users.objects.iter().all(|owner| state.in_patch.contains(&(*owner as usize)))
        {
            previous.insert(key);
        }
    }
    if aliases.is_empty() {
        return AliasEdits::default();
    }
    let mut added = Vec::new();
    for (_, object) in objects {
        for symbol in &object.symbols {
            if symbol.section_number == 0 && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL {
                let name = object.symbol_name(symbol);
                let key = name_key(name);
                if aliases.remove(&key) {
                    previous.remove(&key);
                    added.push(name.to_vec());
                }
            }
        }
    }
    AliasEdits { added, retired: previous }
}

#[inline(always)]
fn alias_publics<'a>(
    state: &State,
    numbers: &[u16],
    names: &'a [Vec<u8>],
) -> Result<Vec<(bald_pdb_model::PublicSymbol<'a>, u128)>, String> {
    // A weak or /alternatename public inherits its terminal definition's
    // COFF type. The address alone cannot distinguish co-located symbols.
    let mut aliases = Vec::new();
    if let Some(roots) = &state.roots {
        for name in names {
            let key = name_key(name);
            let Some(Resolved::Defined { rva, out }) = state.resolve_key(key) else { continue };
            let Some(&section) = numbers.get(out as usize).filter(|&&n| n != 0) else { continue };
            let target = roots.for_key(key).find_map(|root| {
                let bald_pe_incr_roots::Action::Alias(target) = root.action else { return None };
                Some(target)
            });
            let offset = (rva - state.outputs[out as usize].rva) as u32;
            let public = bald_pdb_model::PublicSymbol { name, section, offset, function: false };
            aliases.push((public, target.ok_or("missing PDB alias provider")?));
        }
    }
    Ok(aliases)
}
