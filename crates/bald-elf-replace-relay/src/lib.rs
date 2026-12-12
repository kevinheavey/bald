//! Unchanged objects an edit leaves code of unused, laid out again whole.
//! A patch leaves such code where it is, but a full link drops it with the
//! unwind records and the relocated words the loader reads: laid out again
//! with its names unused, an object keeps only what is still used, and the
//! patch rewrites its old records with its old ranges.
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_state::State;
use bald_input_cache_format::Loaded;

/// The objects laid out again so far, those a plan found to lay out next,
/// and the names that went with them.
#[derive(Default)]
pub struct Relaid {
    keys: Vec<String>,
    pending: Vec<String>,
    /// Whether names went unused since the last round.
    fresh: bool,
    /// Names no object keeps any more, which hold no address.
    pub unused: Vec<Vec<u8>>,
}

impl Relaid {
    /// Note objects, by the keys the cache records them under, to lay out
    /// again, and the names that go with what they no longer keep.
    pub fn note(&mut self, (recorded, names): (Vec<String>, Vec<Vec<u8>>)) {
        self.pending.extend(recorded);
        for name in names {
            if !self.unused.contains(&name) {
                self.unused.push(name);
                self.fresh = true;
            }
        }
    }

    /// Whether the next round has objects to lay out again, or names that hold no address any more.
    pub fn pending(&self) -> bool {
        self.fresh || !self.pending.is_empty()
    }

    /// Add the objects noted to `changed`, to be laid out whole. Fails for
    /// one laid out again already: that kept what it was to drop.
    pub fn adopt<'a, 'link: 'a>(
        &mut self,
        (loaded, image, state): (&Loaded<'_>, &Image<'_>, Option<&State>),
        changed: &mut Vec<Changed<'a>>,
        shelf: &'a Shelf<'_, '_, 'link>,
    ) -> Result<(), String> {
        self.fresh = false;
        for key in std::mem::take(&mut self.pending) {
            if self.keys.contains(&key) {
                return Err(format!("{key}, laid out again, still keeps what a full link drops"));
            }
            let data =
                bald_elf_replace_drops::object(shelf, &key).ok_or("an object an edit leaves unused is unreadable")?;
            bald_par::temp_root(|par| {
                bald_elf_replace_moves::adopt(par, loaded, image, state, changed, &key, data, &shelf.copies)
            })?;
            self.keys.push(key);
        }
        Ok(())
    }
}
