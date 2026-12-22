//! Archive insertion names borrow their input for the whole link. The
//! catalog belongs to the input context, so it cannot outlive those bytes.

use crate::insertion::gnu;
use bald_par::{Mutex, Par, RaceOnce};
use std::collections::HashMap;
use std::sync::Arc;

/// Keep the parser's vector and share it across readers without copying any names.
pub type Names<'link> = Arc<Vec<&'link [u8]>>;

enum Entry<'link> {
    Gnu { body: &'link [u8], wide: bool, names: RaceOnce<Option<Names<'link>>> },
    Bsd(Names<'link>),
}

/// A link's archive indexes. In particular a deferred index may not
/// reference a temporary buffer.
///
/// ```compile_fail,E0597
/// use bald_input_archive_index::catalog::Catalog;
/// let archives = Catalog::default();
/// {
///     let bytes = [0u8; 4];
///     archives.note_gnu("lib.a", &bytes, false);
/// }
/// drop(archives);
/// ```
#[derive(Default)]
pub struct Catalog<'link> {
    entries: Mutex<HashMap<String, Arc<Entry<'link>>>>,
}

fn nonempty(mut names: Vec<&[u8]>) -> Names<'_> {
    names.retain(|name| !name.is_empty());
    Arc::new(names)
}

impl<'link> Catalog<'link> {
    /// Defer reading a GNU armap until a link needs observable insertion order.
    pub fn note_gnu(&self, path: &str, body: &'link [u8], wide: bool) {
        let entry = Arc::new(Entry::Gnu { body, wide, names: RaceOnce::new() });
        self.entries.with(|map| map.insert(path.to_owned(), entry));
    }

    pub fn note_bsd(&self, path: &str, names: Vec<&'link [u8]>) {
        let entry = Arc::new(Entry::Bsd(nonempty(names)));
        self.entries.with(|map| map.insert(path.to_owned(), entry));
    }

    pub fn get(&self, par: &Par, path: &str) -> Option<Names<'link>> {
        // A GNU reader runs Rayon tasks. Release the map lock before it
        // starts and allow concurrent first readers to finish independently.
        let entry = self.entries.with(|map| map.get(path).cloned())?;
        match &*entry {
            Entry::Gnu { body, wide, names } => {
                names.get_or_init(par, |par| gnu(par, body, *wide).map(|(names, _)| nonempty(names))).clone()
            }
            Entry::Bsd(names) => Some(names.clone()),
        }
    }
}
