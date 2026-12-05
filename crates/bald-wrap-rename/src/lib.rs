use rustc_hash::FxHashMap;

/// Build the undefined-reference renames implied by --wrap. Both archive
/// extraction and final resolution must use this exact mapping.
pub fn build_wrap_rename<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    wrap: &[String],
) -> WrapRenames<'link> {
    build_wrap_rename_mode(storage, wrap, false)
}

pub fn build_wrap_rename_mode<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    wrap: &[String],
    lld: bool,
) -> WrapRenames<'link> {
    let mut rename = FxHashMap::default();
    for w in wrap {
        let orig: &'link [u8] = storage.retain(w.clone().into_bytes());
        let wrapped: &'link [u8] = storage.retain(format!("__wrap_{w}").into_bytes());
        let real: &'link [u8] = storage.retain(format!("__real_{w}").into_bytes());
        rename.insert(orig, wrapped);
        if lld {
            rename.insert(real, orig);
        } else {
            rename.entry(real).or_insert(orig);
        }
    }
    WrapRenames::new(rename)
}

/// Exact wrap mappings with a conservative name-length rejection filter.
pub struct WrapRenames<'link> {
    names: FxHashMap<&'link [u8], &'link [u8]>,
    lengths: u64,
    max_len: usize,
}

impl<'link> WrapRenames<'link> {
    pub fn new(names: FxHashMap<&'link [u8], &'link [u8]>) -> Self {
        let (lengths, max_len) = names
            .keys()
            .fold((0u64, 0usize), |(bits, max), name| (bits | (1 << (name.len() % 64)), max.max(name.len())));
        Self { names, lengths, max_len }
    }
    pub fn iter(&self) -> impl Iterator<Item = (&&'link [u8], &&'link [u8])> {
        self.names.iter()
    }

    #[inline]
    pub fn get(&self, name: &[u8]) -> Option<&&'link [u8]> {
        if name.len() > self.max_len || self.lengths & (1 << (name.len() % 64)) == 0 {
            return None;
        }
        self.lookup(name)
    }

    /// Out of line, so the length filter above inlines into hot name loops
    /// and the hash lookup does not.
    #[inline(never)]
    fn lookup(&self, name: &[u8]) -> Option<&&'link [u8]> {
        self.names.get(name)
    }

    pub fn remove(&mut self, name: &[u8]) {
        // Stale length bits only admit extra exact lookups.
        self.names.remove(name);
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}
