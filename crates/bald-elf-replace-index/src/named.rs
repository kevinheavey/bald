impl Lookup {
    /// Globals named by `hash`, in table and symbol order.
    pub fn named<'s>(&'s self, par: &bald_par::Par, hash: u64) -> impl Iterator<Item = (usize, Global)> + use<'s> {
        // rayon-in-once: a std::cell::OnceCell, which no other thread can reach.
        let index = self.index.get_or_init(|| {
            // Each table's entries written to their place on every core: gathered on one
            // thread, the millions of a Rust link's archive members took 20 ms.
            let total = self.globals.iter().map(Vec::len).sum();
            let mut index = std::vec::Vec::<(u64, u32, u32)>::with_capacity(total);
            let mut rest = &mut index.spare_capacity_mut()[..total];
            let mut places = Vec::with_capacity(self.globals.len());
            for found in &self.globals {
                let (place, after) = rest.split_at_mut(found.len());
                places.push(place);
                rest = after;
            }
            par.into_iter(places).zip(par.iter(&self.globals)).enumerate().for_each(|(k, (place, found))| {
                for (at, (slot, g)) in place.iter_mut().zip(found).enumerate() {
                    slot.write((g.hash, k as u32, at as u32));
                }
            });
            // SAFETY: the tables' places cover the first `total` slots, each written once.
            unsafe { index.set_len(total) };
            par.sort_unstable(&mut index);
            SortedIndex(index)
        });
        matching(index, hash).map(|(k, at)| (k, self.globals[k][at]))
    }
}
