impl Changes<'_> {
    pub fn accept(self) -> Result<(), &'static str> {
        self.owner.pending.set(self.deltas).map_err(|_| "GNU hidden-call changes already accepted")
    }
}
impl Session {
    pub fn proof(&self) -> &Proof {
        &self.proof
    }
    pub fn finish(self) -> Option<Update> {
        Some(Update(self.proof, self.pending.into_inner()?))
    }
}
impl Update {
    pub fn commit(mut self) -> Proof {
        self.0.apply(&self.1);
        self.0
    }
}
impl Proof {
    fn apply(&mut self, changes: &Deltas) {
        for &(index, count) in changes.existing.iter() {
            self.groups[index].1 = count;
        }
        for &(id, count, source) in changes.fresh.iter() {
            let at = self.aliases.partition_point(|&(key, _)| key < source);
            self.aliases.insert(at, (source, id));
            self.groups.push((id, count, false));
        }
    }
}
