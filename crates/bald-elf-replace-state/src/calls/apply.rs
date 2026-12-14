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
    fn apply(&mut self, changes: &[(u32, i32, Option<Identity>)]) {
        for &(id, delta, fresh) in changes {
            if let Some(source) = fresh {
                let count = u32::try_from(delta).expect("proved first call");
                let at = self.aliases.partition_point(|&(key, _)| key < source);
                self.aliases.insert(at, (source, id));
                let at = self.groups.partition_point(|&(group, _, _)| group < id);
                self.groups.insert(at, (id, count, false));
                continue;
            }
            let index = self.groups.binary_search_by_key(&id, |&(id, _, _)| id).expect("proved group");
            self.groups[index].1 =
                u32::try_from(i64::from(self.groups[index].1) + i64::from(delta)).expect("proved count");
        }
    }
}
