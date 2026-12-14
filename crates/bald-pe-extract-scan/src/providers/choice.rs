impl Providers {
    pub fn reference_at(&self, id: usize, event: u64) {
        let mut references = self.references.borrow_mut();
        if references.len() <= id {
            references.resize(id + 1, u64::MAX);
        }
        references[id] = references[id].min(event);
    }
    pub fn event(&self, slot: usize) -> u64 {
        ((self.ranks[slot] as u64) << 32) | (slot - self.ranks[slot]) as u64
    }
    pub fn arrival(&self, id: usize, slot: usize) -> u64 {
        let reference = self.references.borrow().get(id).copied().unwrap_or(u64::MAX);
        let natural = self.event(slot);
        if reference == u64::MAX || reference <= natural {
            return natural;
        }
        let start = self.ranks[slot];
        let end = self.group_ends.as_ref().map_or(slot, |ends| ends[start]);
        if start == end {
            return u64::MAX;
        }
        let width = (end - start + 1) as u64;
        if reference >> 32 != start as u64 {
            return u64::MAX;
        }
        let pass = (reference as u32 as u64) / width;
        let candidate = ((start as u64) << 32) | (pass * width + (slot - start) as u64);
        if candidate < reference { candidate + width } else { candidate }
    }
    pub fn resolve(&self, id: usize, fallback: &[Option<Member>]) -> Option<Member> {
        let direct = self.resolve_provider(id, id, fallback);
        if self.auto_imports.is_empty() {
            return direct;
        }
        let Some(&indirect) = self.auto_imports.get(&id) else {
            return direct;
        };
        let imported = self.resolve_provider(id, indirect, fallback);
        match (direct, imported) {
            (Some(direct), Some(imported)) => {
                Some(if self.arrival(id, imported.0) < self.arrival(id, direct.0) { imported } else { direct })
            }
            (direct, imported) => direct.or(imported),
        }
    }

    /// An earlier IAT provider can be pulled without defining the bare
    /// symbol. Continue at the ordinary provider still ahead in the scan.
    pub fn direct_after_import(&self, id: usize, loaded: Member, fallback: &[Option<Member>]) -> Option<Member> {
        if self.auto_imports.is_empty() || !self.auto_imports.contains_key(&id) {
            return None;
        }
        let direct = self.resolve_provider(id, id, fallback)?;
        (self.arrival(id, loaded.0) < self.arrival(id, direct.0)).then_some(direct)
    }

    /// Whether `loc` was found for the bare `id` only as its auto-import's
    /// `__imp_` provider, and that slot is defined already. GNU ld then
    /// imports through the slot it has: loading `loc` would define the slot
    /// again (another import library's, or a `--whole-archive` member's).
    pub fn import_satisfied(
        &self,
        id: usize,
        loc: Member,
        fallback: &[Option<Member>],
        defined: impl Fn(usize) -> bool,
    ) -> bool {
        if self.auto_imports.is_empty() {
            return false;
        }
        let Some(&indirect) = self.auto_imports.get(&id) else {
            return false;
        };
        defined(indirect)
            && self.resolve_provider(id, id, fallback) != Some(loc)
            && self.resolve_provider(id, indirect, fallback) == Some(loc)
    }

    fn resolve_provider(&self, reference: usize, provider: usize, fallback: &[Option<Member>]) -> Option<Member> {
        let first = fallback.get(provider).copied().flatten();
        if first.is_some_and(|member| self.arrival(reference, member.0) == self.event(member.0)) {
            return first;
        }
        first
            .into_iter()
            .chain(self.candidates.providers(provider, first))
            .filter_map(|member| {
                let event = self.arrival(reference, member.0);
                (event != u64::MAX).then_some((event, member))
            })
            .min_by_key(|&(event, member)| (event, member))
            .map(|(_, member)| member)
    }
}
