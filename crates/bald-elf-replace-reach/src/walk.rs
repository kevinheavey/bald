impl Reach {
    /// The owner of the object that has section `at`, and its index in it.
    fn place(&self, at: FlatSection) -> Option<(CacheOwner, SectionInFile)> {
        let file = self.file_of(at)?;
        Some((self.owner(file)?, SectionInFile(at.0.checked_sub(self.base(file)?.0)? as usize)))
    }

    fn walk(
        &self,
        owner: CacheOwner,
        section: SectionInFile,
        (changed, rescued): (Changed<'_>, Option<Rescued<'_>>),
        mut noted: Option<&mut Vec<u8>>,
    ) -> bool {
        let file = self.by_owner.get(&owner).copied();
        let start = file.and_then(|file| {
            let (first, next) = (self.base(file)?, self.base(FileSlot(file.0 + 1))?);
            first.0.checked_add(u32::try_from(section.0).ok()?).map(FlatSection).filter(|&at| at < next)
        });
        // A section the record does not have, as one kept for a reason not
        // on record.
        let Some(mut at) = start else {
            return rescued.is_some_and(|rescued| rescued(owner.0, section.0));
        };
        let unchanged = |file: FileSlot| self.owner(file).is_some_and(|owner| !changed(owner.0));
        let mut chain = Vec::new();
        let mut held = false;
        // Each step is to a section marked earlier: a chain ends.
        for _ in 0..=self.map.len() / 4 {
            if let Some(&known) = noted.as_ref().and_then(|noted| noted.get(at.0 as usize)).filter(|&&known| known != 0)
            {
                held = known == HELD;
                break;
            }
            chain.push(at);
            match self.parent(at) {
                Some(Parent::Root) => held = true,
                Some(Parent::File(file)) => held = unchanged(FileSlot(file)),
                Some(Parent::Section(parent)) if self.file_of(FlatSection(parent)).is_some_and(unchanged) => {
                    at = FlatSection(parent);
                    continue;
                }
                // Kept for a reason not on record, or through an object that
                // changes: what the changed objects refer to now may hold it.
                Some(Parent::Unknown | Parent::Section(_)) | None => {}
            }
            break;
        }
        // A new root may enter anywhere along the old chain. Propagate
        // it towards the user only, never back into the lost ancestors.
        for at in chain.into_iter().rev() {
            if !held
                && let Some(rescue) = rescued
                && let Some((owner, section)) = self.place(at)
            {
                held = rescue(owner.0, section.0);
            }
            if let Some(known) = noted.as_mut().and_then(|noted| noted.get_mut(at.0 as usize)) {
                *known = if held { HELD } else { HELD + 1 };
            }
        }
        held
    }
}
