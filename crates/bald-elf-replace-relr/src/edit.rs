use super::{Area, Rela, Route, Table, Tags, Writes, retained, route};

// A plan owns the two streams, so finishing consumes every routed
// record exactly once. Addends use the existing write queue as scratch.
struct EditPlan {
    places: Vec<u64>,
    other: Vec<Rela>,
    tags: Tags,
}

impl EditPlan {
    #[inline]
    fn push(&mut self, route: Route<'_>, writes: &mut Writes) {
        match route {
            Route::Packed { at, record } => {
                writes.put(at, record.addend.to_le_bytes().to_vec());
                self.places.push(record.offset);
            }
            Route::Unpacked(record) => self.other.push(*record),
        }
    }

    #[inline]
    fn finish(mut self, area: Area) -> Result<Ready, String> {
        // The encoder absorbs repeats between retained and new sites.
        let words = bald_elf_relr::encode(&mut self.places, bald_elf_relr::WordSize::Eight);
        let mut bytes = Vec::with_capacity(words.len() * 8);
        for word in words {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        let area = area.with_used(bytes.len() as u64).ok_or("the packed relocations' room is full")?;
        Ok(Ready { area, bytes, plan: self })
    }
}

// Only the capacity-checked encoding can publish tags and return an
// updated extent. There are no fallible lookups after this transition.
struct Ready {
    area: Area,
    bytes: Vec<u8>,
    // Keep the site buffer alive through the tag writes. Releasing it
    // earlier can make the allocator repeatedly shrink and grow the heap.
    plan: EditPlan,
}

impl Ready {
    #[inline]
    fn publish(self, writes: &mut Writes) -> (Vec<Rela>, Area) {
        writes.put(self.plan.tags.address + 8, self.area.vaddr().to_le_bytes().to_vec());
        writes.put(self.plan.tags.size + 8, self.area.used().to_le_bytes().to_vec());
        writes.put(self.area.offset(), self.bytes);
        (self.plan.other, self.area)
    }
}

impl Table {
    pub(super) fn rewrite(
        self,
        area: Area,
        file_offset: impl Fn(u64) -> Option<u64>,
        gone: impl Fn(u64) -> bool,
        new: &[Rela],
        relative: u32,
        writes: &mut Writes,
    ) -> Result<(Vec<Rela>, Area), String> {
        let places = self.places.into_iter().filter_map(|place| retained(place, &gone)).collect();
        let mut plan = EditPlan { places, other: Vec::new(), tags: self.tags };
        let checkpoint = writes.bytes.len();
        for record in new {
            let Some(route) = route(record, relative, &file_offset) else {
                writes.bytes.truncate(checkpoint);
                return Err("a packed relocation is outside the file".into());
            };
            plan.push(route, writes);
        }
        match plan.finish(area) {
            Ok(ready) => Ok(ready.publish(writes)),
            Err(error) => {
                writes.bytes.truncate(checkpoint);
                Err(error)
            }
        }
    }
}

/// Observe the appended suffix of each queue for one record. No earlier
/// element is inspected by push. The caller checks the file offset too.
#[cfg(kani)]
pub(super) fn appended(route: Route<'_>, record: &Rela, offset: u64) -> Option<(u64, [u8; 8])> {
    let mut plan =
        EditPlan { places: Vec::with_capacity(1), other: Vec::with_capacity(1), tags: Tags { address: 0, size: 0 } };
    let mut writes = Writes::default();
    writes.bytes = Vec::with_capacity(1);
    plan.push(route, &mut writes);
    let result = if let Some(site) = plan.places.pop() {
        let (at, bytes) = writes.bytes.pop().unwrap();
        assert!(at == offset && site == record.offset && bytes.len() == 8);
        Some((site, bytes.as_slice().try_into().unwrap()))
    } else {
        assert!(plan.other.pop() == Some(*record));
        None
    };
    assert!(plan.places.is_empty() && plan.other.is_empty() && writes.bytes.is_empty());
    result
}
