//! Selector metadata occupies otherwise unused synthetic-import record fields.
use bald_failure::Failure;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ObjcSlot {
    pub stub: u64,
    pub selref: u64,
    pub string: u64,
    pub span: u64,
    pub users: Users,
}
/// Counts stay independent until the import row is serialized.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Users {
    pub live: u32,
    pub strong: u32,
}
impl Users {
    pub fn packed(self) -> u64 {
        u64::from(self.live) | (u64::from(self.strong) << 32)
    }
    pub fn unpack(word: u64) -> Self {
        Self { live: word as u32, strong: (word >> 32) as u32 }
    }
    pub fn selectors(count: u32) -> Self {
        Self { live: count, strong: count }
    }
}

/// No geometry exists for the empty table. A populated table is built in
/// address order and each slot must have the expected address.
#[derive(Default)]
pub struct Slots(Option<Table>);
struct Table {
    slots: Vec<ObjcSlot>,
    base: u64,
    stride: std::num::NonZeroU64,
}
impl Table {
    fn index(&self, stub: u64) -> Option<usize> {
        let i = usize::try_from(stub.checked_sub(self.base)? / self.stride).ok()?;
        (self.slots.get(i)?.stub == stub).then_some(i)
    }
}
impl Slots {
    pub fn ordered(stride: std::num::NonZeroU64, slots: impl ExactSizeIterator<Item = ObjcSlot>) -> Self {
        Self::table(stride, slots.collect())
    }
    fn table(stride: std::num::NonZeroU64, slots: Vec<ObjcSlot>) -> Self {
        let Some(first) = slots.first() else {
            return Self(None);
        };
        let base = first.stub;
        let mut index = 0;
        while index < slots.len() {
            assert!(slots[index].stub == base + index as u64 * stride.get());
            index += 1;
        }
        Self(Some(Table { slots, base, stride }))
    }
    pub fn get(&self, stub: u64) -> Option<ObjcSlot> {
        let table = self.0.as_ref()?;
        Some(table.slots[table.index(stub)?])
    }
    pub fn count(&mut self, refs: impl Iterator<Item = u64>) -> Result<(), Failure> {
        for stub in refs {
            let t = self.0.as_mut().ok_or(Failure::Malformed)?;
            let i = t.index(stub).ok_or(Failure::Malformed)?;
            let users = &mut t.slots[i].users;
            *users = Users {
                live: users.live.checked_add(1).ok_or(Failure::DoesNotFit)?,
                strong: users.strong.checked_add(1).ok_or(Failure::DoesNotFit)?,
            };
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{ObjcSlot, Slots, Users};
    #[test]
    fn lookup_requires_a_real_stub() {
        assert!(Slots::default().get(8).is_none());
        assert!(Slots::default().count([8].into_iter()).is_err());
        assert_eq!(Slots::default().count(std::iter::empty()), Ok(()));
        let mut table = Slots::ordered(
            13.try_into().unwrap(),
            [32, 45].into_iter().map(|stub| ObjcSlot { stub, selref: 8, string: 16, span: 8, users: Users::default() }),
        );
        for addr in [0, 31, 33, 44, 46, 58] {
            assert!(table.get(addr).is_none());
            assert!(table.count([addr].into_iter()).is_err());
        }
        table.count([45, 45].into_iter()).unwrap();
        assert_eq!(table.get(45).unwrap().users, Users::selectors(2));
        assert_eq!(Users::unpack(u64::from(u32::MAX)).strong, 0);
    }
}
