// Every reference is well formed. A diagnostic in this fixture is a failure.
macro_rules! ensure {
    ($valid:expr, $($message:tt)*) => {
        assert!($valid)
    };
}

// Give each possible key a distinct array index instead of hashing it.
// Check the input domain on each access, including the type of the one
// import shared by two symbols. Cache hits and shifts remain in layout.rs.
pub(super) trait Slot {
    fn slot(&self) -> usize;
}
impl Slot for Ref {
    fn slot(&self) -> usize {
        assert!(self.0 == 0);
        self.1
    }
}
impl Slot for (usize, u32) {
    fn slot(&self) -> usize {
        assert!(self.0 == 0);
        self.1 as usize
    }
}
impl Slot for str {
    fn slot(&self) -> usize {
        assert!(self.len() == 1);
        usize::from(self.as_bytes()[0] - b'a')
    }
}
impl Slot for &str {
    fn slot(&self) -> usize {
        (*self).slot()
    }
}
impl Slot for (&str, &str, TableType) {
    fn slot(&self) -> usize {
        assert!(self.0 == "env" && self.1 == "t" && self.2 == examples::table(1));
        0
    }
}
pub(super) struct HashMap<K, V>([Option<V>; MAP_SLOTS], std::marker::PhantomData<K>);
struct Entry<'a, V>(&'a mut Option<V>);
impl<K: Slot, V> HashMap<K, V> {
    fn new() -> Self {
        Self([const { None }; MAP_SLOTS], std::marker::PhantomData)
    }
    fn get<Q: ?Sized + Slot>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        self.0[key.slot()].as_ref()
    }
    fn entry(&mut self, key: K) -> Entry<'_, V> {
        Entry(&mut self.0[key.slot()])
    }
    fn insert(&mut self, key: K, value: V) {
        self.0[key.slot()] = Some(value);
    }
    fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.0.iter_mut().filter_map(Option::as_mut)
    }
}
impl<'a, V> Entry<'a, V> {
    fn or_insert_with(self, make: impl FnOnce() -> V) -> &'a mut V {
        self.0.get_or_insert_with(make)
    }
}

// Only the implicit table and two explicit definitions can be present.
// Check every access and move the existing suffix on insertion. The
// native fixture exercises Vec and hashbrown with the same table types.
pub(super) struct Vec<T> {
    rows: [Option<T>; 3],
    used: usize,
}
impl<T> Vec<T> {
    fn len(&self) -> usize {
        self.used
    }
    fn is_empty(&self) -> bool {
        self.used == 0
    }
    fn push(&mut self, row: T) {
        self.rows[self.used] = Some(row);
        self.used += 1;
    }
    fn insert(&mut self, i: usize, row: T) {
        assert!(i <= self.used && self.used < 3);
        for j in (i..self.used).rev() {
            self.rows[j + 1] = self.rows[j].take();
        }
        self.rows[i] = Some(row);
        self.used += 1;
    }
}
impl<T> std::ops::Index<usize> for Vec<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        self.rows[i].as_ref().unwrap()
    }
}
// The input element type is funcref, so no type IDs need remapping.
impl std::ops::Deref for Vec<u32> {
    type Target = [u32];
    fn deref(&self) -> &[u32] {
        assert!(self.is_empty());
        &[]
    }
}
// The ABI name has 25 bytes. Compare all of them in five groups to
// avoid raising the unwind bound for every layout loop just for memcmp.
#[allow(dead_code, reason = "referenced by kani::stub")]
fn same_bytes<T: PartialEq<U>, U>(a: &[T], b: &[U]) -> bool {
    assert!(a.len() <= 25 && b.len() <= 25);
    if a.len() != b.len() {
        return false;
    }
    for start in [0, 5, 10, 15, 20] {
        for i in start..start + 5 {
            if i == a.len() {
                return true;
            }
            if a[i] != b[i] {
                return false;
            }
        }
    }
    true
}

#[allow(dead_code, reason = "referenced by kani::stub")]
fn diagnostic(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}
#[allow(dead_code, reason = "referenced by kani::stub")]
fn discard(_: &mut anyhow::Error) {}
