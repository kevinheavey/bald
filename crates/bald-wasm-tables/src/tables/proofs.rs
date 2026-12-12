#[kani::proof]
#[kani::unwind(5)]
fn implicit_slot_preserves_aliases() {
    let table = |minimum| super::TableType { minimum, maximum: None, wide: false, element: 0x70 };
    let mut definitions = std::vec::Vec::with_capacity(3);
    definitions.push(table(1));
    definitions.push(table(2));
    let legacy: bool = kani::any();
    let old: u32 = kani::any();
    kani::assume(old < 3);
    let mut refs = [0, old, old, 2];
    let inserted = if legacy {
        super::shift_definitions(1, refs.iter_mut());
        definitions.insert(0, table(0));
        1
    } else {
        definitions.push(table(0));
        3
    };
    assert_eq!(inserted, if legacy { 1 } else { 3 });
    assert_eq!(definitions[inserted as usize - 1].minimum, 0);
    assert_eq!(refs[0], 0);
    assert_eq!(refs[1], refs[2]);
    for i in 1..4 {
        let original = if i == 3 { 2 } else { old };
        if original == 0 {
            assert_eq!(refs[i], 0);
        } else {
            assert_eq!(definitions[refs[i] as usize - 1].minimum, u64::from(original));
        }
    }
    kani::cover!(legacy && old == 1, "aliases shifted after imports");
}

use super::{INDIRECT, Import, Ref, TableType, examples};
use crate::object::Symbol;
use anyhow::Result;

// These two objects have no code, relocations, data or other sections.
// Supply exactly the three input lists read by the layout algorithm.
pub(super) struct Object<'a> {
    tables: &'a [Import<'a>],
    symbols: &'a [Symbol<'a>],
    table_types: &'a [TableType],
}
include!("../keeps.rs");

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
pub(super) struct HashMap<K, V>([Option<V>; 6], std::marker::PhantomData<K>);
struct Entry<'a, V>(&'a mut Option<V>);
impl<K: Slot, V> HashMap<K, V> {
    fn new() -> Self {
        Self([const { None }; 6], std::marker::PhantomData)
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

// No object has a code section. The only pinning input is the
// symbol-less one. Keep the ABI name and flag checks but omit the
// unreachable instruction scanner (covered separately).
fn pins_indirect(o: &Object<'_>) -> Result<bool> {
    Ok(keeps_indirect(o) && !o.symbols.iter().any(|s| s.kind == 5))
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
macro_rules! vec {
    () => {
        Vec { rows: [const { None }; 3], used: 0 }
    };
}
include!("../layout.rs");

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

#[kani::proof]
#[kani::unwind(7)]
#[kani::stub(<[u8] as std::prelude::v1::PartialEq<[u8]>>::eq, same_bytes)]
#[kani::stub(std::fmt::format, diagnostic)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard)]
fn actual_layout_keeps_resolved_table_identities() {
    let (legacy, count) = check_resolved_refs::<false>();
    kani::cover!(legacy && count == 2, "legacy insertion shifts aliases");
    kani::cover!(!legacy && count == 1, "appended after one definition");
    kani::cover!(count == 0, "only the implicit table");
}

#[kani::proof]
#[kani::unwind(7)]
#[kani::stub(<[u8] as std::prelude::v1::PartialEq<[u8]>>::eq, same_bytes)]
#[kani::stub(std::fmt::format, diagnostic)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard)]
fn resolved_import_precedes_the_implicit_table() {
    let (legacy, count) = check_resolved_refs::<true>();
    kani::cover!(count == 2 && legacy, "import prevents insertion at zero");
    kani::cover!(count == 0 && !legacy, "import with no definitions");
}

fn check_resolved_refs<const IMPORTED: bool>() -> (bool, usize) {
    let legacy: bool = kani::any();
    let imported = IMPORTED;
    let count = kani::any_where(|n: &usize| *n <= 2);
    let mut symbols = examples::symbols();
    // The full reference stream includes non-table symbols. A fixed-size
    // stream lets the solver visit each symbol at a constant index.
    if count == 0 {
        symbols[3].kind = 0;
        symbols[4].kind = 0;
    }
    if count < 2 {
        symbols[5].kind = 0;
    }
    let imports = examples::imports();
    let types = [0, 1, 2, 3].map(examples::table);
    let n = usize::from(legacy);
    let objects = [
        Object { tables: &imports, symbols: &symbols, table_types: &types },
        Object { tables: &imports[..n], symbols: &[], table_types: &types[..n] },
    ];
    let refs = examples::references(imported, 2);
    let Ok(layout) = Tables::layout(&objects, refs, &[vec![], vec![]], None, Some((false, examples::table(0)))) else {
        panic!("valid layout rejected")
    };
    let pinned = legacy && !imported;
    let implicit = if pinned { 0 } else { count + usize::from(imported) };
    assert!(layout.indirect == Some(implicit as u32));
    assert!(layout.imports.len() == usize::from(imported));
    assert!(layout.definitions.len() == count + 1);
    let selected = kani::any_where(|i: &usize| *i < refs.len());
    let r = refs[selected];
    let present = match r.1 {
        0 | 1 => imported,
        2 => true,
        3 | 4 => count > 0,
        _ => count > 1,
    };
    assert!(layout.values.get(&r).is_some() == present);
    if present {
        let slot = *layout.values.get(&r).unwrap() as usize;
        let original = objects[r.0].symbols[r.1].index;
        let expected = match original {
            0 => implicit,
            1 => 0,
            n => n as usize - 2 + usize::from(imported || pinned),
        };
        assert!(slot == expected);
        let ty = if slot < layout.imports.len() {
            &layout.imports[slot].1
        } else {
            &layout.definitions[slot - layout.imports.len()]
        };
        assert!(ty.minimum == u64::from(original));
    }
    (legacy, count)
}
