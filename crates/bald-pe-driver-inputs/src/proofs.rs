// Run the driver's request selection and complete optional scan. Each input
// supplies one decoded symbol or archive index entry. Model library names
// with an exact byte set and leave /INCLUDEGLOB empty.
type Result<T> = ::std::result::Result<T, ()>;

mod bald_par {
    pub struct Par;
}

// One input supplies at most one match. Keep the exact name and index,
// and check that the production scan never needs a second key.
mod std {
    pub mod collections {
        pub mod hash_map {
            use super::super::super::rustc_hash::FxHashMap;

            pub enum Entry<'a> {
                Occupied(&'a FxHashMap<Vec<u8>, usize>),
                Vacant(&'a mut FxHashMap<Vec<u8>, usize>),
            }
        }
    }
}

mod rustc_hash {
    use super::std::collections::hash_map::Entry;

    #[derive(Default)]
    pub struct FxHashMap<K, V>(Option<K>, Option<V>);

    impl FxHashMap<Vec<u8>, usize> {
        pub fn entry(&mut self, name: Vec<u8>) -> Entry<'_> {
            if let Some(first) = &self.0 {
                assert!(*first == name);
                return Entry::Occupied(self);
            }
            self.0 = Some(name);
            Entry::Vacant(self)
        }

        pub fn get(&self) -> &usize {
            self.1.as_ref().unwrap()
        }

        pub fn insert(&mut self, index: usize) {
            assert!(self.1.replace(index).is_none());
        }
    }

    #[derive(Default)]
    pub struct FxHashSet(Option<u8>);
    impl FxHashSet {
        pub fn insert(&mut self, name: Vec<u8>) -> bool {
            if self.contains(&name) {
                return false;
            }
            assert!(self.0.is_none());
            self.0 = Some(name[0]);
            true
        }

        pub fn contains(&self, name: &[u8]) -> bool {
            assert!(name.len() == 1);
            self.0 == Some(name[0])
        }
    }
}

mod bald_symbol_pattern {
    pub struct Pattern;

    impl Pattern {
        pub fn parse(_: &str) -> Self {
            unreachable!("no globs")
        }

        pub fn matches(&self, _: &[u8]) -> bool {
            unreachable!("no patterns")
        }
    }
}

mod coff_archive {
    pub fn is_archive(data: &[u8]) -> bool {
        data[0] == 1
    }

    pub struct Archive<'a> {
        pub index: [(&'a [u8], u64); 1],
    }

    impl<'a> Archive<'a> {
        pub fn parse(_: &super::bald_par::Par, data: &'a [u8]) -> super::Result<Self> {
            Ok(Self { index: [(&data[1..2], 0)] })
        }
    }
}

mod bald_coff {
    use bald_coff_types::Symbol;

    pub fn is_coff(data: &[u8]) -> bool {
        data[0] == 0
    }

    pub struct CoffObject<'a> {
        name: &'a [u8],
        pub symbols: [Symbol; 1],
    }

    impl<'a> CoffObject<'a> {
        pub fn parse(_: &str, data: &'a [u8]) -> super::Result<Self> {
            let sym =
                Symbol { storage_class: data[2], section_number: i32::from(data[3] as i8), ..Symbol::placeholder() };
            Ok(Self { name: &data[1..2], symbols: [sym] })
        }

        pub fn symbol_name(&self, _: &Symbol) -> &[u8] {
            self.name
        }
    }
}

include!("optional.rs");

#[kani::proof]
#[kani::unwind(3)]
fn names_only_wrapper_keeps_the_object_name() {
    let roots: &[&[u8]] = &[b"x"];
    let object = [0, b'x', 2, 1];
    let names = optional_includes(&bald_par::Par, (roots, roots), &[], &[&object]).unwrap();
    assert!(names.len() == 1 && names[0].as_slice() == b"x");
}

#[kani::proof]
#[kani::unwind(3)]
fn driver_roots_respect_definition_and_input_kind() {
    let (lld, archive): (bool, bool) = kani::any();
    let (name, requested, class, section): (u8, u8, u8, u8) = kani::any();
    kani::assume(name != 0 && requested != 0);
    let input = [u8::from(archive), name, class, section];
    let root = [requested];
    // An optional library request may precede -u. GNU must skip that
    // prefix for ordinary objects, while both requests reach archives.
    let extra: bool = kani::any();
    kani::assume(!extra || requested != b'x');
    let prefix = [String::from("x")];
    // Keep the collected vector length concrete on each branch.
    let includes = |options: &[String]| {
        driver_optional_includes(&bald_par::Par, lld, options, ::std::iter::once(root.as_slice()), &[], &[&input])
            .unwrap()
    };
    let roots = if extra { includes(&prefix) } else { includes(&[]) };
    let requested_here = name == requested;
    let optional = extra && name == b'x';
    let expected =
        if archive { requested_here || optional } else { !lld && requested_here && class == 2 && section != 0 };
    assert!(roots.len() == usize::from(expected));
    if expected {
        assert!(roots[0].0.as_slice() == [name]);
        assert!(roots[0].1 == !archive);
    }
    ::std::mem::forget(roots);
    kani::cover!(!archive && expected && section == 1, "GNU -u keeps a plain object definition");
    kani::cover!(!archive && lld && requested_here && class == 2 && section == 1, "LLD skips the same definition");
    kani::cover!(!archive && !lld && !requested_here && class == 2 && section == 1, "other external definition");
    kani::cover!(archive && expected && lld && requested_here, "LLD -u library request");
    kani::cover!(archive && requested_here && !lld, "GNU -u library request");
    kani::cover!(!archive && !lld && optional && class == 2 && section == 1, "optional prefix skips a GNU object");
    kani::cover!(archive && optional && lld, "optional prefix reaches the library");
    kani::cover!(!archive && !lld && requested_here && class == 2 && section == 0, "undefined external");
    kani::cover!(!archive && !lld && requested_here && class == 3 && section == 1, "local definition");
}
