// Run the driver's request selection and complete optional scan. Each input
// supplies one decoded symbol or archive index entry. Use exact byte sets
// instead of modeling the hash table, and leave /INCLUDEGLOB empty.
type Result<T> = std::result::Result<T, ()>;

mod bald_par {
    pub struct Par;
}

mod rustc_hash {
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
fn driver_roots_respect_definition_and_input_kind() {
    let (lld, archive): (bool, bool) = kani::any();
    let (name, requested, class, section): (u8, u8, u8, u8) = kani::any();
    kani::assume(name != 0 && requested != 0);
    let input = [u8::from(archive), name, class, section];
    let root = [requested];
    let roots =
        driver_optional_includes(&bald_par::Par, lld, &[], std::iter::once(root.as_slice()), &[], &[&input]).unwrap();
    let requested_here = name == requested;
    let expected = if archive { requested_here } else { !lld && requested_here && class == 2 && section != 0 };
    assert!(roots.len() == usize::from(expected));
    if expected {
        assert!(roots[0].as_slice() == [name]);
    }
    std::mem::forget(roots);
    kani::cover!(!archive && expected && section == 1, "GNU -u keeps a plain object definition");
    kani::cover!(!archive && lld && requested_here && class == 2 && section == 1, "LLD skips the same definition");
    kani::cover!(!archive && !lld && !requested_here && class == 2 && section == 1, "other external definition");
    kani::cover!(archive && expected && lld && requested_here, "LLD -u library request");
    kani::cover!(archive && expected && !lld, "GNU -u library request");
    kani::cover!(!archive && !lld && requested_here && class == 2 && section == 0, "undefined external");
    kani::cover!(!archive && !lld && requested_here && class == 3 && section == 1, "local definition");
}
