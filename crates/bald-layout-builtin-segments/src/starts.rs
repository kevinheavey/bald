/// The addresses of `--section-start`, by name. A build can place each of
/// thousands of sections, so a pass over the sections looks them up here.
pub struct Starts<'a>(rustc_hash::FxHashMap<&'a [u8], u64>);

impl<'a> Starts<'a> {
    pub fn new(starts: &'a [(String, u64)]) -> Self {
        // The first of a name counts.
        Self(starts.iter().rev().map(|(name, address)| (name.as_bytes(), *address)).collect())
    }

    pub fn address(&self, name: &[u8]) -> Option<u64> {
        self.0.get(name).copied()
    }

    /// Whether `name` was placed and GNU ld's default script does not list it.
    pub fn orphan(&self, name: &[u8]) -> bool {
        self.address(name).is_some() && !bald_script_decls::default_script_section(name)
    }
}

#[test]
fn the_first_start_of_a_name_counts() {
    let starts = [("a".into(), 1), (".text".into(), 2), ("a".into(), 3)];
    let starts = Starts::new(&starts);
    assert_eq!([b"a".as_slice(), b".text", b"b"].map(|name| starts.address(name)), [Some(1), Some(2), None]);
    assert_eq!([b"a".as_slice(), b".text", b"b"].map(|name| starts.orphan(name)), [true, false, false]);
}
