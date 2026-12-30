//! Tables with references to records, which a cell keeps.
use std::collections::HashMap;
use std::sync::OnceLock;
#[derive(Clone, Copy, Debug, PartialEq)]
struct Symbol<'a> {
    value: u64,
    version: Option<&'a str>,
    file: &'a str,
}
struct Library<'a> {
    table: &'a [Symbol<'a>],
    by_name: OnceLock<HashMap<&'a [u8], &'a Symbol<'a>>>,
    listed: OnceLock<Vec<&'a Symbol<'a>>>,
}
impl<'a> Library<'a> {
    fn new(table: &'a [Symbol<'a>]) -> Self {
        Library { table, by_name: OnceLock::new(), listed: OnceLock::new() }
    }
    fn map(&self) -> &HashMap<&'a [u8], &'a Symbol<'a>> {
        self.by_name.get_or_init(|| {
            let mut map: HashMap<&'a [u8], &'a Symbol<'a>> = HashMap::new();
            for symbol in self.table {
                map.insert(symbol.file.as_bytes(), symbol);
            }
            map
        })
    }
    fn find(&self, name: &str) -> Option<u64> {
        self.map().get(name.as_bytes()).map(|s| s.value)
    }
    fn version(&self, name: &str) -> Option<&'a str> {
        let found: &'a Symbol<'a> = self.map().get(name.as_bytes())?;
        found.version
    }
    fn large(&self) -> &[&'a Symbol<'a>] {
        self.listed.get_or_init(|| self.table.iter().filter(|s| s.value > 1).collect())
    }
}
#[test]
fn records_by_reference_in_a_cell() {
    let table = [
        Symbol { value: 1, version: None, file: "a" },
        Symbol { value: 2, version: Some("v2"), file: "b" },
        Symbol { value: 3, version: Some("v3"), file: "a" },
    ];
    let library = Library::new(&table);
    assert_eq!((library.find("a"), library.find("b"), library.find("c")), (Some(3), Some(2), None));
    assert_eq!(library.version("a"), Some("v3"));
    assert_eq!(library.version("b"), Some("v2"));
    assert_eq!(library.version("c"), None);
    assert_eq!(library.map().len(), 2);
    let large: Vec<_> = library.large().iter().map(|s| (s.value, s.version.map_or(0, str::len))).collect();
    assert_eq!(large, [(2, 2), (3, 2)]);
    assert_eq!(library.large()[1], &table[2]);
    assert!(Library::new(&[]).map().is_empty() && Library::new(&table[..1]).large().is_empty());
}
struct Erased<'a> {
    map: OnceLock<HashMap<&'static [u8], &'static Symbol<'static>>>,
    names: std::marker::PhantomData<&'a [u8]>,
}
type Map<'a> = HashMap<&'a [u8], &'a Symbol<'a>>;
impl<'a> Erased<'a> {
    fn new() -> Self {
        Erased { map: OnceLock::new(), names: std::marker::PhantomData }
    }
    fn full(map: Map<'a>) -> Self {
        let map = unsafe { std::mem::transmute::<Map<'a>, Map<'static>>(map) };
        Erased { map: OnceLock::from(map), names: std::marker::PhantomData }
    }
    fn cell(&self) -> &OnceLock<Map<'a>> {
        unsafe { &*std::ptr::from_ref(&self.map).cast::<OnceLock<Map<'a>>>() }
    }
    fn get(&self) -> Option<&Map<'a>> {
        self.cell().get()
    }
    fn get_or_init(&self, init: impl FnOnce() -> Map<'a>) -> &Map<'a> {
        self.cell().get_or_init(init)
    }
}
#[test]
fn a_cell_of_another_lifetime() {
    let name = b"name".to_vec();
    let symbol = Symbol { value: 7, version: None, file: "f" };
    let cell = Erased::new();
    assert!(cell.get().is_none());
    assert_eq!(cell.get_or_init(HashMap::default).len(), 0);
    let map: Map<'_> = [(&name[..], &symbol)].into_iter().collect();
    let full = Erased::full(map);
    assert_eq!(full.get().unwrap().len(), 1);
    assert_eq!(full.get_or_init(HashMap::default)[name.as_slice()].value, 7);
}
