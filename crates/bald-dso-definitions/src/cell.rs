//! The cell of the eager map. `Once` is invariant and a `SharedObject` must
//! stay covariant in 'link, so the cell erases the map's lifetime.
use crate::Map;
use bald_par::Once;

#[derive(Clone)]
pub(crate) struct MapCell<'link> {
    map: Once<Map<'static>>,
    names: std::marker::PhantomData<&'link [u8]>,
}

impl<'link> MapCell<'link> {
    pub fn new() -> Self {
        MapCell { map: Once::new(), names: std::marker::PhantomData }
    }

    pub fn full(map: Map<'link>) -> Self {
        // SAFETY: only the lifetime changes; see `cell`.
        let map = unsafe { std::mem::transmute::<Map<'link>, Map<'static>>(map) };
        MapCell { map: Once::from(map), names: std::marker::PhantomData }
    }

    /// The cell at this value's lifetime. Sound because 'link can only
    /// shrink through a shared reference or by moving the value: what a
    /// shorter-lived view reads, it reads at its own lifetime, and only an
    /// owned or `&mut` value (whose 'link cannot shrink) inserts.
    #[inline]
    fn cell(&self) -> &Once<Map<'link>> {
        // SAFETY: identical layout; lifetimes are erased at run time.
        unsafe { &*std::ptr::from_ref(&self.map).cast::<Once<Map<'link>>>() }
    }

    #[inline]
    pub fn get(&self) -> Option<&Map<'link>> {
        self.cell().get()
    }

    #[inline]
    pub fn get_or_init(&self, init: impl FnOnce() -> Map<'link> + Send) -> &Map<'link> {
        self.cell().get_or_init(init)
    }

    pub fn get_mut(&mut self) -> Option<&mut Map<'link>> {
        // SAFETY: as for `cell`; `&mut self` pins 'link.
        unsafe { &mut *std::ptr::from_mut(&mut self.map).cast::<Once<Map<'link>>>() }.get_mut()
    }
}

#[test]
fn a_cell_keeps_its_first_map_until_an_edit() {
    let name = b"name".to_vec();
    let mut cell = MapCell::new();
    assert!(cell.get().is_none() && cell.get_mut().is_none());
    let filled = |cell: &MapCell<'_>| cell.get_or_init(Map::default).len();
    let sizes = std::thread::scope(|scope| {
        [scope.spawn(|| filled(&cell)), scope.spawn(|| filled(&cell))].map(|t| t.join().unwrap())
    });
    assert_eq!(sizes, [0, 0]);
    let symbol = bald_elf_abi::Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 1, st_value: 7, st_size: 0 };
    let record = crate::DsoSym::new(&symbol, 0, false, None);
    cell.get_mut().unwrap().insert(&name, &record);
    let copy = cell.clone();
    assert_eq!(copy.get_or_init(Map::default)[name.as_slice()].value, 7);
    assert_eq!(MapCell::full(cell.get().unwrap().clone()).get().unwrap().len(), 1);
}
