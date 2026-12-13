use super::{PreparedOffsetMap, SectionId};

// Both maps cover every offset in this fixture. A lookup failure is
// still an error, but constructing a diagnostic is outside the claim.
type Result<T> = std::result::Result<T, &'static str>;
mod anyhow {
    macro_rules! diagnostic {
        ($($args:tt)*) => {{
            let _ = format_args!($($args)*);
            "invalid map"
        }};
    }
    pub(super) use diagnostic as anyhow;
}

// The caller supplies immutable section metadata. Each section uses
// a distinct radix identity and a different affine fragment mapping.
pub struct Job {
    section: Index,
}
#[derive(Clone, Copy)]
struct Index(usize);
impl Index {
    fn file(self) -> Self {
        self
    }
    fn index(self) -> usize {
        self.0
    }
    fn merge_map(self) -> Self {
        self
    }
}

struct Symbol {
    st_value: u64,
    section: u32,
}
pub struct ObjectFile<'a> {
    symbols: &'a [Symbol],
    first_global: usize,
    name: &'static str,
}
impl ObjectFile<'_> {
    fn sym_shndx(&self, i: usize) -> u32 {
        self.symbols[i].section
    }
}
struct FragMap<'a> {
    outsec: usize,
    slots: &'a [u32],
    calls: std::cell::Cell<usize>,
}
impl<'a> FragMap<'a> {
    fn prepare_offset_map(&self) -> PreparedOffsetMap<'a> {
        PreparedOffsetMap::wide(self.slots)
    }
    fn map_offset(&self, offset: u64) -> Result<u64> {
        self.calls.set(self.calls.get() + 1);
        Ok(offset + u64::from(self.slots[0]))
    }
    unsafe fn map_offset_prepared(&self, map: PreparedOffsetMap<'a>, offset: u64) -> Result<u64> {
        assert!(map.slots().as_ptr() == self.prepare_offset_map().slots().as_ptr());
        self.map_offset(offset)
    }
}
struct Out {
    addr: u64,
}
pub struct MergeLayout<'a, 'link> {
    resolution: Option<()>,
    merge: &'a [FragMap<'link>],
    outsecs: [Out; 2],
    placements: [[Index; 3]; 1],
}
fn global_section_value(_: &MergeLayout<'_, '_>, _: (), _: &Job, _: &ObjectFile<'_>, _: usize, _: i64) -> Result<u64> {
    panic!("all fixture symbols are local")
}
include!("cache.rs");

fn check<const PREPARED: bool>(first: usize, off: u8) {
    let job = Job { section: Index(0) };
    let symbols = [Symbol { st_value: 3, section: 1 }, Symbol { st_value: 7, section: 2 }];
    let obj = ObjectFile { symbols: &symbols, first_global: 2, name: "merge" };
    let maps = [
        FragMap { outsec: 1, slots: &[13], calls: std::cell::Cell::new(0) },
        FragMap { outsec: 0, slots: &[29], calls: std::cell::Cell::new(0) },
    ];
    let layout = MergeLayout {
        resolution: None,
        merge: &maps,
        outsecs: [Out { addr: 300 }, Out { addr: 100 }],
        placements: [[Index(0), Index(1), Index(0)]],
    };
    let mut slot = MergeSlot::<PREPARED>::empty();
    let mut state = slot.bind(&job, &obj, &layout);
    let lazy = LazyMerge::new(&job, &obj, &layout);
    assert!(lazy.cache.get().is_none());
    let x = u64::from(off);
    // Same key across sections, repeated hits, a colliding key, then a return.
    for (sym, offset, hit) in
        [(first, x, false), (first, x, true), (1 - first, x, false), (1 - first, x + 32, true), (first, x, false)]
    {
        assert!(state.cached_symbol(sym) == (PREPARED && hit));
        let before = maps[1 - sym].calls.get();
        let addend = offset as i64 - symbols[sym].st_value as i64;
        // SAFETY: both local symbols identify valid maps in this one context.
        let value = unsafe { state.resolve(sym, addend) }.unwrap();
        assert!(value == offset + if sym == 0 { 329 } else { 113 });
        // Only the second query has both the same section and the same
        // full key. A collision in the same slot is still a cache miss.
        let cached = PREPARED && hit && offset == x;
        assert!(maps[1 - sym].calls.get() == before + usize::from(!cached));
        if PREPARED {
            let cache = state.cache.prepared.installed_mut();
            assert!(cache.keys[offset as usize & 31] == offset + 1);
            let installed = cache.bucket;
            assert!(installed.slots().as_ptr() == maps[1 - sym].prepare_offset_map().slots().as_ptr());
        } else {
            // The immutable RISC-V callback uses the same ordinary map.
            // SAFETY: both symbols are local and the layout stays fixed.
            let via_callback = unsafe { lazy.resolve(sym, addend) }.unwrap();
            assert!(via_callback == value);
            assert!(maps[1 - sym].calls.get() == before + 2);
            let inner = lazy.cache.get().unwrap().try_borrow().unwrap();
            assert!(inner.last_shndx.is(SectionId::from_u32(symbols[sym].section)));
        }
    }
}
#[kani::proof]
#[kani::unwind(6)]
fn section_switch_replaces_the_prepared_cache() {
    let first = usize::from(kani::any::<bool>());
    let off = kani::any();
    check::<true>(first, off);
    check::<false>(first, off);
    kani::cover!(first == 0 && off == 0);
    kani::cover!(first == 1 && off == 31);
}
