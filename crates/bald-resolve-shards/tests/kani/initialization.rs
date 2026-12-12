use super::{KEYED, Occ};
use bald_parallel_write::SharedMut;
use bald_resolve_shard_state::ShardGlobalId;
const NSHARDS: usize = 3;

// Keep just the unique name tag and a marker for prior resolution state.
// The actual policy and Global layout are exercised in sparse_exclusions.
struct Global {
    tag: u8,
    visited: bool,
}
impl Global {
    fn undefined(tag: u8) -> Self {
        Self { tag, visited: false }
    }
}

// Skip the allocator's growth path. Every pushed entry must fit in
// the reserved storage, independently of which inputs survive.
#[allow(dead_code, reason = "called through kani::stub")]
fn reserved_push<T, A: ::std::alloc::Allocator>(rows: &mut Vec<T, A>, value: T) {
    assert!(rows.push_within_capacity(value).is_ok());
}

// The numbering pass supplies a keyed prefix followed by ordinary locals.
// Walk both in either order and revisit the first. Stop each occurrence at
// the exact point the exclusion and resolution policy receives the global.
#[kani::proof]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(5)]
fn separated_shards_initialize_before_exclusions() {
    let wide: [bool; 2] = kani::any();
    let keyed: [bool; 2] = kani::any();
    let reverse: [bool; 2] = kani::any();
    let sizes = [1 + u32::from(wide[0]), 1 + u32::from(wide[1])];
    let counts = |n: usize| (u32::from(keyed[n]), sizes[n] - u32::from(keyed[n]), ());
    let numbered = [counts(0), (0, 0, ()), counts(1)];
    let mut bases = [0u32; NSHARDS];
    let mut total = 0usize;
    include!("../../src/bases.rs");
    let mut globals: Vec<Global> = Vec::with_capacity(total);
    let mut regions = Vec::with_capacity(NSHARDS);
    include!("../../src/regions.rs");
    assert!(regions.len() == 3 && bases[0] == 0 && bases[1] == sizes[0] && bases[2] == sizes[0]);
    assert!(total == (sizes[0] + sizes[1]) as usize);
    let word_bases = [0, sizes[0]];
    let word_bits = [u64::from(keyed[0]) << 7, u64::from(keyed[1]) << 7];
    let mut file_globals = [u32::MAX; 6];
    let mut expected = [u32::MAX; 6];
    let slots = SharedMut::new(&mut file_globals);
    for (s, region) in regions.into_iter().enumerate() {
        let region_len = region.len();
        if s == 1 {
            assert!(region_len == 0);
            continue;
        }
        let part = s / 2;
        assert!(region_len == sizes[part] as usize);
        let base = bases[s];
        let region_ptr = region.as_mut_ptr().cast::<Global>();
        let mut ready = [0u64];
        let mut initialized = 0usize;
        for visit in 0..3 {
            let idx = 3 * part + visit;
            let local = u32::from(wide[part] && ((visit == 1) != reverse[part]));
            let serial = if part == 0 { local } else { sizes[0] + local };
            expected[idx] = serial;
            let from_key = local == 0 && keyed[part];
            let occ = Occ::original(idx as u32, 1, 0, from_key);
            if from_key {
                // SAFETY: the fixture initializes this distinct symbol's key before its visit.
                unsafe { slots.write(idx, KEYED | (64 * part + 8) as u32) };
            } else {
                occ.set_local(local);
            }
            let file_idx = 0;
            let obj = ();
            let name_of = |_: usize, _: (), _: Occ| (serial as u8 + 1, ());
            let (id, g) = include!("../../src/initialize.rs");
            assert!(id.get() == local && g.tag == serial as u8 + 1);
            // A later occurrence must see prior resolution state, even
            // when the first one was excluded from binding.
            let seen = visit == 2 || (visit == 1 && !wide[part]);
            assert!(g.visited == seen);
            g.visited = true;
        }
        assert!(initialized == region_len);
    }
    // Check the mapping word by word instead of relying on bytewise memcmp.
    for i in 0..3 {
        assert!(file_globals[i] == expected[i]);
        assert!(file_globals[i + 3] == expected[i + 3]);
    }
    // SAFETY: the entire prefix has just been checked, before any policy
    // handling that may ignore an occurrence.
    unsafe { globals.set_len(total) };
    for (i, g) in globals.iter().enumerate() {
        assert!(g.visited && g.tag == i as u8 + 1);
    }
    kani::cover!(wide[0] && wide[1] && !keyed[0] && keyed[1] && reverse[1]);
    kani::cover!(!wide[0] && !wide[1] && keyed[0] && !keyed[1]);
}
