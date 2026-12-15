//! LLD's archive member selection from one map of archive definitions.
//!
//! The ordinary engine builds an archive name table, resolves every lazy
//! member's rows against it and drains or plans extraction from those
//! rows. Here, the archive members' definitions go into one map in a single
//! parallel pass over their summaries, and selection is a relaxation over
//! references read only in members that load.
//!
//! The model is the order-free planner's (`bald-resolve-extract-unordered`):
//! lld takes up a reference made at time `at` (an input position) once it
//! has read the name's first provider, at `max(provider, at)`, and loads the
//! provider then unless the name is defined by that point. A member's time
//! is that of its earliest such reference. An object's definition at
//! position `i` defines the name from `i` on; a shared library's does the
//! same for references with default visibility. Where this cannot prove it
//! matches lld (two definers of one name loading at the same time), or the
//! link uses anything else (scripts, LTO, --wrap, versioned archive names,
//! shared-library references, COMMON upgrades, hidden references to names a
//! shared library defines), it returns `None` and the
//! engine decides as before.

use bald_input_materialize::PreParsed;
use bald_input_types::{GsymMeta, LazyKind, LazyRows, ObjectFile};
use bald_par::{Mutex, Once, Par};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, Roots, Selection};
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};

/// Name-map shards, by the name's route hash.
const BUCKETS: usize = 64;
/// Inputs per summary-reading task.
const GROUP: usize = 64;
/// Members parsed in turn by one task.
const PARSE_RUN: usize = 4;

/// A group's definitions, (confirm, length, input) by bucket: each bucket's
/// offset into one array.
type GroupDefinitions = (Vec<u32>, Vec<(u64, u32, u32)>);

/// Start fetching a member's ELF header, section-name header and first
/// section headers: its parse reads them first.
fn prefetch_headers(view: ExtractionView<'_, '_>) {
    let ExtractionView::Summary { data, .. } = view else { return };
    let Some(header) = data.get(..64) else { return };
    let shoff = u64::from_le_bytes(header[0x28..0x30].try_into().unwrap_or_default()) as usize;
    let shstrndx = u16::from_le_bytes([header[0x3e], header[0x3f]]) as usize;
    for at in [shoff, shoff + 64, shoff.saturating_add(shstrndx * 64)] {
        if let Some(byte) = data.get(at) {
            bald_parallel_write::prefetch_read(byte);
        }
    }
}
const NONE: u32 = u32::MAX;

/// One archive-defined name.
struct Entry {
    confirm: u64,
    len: u32,
    /// The first member defining it, by input position: lld's provider.
    first: u32,
    /// The earliest object (regular) and shared-library definitions.
    object: AtomicU32,
    shared: AtomicU32,
    /// Whether an object refers to it with hidden or protected visibility.
    local_ref: AtomicBool,
    /// Index of its definers in the bucket's list when several members
    /// define it, else `NONE`.
    definers: u32,
    /// Its bucket, to find those definers from the entry alone.
    bucket: u8,
}

include!("names.rs");

/// A member's strong reference, resolved once: its entry's address with
/// the reference's locality in the low bit (entries are 8-byte aligned).
#[derive(Clone, Copy)]
struct Ref(usize);

impl Ref {
    fn new(entry: &Entry, local: bool) -> Self {
        Self(std::ptr::from_ref(entry) as usize | usize::from(local))
    }

    /// The name and locality, from `map`, which holds the entry.
    #[inline]
    fn get(self, map: &Map) -> (Name<'_>, bool) {
        // SAFETY: built by `new` from an entry `map` holds, which lives as
        // long as `map`; the low bit is the flag, not part of the address.
        let entry = unsafe { &*((self.0 & !1) as *const Entry) };
        (map.name(entry), self.0 & 1 != 0)
    }
}

include!("unmet.rs");

/// Whether this link's extraction is one the map decides.
fn eligible<'link, T: ExtractionInput<'link>>(par: &Par, files: &[T], roots: &Roots<'_>) -> bool {
    if !roots.ld_lld
        || roots.expressions.is_some_and(|plan| {
            !(plan.reads.is_empty()
                && plan.externs.is_empty()
                && plan.openings.is_empty()
                && plan.provides.is_empty()
                && plan.late_names.is_empty())
        })
        || !roots.definitions.is_empty()
        || !roots.wrap.is_empty()
        || roots.lto.count != 0
        || roots.lto.ir.is_some()
        || !roots.lto.libcalls.is_empty()
        // An archive's definition never upgrades a COMMON (lld's default).
        || !roots.keep_commons
        || roots.record_load_order
        || !roots.excluded_libraries.is_empty()
        || bald_env::ordered_drain()
        || bald_env::no_onepass()
    {
        return false;
    }
    par.iter(files).all(|file| {
        // lld ignores groups.
        if file.is_plugin_input() {
            return false;
        }
        match file.extraction_view() {
            ExtractionView::Object(object) => object.e_machine != bald_elf_types::EM_SPARCV9,
            // Its references are checked against the map below.
            ExtractionView::Dso(_) => true,
            ExtractionView::Summary { syms, meta, lazy, .. } => {
                lazy && syms.len() == meta.len()
                    && meta.first().is_none_or(|row| {
                        row.flags
                            & (GsymMeta::MEMBER_NAMES_HOLD_AT
                                | GsymMeta::PLUGIN_IR_SOURCE
                                | GsymMeta::NATIVE_PLUGIN_SUMMARY)
                            == 0
                    })
            }
        }
    })
}

/// With `BALD_INTERNAL_VERIFY_ONEPASS=1`, the live inputs of the last
/// selection, left for the engine to make instead.
static PLANNED: Mutex<Option<Vec<bool>>> = Mutex::new(None);

/// Compare the engine's selection with the last verified one-pass selection,
/// if any. Panics on a difference.
pub fn check_plan(live: &[bool]) {
    let Some(planned) = PLANNED.with(Option::take) else {
        return;
    };
    assert!(planned == live, "one-pass extraction selected other members than the engine");
    eprintln!("bald: verified one-pass extraction: {} inputs live", live.iter().filter(|&&live| live).count());
}

/// The parse pipeline a selection feeds: member slots and the per-object hook.
type Parse<'p, 'link> =
    (Option<&'p PreParsed<'link>>, Option<&'p (dyn Fn(&bald_par::Par, usize, &'link ObjectFile<'link>) + Sync)>);

/// A member's strong references, resolved to names once.
type MemberRefs = Once<Box<[Ref]>>;

/// The members lld loads, or None where the engine must decide (`simple`:
/// the caller asks for nothing the engine alone records).
pub fn select<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    parse: Parse<'_, 'link>,
    simple: bool,
) -> Option<Selection> {
    // Links without archive members are the engine's at no cost.
    let lazy = |file: &T| matches!(file.extraction_view(), ExtractionView::Summary { lazy: true, .. });
    if !simple || !files.iter().any(lazy) {
        return None;
    }
    let selection = (if eligible(par, files, roots) { decide(par, storage, files, roots, parse) } else { None })?;
    if bald_env::verify_onepass() {
        PLANNED.with(|planned| *planned = Some(selection.live));
        return None;
    }
    Some(selection)
}

include!("decide.rs");

// Reuse the decision and name-map sources with sequential workers and
// bounded in-memory summaries. No alternate selection algorithm.
#[cfg(kani)]
mod proofs {
    include!("../tests/kani/fixture.rs");
    // The two unique lazy definitions occupy a single bucket. Check
    // every requested list length before substituting stack storage.
    macro_rules! vec {
        (0u64; 1 << 10) => {
            [0u64; 1024]
        };
        ($x:expr; $n:expr) => {{
            assert!($n == 2);
            [$x; 2]
        }};
        ($x:expr) => {
            [$x].into_iter().collect()
        };
    }
    include!("names.rs");
    include!("unmet.rs");
    include!("../tests/kani/selection.rs");
    // Only for the input-side proof, check the exact handoff in place
    // of running the planner. The final proof includes plan.rs directly.
    macro_rules! include {
        ("plan.rs") => {
            core::include!("../tests/kani/handoff.rs")
        };
    }
    core::include!("decide.rs");
}

/// A default-version definition in an object (`foo@@V`, as `.symver` leaves
/// it) also defines plain `foo`, as in lld: it keeps an archive's `foo` from
/// loading.
#[cold]
fn define_default_versions(
    map: &Map,
    keys: &bald_input_name::NameHashKeys,
    object: &ObjectFile<'_>,
    index: usize,
) {
    for symbol in &object.symbols[object.first_global.min(object.symbols.len())..] {
        if symbol.is_undef() || symbol.is_common() {
            continue;
        }
        let name = object.sym_name(symbol);
        let Some(at) = name.windows(2).position(|pair| pair == b"@@") else { continue };
        let plain = &name[..at];
        let hash = bald_input_name::name_bytes_hash(plain);
        if let Some(found) = map.find(hash, bald_input_name::name_confirm(keys, plain), plain.len()) {
            found.entry.object.fetch_min(index as u32, Relaxed);
        }
    }
}
