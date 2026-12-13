// A single ordinary member, one non-executable ET_EXEC field and no
// landing pads. Provide bounded inputs in place of the on-disk indexes.
// The loop over pending routes, scalar decision, write transfer, accounting
// and removal of obligations all come from the production transition.
use super::{FieldWrite, Member, PatchMode, Record, Target, hidden_call_changed, landing_bytes, pie_image, stale};
use ::bald_elf_image_headers::Header;
use ::bald_elf_incr_endbr_scalar as scalar;
use bald_elf_incr_endbr_codec::{Binding, Reference};
use bald_input_cache_patch::{FieldTarget, PatchSec};
use std::ops::Range;

include!("../../src/transitions/prepare.rs");

// The second placement also feeds bald-output-patch/tests/fields.rs. Its
// 202-byte ELF64 image puts an eight-byte field between two neighbours.
const FIELD: usize = 193;
const LEN: usize = 202;

pub(super) struct Context<'a, 'b> {
    cache: CacheRead<'a>,
    session: &'b Session,
    image: &'b [u8],
    pad: [u8; 4],
    nop: [u8; 4],
    threading: bool,
    scalar_graph_fixed: bool,
}
pub(super) struct Changes {
    old: BTreeMap<u64, Target>,
    members: BTreeMap<usize, [Member; 1]>,
}

#[derive(Clone, Copy)]
struct CacheRead<'a>(&'a [u8]);
struct Loaded<'a> {
    notes: &'a [u8],
    notes_off: usize,
    generation: u64,
    index: Index<'a>,
    base: usize,
}
struct Index<'a>(&'a [u8]);
struct RecordView<'a> {
    patch: &'a [u8],
}
impl<'a> CacheRead<'a> {
    fn loaded(self) -> Option<Loaded<'a>> {
        Some(Loaded {
            notes: &NOTES,
            notes_off: 64,
            generation: 0,
            index: Index(self.0),
            base: self.0.as_ptr() as usize,
        })
    }
}
impl<'a> Index<'a> {
    fn get(&self, path: &[u8]) -> Option<RecordView<'a>> {
        path.is_empty().then_some(RecordView { patch: self.0 })
    }
}

struct Session([u64; 2]);
const NOTES: [u8; 32] = {
    let mut notes = [0; 32];
    notes[24] = 7;
    notes
};
fn key(_: u64, _: u64, hash: u64) {
    assert_eq!(hash, 7);
}
impl Session {
    fn retained(&self, _: ()) -> Option<[u64; 2]> {
        Some(self.0)
    }
}
fn decode(values: &[u64; 2]) -> Option<[Member; 1]> {
    let binding = |index, address| Binding { index, address, gnu_hidden: false };
    Some([Member {
        bindings: vec![binding(1, values[0]), binding(2, values[1])],
        name: String::new(),
        heads: vec![],
        references: vec![],
        owner: None,
    }])
}

pub(super) struct FastPatchPlan {
    cache: Cache,
    output: Output,
}
struct Cache {
    rename: Option<Rename>,
}
struct Rename {
    renamed: Vec<(String, String)>,
}
struct Output {
    files: [File; 1],
    repairs: Vec<FieldWrite>,
    lld: bool,
}
// At most one pending edit and one published section. These slots
// keep the production clear and push operations observable and reject
// any attempt to overwrite a live section.
struct Slot<T>(Option<T>);
impl<T> Slot<T> {
    fn clear(&mut self) {
        self.0 = None;
    }
    fn push(&mut self, item: T) {
        assert!(self.0.replace(item).is_none());
    }
}
impl<T> std::ops::Deref for Slot<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.0.as_slice()
    }
}
impl<'a, T> IntoIterator for &'a Slot<T> {
    type Item = &'a T;
    type IntoIter = std::option::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}
type MatchedRoutes<T> = Slot<T>;
impl<T> FromIterator<T> for Slot<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut slot = Self(None);
        for item in items {
            slot.push(item);
        }
        slot
    }
}
impl<T> IntoIterator for Slot<T> {
    type Item = T;
    type IntoIter = std::option::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}
struct File {
    path: String,
    note: bald_input_cache_patch::NoteFields,
    data: [u8; 24],
    member_drifts: Option<Vec<Drift>>,
    route_changes: Slot<Change>,
    secs: Slot<PatchSec>,
}
struct Drift {
    path: String,
    data: Range<usize>,
}
struct Change {
    blob_offset: usize,
    section: u32,
    ordinal: u32,
}
pub(super) struct Tree<'a>(&'a [u64]);
impl Tree<'_> {
    fn get(&self, _: u128) -> Option<Option<Vec<u8>>> {
        panic!("no landing pad")
    }
}
pub(super) struct Overrides<'a>(&'a ());
impl Overrides<'_> {
    fn set(&mut self, _: &mut Tree<'_>, _: u64, _: Target) -> Option<()> {
        let _ = self.0;
        panic!("no landing pad")
    }
}

mod bald_elf_incr_geometry {
    pub(super) struct Placement {
        pub(super) key: u64,
    }
    pub(super) fn current(_: super::CacheRead<'_>, _: &str, _: &super::File) -> Option<Placement> {
        Some(Placement { key: 0 })
    }
}
mod bald_elf_image_headers {
    pub(super) fn section_table(_: &[u8]) -> Result<super::scalar::proofs::Headers, ()> {
        Ok((super::Header { file_type: bald_elf_types::ET_EXEC, ident: [0; 16], machine: 62, names_index: 0 }, vec![]))
    }
}
mod bald_elf_incr_loader {
    pub(super) type View<'a> = ::bald_elf_incr_loader::View<'a>;
    pub(super) fn load(_: &super::Session, _: u64, _: &str, _: &str) -> Option<Vec<u8>> {
        panic!("ET_EXEC has no loader record")
    }
}
mod bald_input_cache_fingerprint {
    pub(super) struct Blob<'a> {
        pub(super) out_symtab_off: u64,
        pub(super) bytes: &'a [u8],
    }
    pub(super) fn decode_patch_blob(raw: &[u8]) -> Option<Blob<'_>> {
        Some(Blob { out_symtab_off: 0, bytes: raw })
    }
    impl Blob<'_> {
        pub(super) fn relocation_snapshot(&self, section: bald_input_types::SectionId) -> Option<&Self> {
            (section.index() == 7).then_some(self)
        }
    }
}
mod bald_elf64_view {
    pub(super) struct Elf64View;
    pub(super) struct Section;
    impl Elf64View {
        pub(super) fn parse(data: &[u8]) -> Result<Self, ()> {
            (data.len() == 24).then_some(Self).ok_or(())
        }
        pub(super) fn machine(&self) -> u16 {
            bald_elf_types::EM_X86_64
        }
        pub(super) fn sections(&self) -> [Section; 1] {
            [Section]
        }
        pub(super) fn section(&self, i: usize) -> Option<Section> {
            (i == 7).then_some(Section)
        }
    }
    impl Section {
        pub(super) fn section_type(&self) -> u32 {
            bald_elf_types::SHT_RELA
        }
        pub(super) fn file_range(&self, len: usize) -> Option<super::Range<usize>> {
            Some(0..len)
        }
        pub(super) fn info(&self) -> u32 {
            7
        }
        pub(super) fn flags(&self) -> u64 {
            bald_elf_types::SHF_ALLOC
        }
    }
}

mod bald_elf_incr_endbr_scalar {
    use super::{File, Member, Reference, Tree, scalar};
    pub(super) struct Context<'a> {
        pub(super) file: &'a File,
        pub(super) tree: &'a Tree<'a>,
        pub(super) allocated: bool,
        pub(super) image: &'a [u8],
        pub(super) surviving: u8,
        pub(super) headers: &'a scalar::proofs::Headers,
        pub(super) loader: Option<super::bald_elf_incr_loader::View<'a>>,
    }
    pub(super) fn prepare(
        member: &Member,
        _: &super::bald_input_cache_fingerprint::Blob<'_>,
        context: Context<'_>,
        reference: Option<&Reference>,
        coordinate: (u32, u32, bool),
        rows: (&[u8], &[u8]),
    ) -> Option<scalar::Repair> {
        use scalar::proofs::{Jobs, PatchBlobView, PatchFile};
        let Context { file, tree, allocated, image, surviving, headers, loader } = context;
        assert!(file.secs.is_empty());
        let offset = match image.len() {
            8 => 0,
            super::LEN => super::FIELD as u64,
            _ => panic!("unexpected image"),
        };
        scalar::proofs::prepare(
            member,
            &PatchBlobView { jobs: Jobs(&(offset, 8)) },
            scalar::proofs::Context {
                file: &PatchFile,
                tree: &scalar::proofs::Tree(tree.0),
                allocated,
                image,
                surviving,
                headers,
                loader,
            },
            reference,
            coordinate,
            rows,
        )
    }
    pub(super) fn threaded(_: &Reference, _: &[u8], _: &Tree<'_>) -> Option<()> {
        panic!("threading is disabled")
    }
    pub(super) mod coverage {
        pub(in super::super) fn survivors(table: &[u8]) -> Option<Vec<u8>> {
            // One isolated 8-byte field. There cannot be any overlap.
            (table.len() == 24).then(|| vec![255])
        }
    }
}

// A checked one-entry associative container suffices for a single section
// in a single file. Every insert and lookup checks the actual key.
struct BTreeMap<K, V>(Option<(K, V)>);
struct Entry<'a, K, V>(&'a mut BTreeMap<K, V>, K);
impl<K: Eq, V> BTreeMap<K, V> {
    fn new() -> Self {
        Self(None)
    }
    fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.0.replace((key, value)).map(|(old, v)| {
            assert!(old == self.0.as_ref().unwrap().0);
            v
        })
    }
    fn get(&self, key: &K) -> Option<&V> {
        self.0.as_ref().filter(|(k, _)| k == key).map(|(_, v)| v)
    }
    fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        Entry(self, key)
    }
}
impl<'a, K: Eq, V> Entry<'a, K, V> {
    fn or_insert_with(self, f: impl FnOnce() -> V) -> &'a mut V {
        let Entry(map, k) = self;
        if let Some((old, _)) = &map.0 {
            assert!(*old == k);
        }
        &mut map.0.get_or_insert_with(|| (k, f())).1
    }
    fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }
}
impl<K, V> IntoIterator for BTreeMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::option::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

fn row(index: u32, addend: i64) -> [u8; 24] {
    let mut out = [0; 24];
    out[8..12].copy_from_slice(&bald_elf_types::R_X86_64_64.to_le_bytes());
    out[12..16].copy_from_slice(&index.to_le_bytes());
    out[16..24].copy_from_slice(&addend.to_le_bytes());
    out
}

// Unroll the library slice comparison separately. The longest slice
// compared in this fixture is the twelve-byte (symbol, addend) suffix.
// Check the bound at every call and compare all bytes, including zeroes.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn equal_slices<T: PartialEq<U>, U>(left: &[T], right: &[U]) -> bool {
    assert!(left.len() <= 12 && right.len() <= 12);
    macro_rules! same {
        ($i:expr) => {
            left.len() <= $i || left[$i] == right[$i]
        };
    }
    left.len() == right.len()
        && same!(0)
        && same!(1)
        && same!(2)
        && same!(3)
        && same!(4)
        && same!(5)
        && same!(6)
        && same!(7)
        && same!(8)
        && same!(9)
        && same!(10)
        && same!(11)
}

// The member has no landing-pad targets. Require both inputs to the
// external merge to remain empty before taking its immediate return.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn merge_empty(kept: &mut Vec<Reference>, additions: Vec<Reference>) -> Option<()> {
    assert!(kept.is_empty() && additions.is_empty());
    Some(())
}

#[kani::proof]
#[kani::stub(<[u8] as std::prelude::v1::PartialEq<[u8]>>::eq, equal_slices)]
#[kani::stub(bald_elf_incr_endbr_codec::references::merge, merge_empty)]
#[kani::unwind(3)]
fn pending_routes_reach_the_file_before_clearance() {
    let addresses: [u64; 2] = kani::any();
    let session = Session(addresses);
    // Quantify the step as well as the two edits. Step zero establishes
    // exactly the fresh image and retained state used as step one's input.
    // The second check therefore spans every successful predecessor, even
    // when the new row cannot be discharged. No state survives the call
    // except the field and the retained binding table in this fixture.
    let initial: i64 = kani::any();
    let middle = kani::any_where(|i: &u32| (1..=2).contains(i));
    let first: i64 = kani::any();
    kani::assume(middle != 1 || first != initial);
    let later = kani::any_where(|i: &u32| (1..=3).contains(i));
    let last: i64 = kani::any();
    kani::assume(later != middle || first != last);
    let second: bool = kani::any();
    let (index, addend, symbol, next) = if second { (middle, first, later, last) } else { (1, initial, middle, first) };
    let mut image = addresses[index as usize - 1].wrapping_add_signed(addend);
    let old = row(index, addend);
    let valid_blob: bool = kani::any();
    let fixed: bool = kani::any();
    let change = Change { blob_offset: usize::from(!valid_blob), section: 7, ordinal: 0 };
    let file = File {
        path: String::new(),
        note: bald_input_cache_patch::NoteFields::at_record(64).unwrap(),
        data: row(symbol, next),
        member_drifts: None,
        route_changes: Slot(Some(change)),
        secs: Slot(None),
    };
    let mut plan =
        FastPatchPlan { cache: Cache { rename: None }, output: Output { files: [file], repairs: vec![], lld: true } };
    let placed: bool = kani::any();
    let word = image.to_le_bytes();
    let mut full: [u8; LEN] = kani::any();
    full[FIELD..FIELD + 8].copy_from_slice(&word);
    let result = prepare(
        Context {
            cache: CacheRead(&old),
            session: &session,
            image: if placed { &full } else { &word },
            pad: [0; 4],
            nop: [0; 4],
            threading: false,
            scalar_graph_fixed: fixed,
        },
        &mut plan,
        &mut Tree(&[]),
        &mut Overrides(&()),
    );
    let accepted = valid_blob && fixed && symbol != 3;
    assert!(result.is_some() == accepted);
    let file = &plan.output.files[0];
    assert!(plan.output.repairs.is_empty());
    if !accepted {
        assert!(file.route_changes.len() == 1 && file.secs.is_empty());
        kani::cover!(second && valid_blob && fixed && symbol == 3, "second binding missing");
        kani::cover!(second && !valid_blob && fixed && symbol == 2, "unmatched pending route");
        return;
    }
    // The next lookup uses the bindings returned by this transition.
    // With no eligible heads there must be no retained references.
    let changes = result.unwrap();
    assert!(changes.old.0.is_none());
    let members = changes.members.get(&0).unwrap();
    assert!(members.len() == 1 && members[0].references.is_empty());
    let bindings = &members[0].bindings;
    assert!(bindings.len() == 2 && bindings[0].index == 1 && bindings[1].index == 2);
    assert!(bindings[0].address == addresses[0] && bindings[1].address == addresses[1]);
    assert!(!bindings[0].gnu_hidden && !bindings[1].gnu_hidden);
    assert!(members[0].name.is_empty() && members[0].heads.is_empty() && members[0].owner.is_none());
    let fresh = (i128::from(addresses[symbol as usize - 1]) + i128::from(next)) as u64;
    assert!(file.route_changes.is_empty());
    assert!(file.secs.len() == usize::from(image != fresh));
    if let Some(section) = file.secs.first() {
        let output = section.output.as_ref().unwrap();
        assert!(output.out_off.is_none() && output.size == 0 && output.src_off == 0);
        assert!(section.section_hash.is_none() && section.window_hash.is_none());
        let PatchMode::FieldWrites { writes } = &output.mode else { panic!("expected a field repair") };
        assert!(writes.len() == 1);
        let write = &writes[0];
        assert!(
            write.target == FieldTarget::Section
                && write.width == 8
                && write.output_offset == if placed { FIELD as u64 } else { 0 }
        );
        image = write.value;
    }
    assert!(image == fresh);
    kani::cover!(placed && second && !file.secs.is_empty(), "second repair in the preview fixture");
    kani::cover!(second && symbol != index && next == addend, "retargeted second edit");
    kani::cover!(second && symbol == index && next != addend, "second addend changed");
    kani::cover!(second && file.secs.is_empty(), "changed dependencies with equal value");
    kani::cover!(!second && image == fresh, "first edit establishes the next input");
}
