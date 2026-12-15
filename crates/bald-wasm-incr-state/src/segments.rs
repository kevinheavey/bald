//! Saved runtime segment bindings; coordinates are always input-relative.
use anyhow::{Context as _, Result};
use bald_wasm_compress::compress::Location;
use bald_wasm_object::object::Object;
use bald_wasm_segments::segments::SegmentIndex;
use std::borrow::Cow;

#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Plan(Vec<Binding>);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Data,
    Element,
}
impl Kind {
    fn of(element: bool) -> Self {
        if element { Self::Element } else { Self::Data }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Input(u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Output(u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binding {
    key: (Kind, Input),
    output: Output,
}
impl Binding {
    pub fn from_wire(element: bool, input: u32, output: u32) -> Self {
        Self { key: (Kind::of(element), Input(input)), output: Output(output) }
    }
}
impl Plan {
    pub fn from_sorted(rows: Vec<Binding>) -> Option<Self> {
        rows.windows(2).all(|p| p[0].key < p[1].key).then_some(Self(rows))
    }
    pub fn rows(&self) -> impl ExactSizeIterator<Item = (bool, u32, u32)> + '_ {
        self.0.iter().map(|b| {
            let (kind, Input(input)) = b.key;
            (kind == Kind::Element, input, b.output.0)
        })
    }
    fn lookup(&self, index: SegmentIndex) -> Option<u32> {
        let (kind, i) = match index {
            SegmentIndex::Data(i) => (Kind::Data, i),
            SegmentIndex::Element(i) => (Kind::Element, i),
        };
        let key = (kind, Input(i.try_into().ok()?));
        self.0.binary_search_by_key(&key, |b| b.key).ok().map(|at| self.0[at].output.0)
    }
}
impl Plan {
    pub fn record(
        object: &Object<'_>,
        live: impl Fn(usize) -> bool,
        mut index: impl FnMut(bool, usize) -> Option<u32>,
    ) -> Option<Self> {
        let mut keys: Vec<_> = [(false, &object.code_data_refs), (true, &object.code_element_refs)]
            .into_iter()
            .flat_map(|(element, bodies)| {
                bodies
                    .iter()
                    .enumerate()
                    .filter(|(ci, refs)| !refs.is_empty() && live(*ci))
                    .flat_map(move |(_, refs)| refs.iter().map(move |&(_, i)| (element, i)))
            })
            .collect();
        keys.sort_unstable();
        keys.dedup();
        keys.into_iter()
            .map(|(element, i)| Some(Binding::from_wire(element, i.try_into().ok()?, index(element, i)?)))
            .collect::<Option<Vec<_>>>()
            .map(Self)
    }
    pub fn rewrite<'b>(&self, object: &Object<'_>, ci: usize, bytes: &'b [u8]) -> Result<(Cow<'b, [u8]>, Location)> {
        if object.code_data_refs.get(ci).is_none_or(Vec::is_empty)
            && object.code_element_refs.get(ci).is_none_or(Vec::is_empty)
        {
            return Ok((Cow::Borrowed(bytes), Location::default()));
        }
        bald_wasm_segments::segments::try_rewrite_code::<false>(object, ci, bytes, |index| {
            self.lookup(index).context("a runtime segment binding changed")
        })
        .context("rewriting saved segment indices")
    }
}

/// File-backed segment placement, for active data and passive templates.
pub fn data_position(
    address: Option<u64>,
    segments: &[bald_wasm_segments::segments::Output<'_>],
) -> Option<(u32, u64)> {
    let address = address?;
    let at = segments.partition_point(|s| s.runtime.address <= address).checked_sub(1)?;
    let segment = &segments[at];
    let relative = address - segment.runtime.address;
    (relative < segment.bytes.len() as u64).then_some((segment.runtime.index?, relative))
}

#[test]
fn binding_domains_and_order() {
    let data = Binding::from_wire(false, 0, 17);
    let element = Binding::from_wire(true, 0, 28);
    let plan = Plan::from_sorted(vec![data, element]).unwrap();
    assert_eq!(plan.lookup(SegmentIndex::Data(0)), Some(17));
    assert_eq!(plan.lookup(SegmentIndex::Element(0)), Some(28));
    assert!(Plan::from_sorted(vec![element, data]).is_none());
    assert!(Plan::from_sorted(vec![data, data]).is_none());
}

#[test]
fn replay_borrows_unchanged_code_and_reports_removed_bindings() {
    let mut object = Object::default();
    let plan = Plan::from_sorted(vec![Binding::from_wire(false, 0, 17)]).unwrap();
    assert!(matches!(plan.rewrite(&object, 0, &[0]).unwrap().0, Cow::Borrowed(_)));
    object.code_element_refs.push(vec![(0, 0)]);
    assert!(plan.rewrite(&object, 0, &[0]).is_err());
}
