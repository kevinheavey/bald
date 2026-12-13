pub mod candidates;
pub mod catalog;
pub mod definers;
pub mod hits;

use bald_dso_definitions::DsoSym;
use bald_resolve_extract_types::demand::Kind as DemandKind;

/// A name's position in the demand catalog, independent of input arrival order.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct DemandSlot(pub usize);

/// Keep the dense columns separate for demand queries. Definitions and their
/// stronger classifications must always be updated together.
///
/// ```compile_fail,E0616
/// let mut seen = bald_resolve_demand_state::FirstSeen::new(2);
/// seen.definition[1] = 4;
/// ```
///
/// ```compile_fail,E0308
/// let mut seen = bald_resolve_demand_state::FirstSeen::new(2);
/// let library = 1usize;
/// seen.root_ir_reference(library, 2);
/// ```

#[derive(Clone, Default)]
pub struct FirstSeen {
    reference: Vec<usize>,
    /// Allocated only when a plugin input actually contributes a reference.
    plugin_reference: Vec<usize>,
    /// Sorted (slot, arrival) pairs of native weak referrers.
    weak_reference: Vec<(usize, usize)>,
    /// Dependency queries preserve flags from IR read before this library.
    retain_ir_dependencies: bool,
    definition: Vec<usize>,
    common: Vec<usize>,
    strong_definition: Vec<usize>,
    /// Loaded strong IR providers settle dependency-only IR demand before codegen.
    plugin_definition: rustc_hash::FxHashSet<usize>,
}
/// For queries over the inputs `seen` covers, or fewer: per library (the
/// catalog `slots` of its definitions), whether none can keep it (see
/// [`FirstSeen::unreferenced`]), and the positions of the definitions `seen`
/// finds referenced or COMMON, the only ones such a query can find demanded.
pub fn focus(seen: &FirstSeen, slots: &[Vec<usize>], shared: &[bool]) -> (Vec<bool>, Vec<Vec<u32>>) {
    let used = |slot: usize| seen.reference[slot] != usize::MAX || seen.common[slot] != usize::MAX;
    let never = slots.iter().map(|slots| seen.unreferenced(slots, shared)).collect();
    let focus = (slots.iter())
        .map(|slots| (slots.iter().enumerate()).filter(|&(_, &slot)| used(slot)).map(|(at, _)| at as u32).collect())
        .collect();
    (never, focus)
}
impl FirstSeen {
    /// Whether no input `self` scanned references a library's definitions
    /// (their `slots`) or holds them as COMMON, and no library references
    /// them strongly (`shared`): no query over those inputs keeps it.
    fn unreferenced(&self, slots: &[usize], shared: &[bool]) -> bool {
        self.plugin_reference.is_empty()
            && (slots.iter())
                .all(|&slot| self.reference[slot] == usize::MAX && self.common[slot] == usize::MAX && !shared[slot])
    }
    pub fn new(slots: usize) -> Self {
        Self {
            reference: vec![usize::MAX; slots],
            definition: vec![usize::MAX; slots],
            common: vec![usize::MAX; slots],
            strong_definition: vec![usize::MAX; slots],
            ..Self::default()
        }
    }
    /// A batch cannot escape or expose unsorted weak references to readers.
    #[inline]
    pub fn record_batch(&mut self, write: impl FnOnce(&mut Batch<'_>)) {
        let weak_before = self.weak_reference.len();
        write(&mut Batch { seen: self, weak_before });
    }

    #[inline]
    pub fn script_event(&mut self, DemandSlot(slot): DemandSlot, at: usize, defined: bool) {
        let position = if defined { &mut self.definition[slot] } else { &mut self.reference[slot] };
        *position = (*position).min(if defined { at.saturating_sub(1) } else { at });
    }

    #[inline]
    pub fn omit_ir_reference(&mut self, DemandSlot(slot): DemandSlot) {
        if let Some(at) = self.plugin_reference.get_mut(slot) {
            *at = usize::MAX;
        }
    }

    #[inline]
    pub fn retain_ir_dependencies(&mut self) {
        self.retain_ir_dependencies = true;
    }

    #[inline]
    pub fn retains_ir_dependencies(&self) -> bool {
        self.retain_ir_dependencies
    }

    #[inline]
    pub fn definition(&self, DemandSlot(slot): DemandSlot) -> usize {
        self.definition[slot]
    }
    #[inline]
    pub fn common(&self, DemandSlot(slot): DemandSlot) -> usize {
        self.common[slot]
    }
    #[inline]
    pub fn strong_definition(&self, DemandSlot(slot): DemandSlot) -> usize {
        self.strong_definition[slot]
    }
    #[inline]
    pub fn native_references(&self) -> &[usize] {
        &self.reference
    }
    #[inline]
    pub fn plugin_references(&self) -> &[usize] {
        &self.plugin_reference
    }
    #[inline]
    pub fn weak_references(&self) -> &[(usize, usize)] {
        &self.weak_reference
    }
    /// Only an empty-span pre-codegen replay proves these are first-pass definitions.
    /// Actual generated spans can publish later archive loads at earlier coordinates.
    pub fn settled_before_plugin(&self, slot: Option<DemandSlot>, policy: Option<&PluginRescan>) -> bool {
        policy.is_some_and(|policy| {
            policy.inputs.is_empty() && slot.is_some_and(|slot| self.definition(slot) < policy.boundary)
        })
    }
    /// A command root supplies the regular flag copied to its default-version alias.
    pub fn root_ir_reference(&mut self, slot: DemandSlot, library: usize) {
        if let Some(&at) = self.plugin_reference.get(slot.0)
            && at < library
            && self.definition(slot) >= library
            && !self.replaced_ir(slot, library, library)
        {
            self.reference[slot.0] = self.reference[slot.0].min(at);
        }
    }
    pub fn forget_inputs(&mut self) {
        self.reference.fill(usize::MAX);
        self.definition.fill(usize::MAX);
        self.common.fill(usize::MAX);
        self.strong_definition.fill(usize::MAX);
        self.plugin_reference.clear();
        self.weak_reference.clear();
        self.plugin_definition.clear();
    }
    #[inline]
    pub fn reference(&self, slot: DemandSlot, name: &[u8], symbol: &DsoSym<'_>) -> usize {
        self.reference_at(slot, name, symbol, usize::MAX, usize::MAX)
    }
    #[inline]
    pub fn reference_at(
        &self,
        DemandSlot(slot): DemandSlot,
        _name: &[u8],
        _symbol: &DsoSym<'_>,
        library: usize,
        boundary: usize,
    ) -> usize {
        let native = self.reference[slot];
        if self.plugin_reference.is_empty() {
            return native;
        }
        let plugin = self.plugin_reference.get(slot).copied().unwrap_or(usize::MAX);
        if plugin >= native {
            return native;
        }
        // An IR reference keeps a default-version definition's library as a
        // native one does (GNU ld before 2.45 dropped it: PR 32854).
        if self.retain_ir_dependencies && plugin < library && !self.plugin_definition.contains(&slot) {
            return plugin;
        }
        if self.weak_reference.is_empty() {
            return plugin;
        }
        let boundary = if plugin < library { library } else { boundary };
        let weak = self.weak_reference.partition_point(|&(other, at)| (other, at) <= (slot, plugin));
        if self.weak_reference.get(weak).is_some_and(|&(other, at)| other == slot && at < boundary) {
            native
        } else {
            plugin
        }
    }
    /// A later native weak reference replaced the original nonweak IR flag
    /// before this library's relevant input/group boundary.
    pub fn replaced_ir(&self, DemandSlot(slot): DemandSlot, library: usize, boundary: usize) -> bool {
        let plugin = self.plugin_reference.get(slot).copied().unwrap_or(usize::MAX);
        if plugin >= self.reference[slot] {
            return false;
        }
        let boundary = if plugin < library { library } else { boundary };
        let weak = self.weak_reference.partition_point(|&(other, at)| (other, at) <= (slot, plugin));
        self.weak_reference.get(weak).is_some_and(|&(other, at)| other == slot && at < boundary)
    }
    fn order_weak_references(&mut self) {
        self.weak_reference.sort_unstable();
        self.weak_reference.dedup();
    }
    pub fn weak_replaced_ir(&self) -> bool {
        self.weak_reference.iter().any(|&(slot, weak)| {
            self.plugin_reference.get(slot).is_some_and(|&ir| ir < weak && ir < self.reference[slot])
        })
    }
    fn plugin_reference_slot(&mut self, slot: usize, generated: bool) -> &mut usize {
        if generated {
            return &mut self.reference[slot];
        }
        if self.plugin_reference.is_empty() {
            self.plugin_reference.resize(self.reference.len(), usize::MAX);
        }
        &mut self.plugin_reference[slot]
    }
}

/// Compiler-only helper references become visible at the plugin's trailing
/// library rescan. IR references retain their original input positions.
#[derive(Clone)]
pub struct PluginRescan {
    pub inputs: std::ops::Range<usize>,
    pub boundary: usize,
    pub names: Vec<(u64, usize)>,
    pub original: rustc_hash::FxHashSet<usize>,
}
impl PluginRescan {
    #[inline]
    pub fn bind(&mut self, slots: &rustc_hash::FxHashMap<(u64, usize), usize>) {
        self.original = self.names.iter().filter_map(|name| slots.get(name).copied()).collect();
    }
}

/// A scoped write pass. Weak referrers from all files are ordered once
/// before the next query, including when a caller catches an unwind.
pub struct Batch<'a> {
    seen: &'a mut FirstSeen,
    weak_before: usize,
}

impl Batch<'_> {
    #[inline]
    pub fn file(
        &mut self,
        arrival: usize,
        policy: Option<&PluginRescan>,
        hits: impl IntoIterator<Item = (DemandSlot, DemandKind)>,
    ) {
        let mut input = InputHistory { seen: self.seen, policy, arrival };
        for hit in hits {
            input.record(hit);
        }
    }
}

impl Drop for Batch<'_> {
    #[inline]
    fn drop(&mut self) {
        if self.seen.weak_reference.len() != self.weak_before {
            self.seen.order_weak_references();
        }
    }
}

// Every hit from a file shares its arrival and plugin rescan policy.
// Apply each (slot, kind) pair to all affected histories together.
struct InputHistory<'a> {
    seen: &'a mut FirstSeen,
    policy: Option<&'a PluginRescan>,
    arrival: usize,
}
impl InputHistory<'_> {
    #[inline]
    fn record(&mut self, (DemandSlot(slot), kind): (DemandSlot, DemandKind)) {
        let seen = &mut *self.seen;
        let (policy, arrival) = (self.policy, self.arrival);
        let (first, at) = match kind {
            DemandKind::WeakReference => {
                seen.weak_reference.push((slot, arrival));
                return;
            }
            DemandKind::PluginWeakReference => return,
            DemandKind::Reference => (&mut seen.reference[slot], arrival),
            DemandKind::PluginReference => {
                let at = policy.filter(|policy| !policy.original.contains(&slot)).map_or(arrival, |p| p.boundary);
                (seen.plugin_reference_slot(slot, policy.is_some()), at)
            }
            DemandKind::PluginDefinition => {
                seen.plugin_definition.insert(slot);
                (&mut seen.definition[slot], arrival)
            }
            DemandKind::WeakDefinition | DemandKind::StrongDefinition | DemandKind::Common => {
                (&mut seen.definition[slot], arrival)
            }
        };
        *first = (*first).min(at);
        let first = match kind {
            DemandKind::Common => &mut seen.common[slot],
            DemandKind::StrongDefinition | DemandKind::PluginDefinition => &mut seen.strong_definition[slot],
            DemandKind::Reference
            | DemandKind::PluginReference
            | DemandKind::WeakReference
            | DemandKind::PluginWeakReference
            | DemandKind::WeakDefinition => return,
        };
        *first = (*first).min(at);
    }
}

#[test]
fn definition_histories_share_slot_and_arrival() {
    let mut seen = FirstSeen::new(2);
    seen.record_batch(|batch| batch.file(7, None, [(DemandSlot(1), DemandKind::PluginDefinition)]));
    assert!(seen.plugin_definition.contains(&1));
    assert_eq!(seen.strong_definition[1], 7);
    seen.record_batch(|batch| batch.file(5, None, [(DemandSlot(1), DemandKind::StrongDefinition)]));
    seen.record_batch(|batch| batch.file(3, None, [(DemandSlot(1), DemandKind::Common)]));
    seen.record_batch(|batch| batch.file(4, None, [(DemandSlot(0), DemandKind::WeakDefinition)]));
    assert_eq!(seen.definition, [4, 3]);
    assert_eq!(seen.common, [usize::MAX, 3]);
    assert_eq!(seen.strong_definition, [usize::MAX, 5]);
    seen.forget_inputs();
    seen.record_batch(|batch| batch.file(9, None, [(DemandSlot(0), DemandKind::StrongDefinition)]));
    assert_eq!(seen.definition, [9, usize::MAX]);
    assert_eq!(seen.strong_definition, [9, usize::MAX]);
    assert!(seen.plugin_definition.is_empty());
}
