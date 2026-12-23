//! Room for bytes the linker inserts in a script output section.
use bald_input_types::InputSectionId;
use bald_layout_placement::Placement;
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use rustc_hash::FxHashMap;

/// Below this many insertions, searching the body for each is cheaper than
/// an index of it.
const INDEXED: usize = 16;

/// Makes room in the script body that lays an output section out: replayed
/// at its final address, the body places its inputs afresh. Positions are
/// island-free placement offsets.
pub struct ScriptRoom<'a, 'link> {
    plan: &'a mut ScriptSecPlan,
    placements: &'a [&'link mut [Placement]],
    index: Option<Index>,
    /// Bytes to go right before an item, in the order asked for.
    leads: Vec<(usize, u64)>,
}

/// Where the inputs are among a body's items.
struct Index {
    /// Each input's first item.
    items: FxHashMap<InputSectionId, usize>,
    /// The items that are inputs, each with the highest offset up to it and
    /// the lowest from it on.
    inputs: Vec<(usize, u64, u64)>,
}

fn offset(placements: &[&mut [Placement]], section: InputSectionId) -> u64 {
    placements[section.file().index()][section.section().index()].offset
}

/// The body's inputs, each with its item.
#[expect(clippy::wildcard_enum_match_arm)]
fn inputs(plan: &ScriptSecPlan) -> impl DoubleEndedIterator<Item = (usize, InputSectionId)> + '_ {
    plan.items.iter().enumerate().filter_map(|(at, item)| match item {
        ScriptItem::Input { section, .. } => Some((at, *section)),
        _ => None,
    })
}

impl Index {
    fn new(plan: &ScriptSecPlan, placements: &[&mut [Placement]]) -> Self {
        let mut items = FxHashMap::with_capacity_and_hasher(plan.items.len(), Default::default());
        let mut bounds = Vec::with_capacity(plan.items.len());
        let mut highest = 0;
        for (at, section) in inputs(plan) {
            items.entry(section).or_insert(at);
            let offset = offset(placements, section);
            highest = offset.max(highest);
            bounds.push((at, highest, offset));
        }
        let mut lowest = u64::MAX;
        for (.., offset) in bounds.iter_mut().rev() {
            lowest = lowest.min(*offset);
            *offset = lowest;
        }
        Self { items, inputs: bounds }
    }
}

impl<'a, 'link> ScriptRoom<'a, 'link> {
    pub(crate) fn new(
        plan: &'a mut ScriptSecPlan,
        placements: &'a [&'link mut [Placement]],
        insertions: usize,
    ) -> Self {
        let index = (insertions >= INDEXED).then(|| Index::new(plan, placements));
        Self { plan, placements, index, leads: Vec::new() }
    }

    fn find(&self, section: InputSectionId) -> Option<usize> {
        match &self.index {
            Some(index) => index.items.get(&section).copied(),
            None => inputs(self.plan).find_map(|(at, id)| (id == section).then_some(at)),
        }
    }

    /// The first input at `position` or later.
    fn following(&self, position: u64) -> Option<usize> {
        let Some(index) = &self.index else {
            return inputs(self.plan).find_map(|(at, id)| (offset(self.placements, id) >= position).then_some(at));
        };
        let next = index.inputs.partition_point(|&(_, highest, _)| highest < position);
        index.inputs.get(next).map(|&(at, ..)| at)
    }

    /// The last input before `position`.
    fn preceding(&self, position: u64) -> Option<usize> {
        let Some(index) = &self.index else {
            let mut inputs = inputs(self.plan).rev();
            return inputs.find_map(|(at, id)| (offset(self.placements, id) < position).then_some(at));
        };
        let next = index.inputs.partition_point(|&(.., lowest)| lowest < position);
        next.checked_sub(1).map(|last| index.inputs[last].0)
    }

    /// Before the input `(file, section, 0)`, or at another offset into it.
    /// Fresh bins may have different offsets before address-sensitive ALIGN
    /// replay.
    pub fn at_input(&mut self, (file, section, delta): (usize, usize, u64), bytes: u64) -> bool {
        let Some(at) = self.find(InputSectionId::from_usize_unchecked(file, section)) else {
            return false;
        };
        if delta == 0 {
            self.leads.push((at, bytes));
        } else if let ScriptItem::Input { advance, .. } = &mut self.plan.items[at] {
            *advance = delta.max(*advance) + bytes;
        }
        true
    }

    /// A landing pad goes right before the input it precedes: stretching the
    /// previous input across script items (`. += N`) would replay them.
    pub fn before_input(&mut self, position: u64, bytes: u64) -> bool {
        match self.following(position) {
            Some(at) => {
                self.leads.push((at, bytes));
                true
            }
            None => self.at(position, bytes),
        }
    }

    /// The input section before `position` advances to past the insertion,
    /// so what follows it, a script's trailing `_etext = .` included, lands
    /// after it. At the first input section, the bytes go right before it.
    pub fn at(&mut self, position: u64, bytes: u64) -> bool {
        if let Some(at) = self.preceding(position) {
            if let ScriptItem::Input { section, advance, .. } = &mut self.plan.items[at] {
                *advance = (position - offset(self.placements, *section)).max(*advance) + bytes;
            }
            return true;
        }
        // Before the first input section: a BTI pad group for it.
        let first = inputs(self.plan).next();
        self.leads.extend(first.map(|(at, _)| (at, bytes)));
        first.is_some()
    }
}

impl Drop for ScriptRoom<'_, '_> {
    fn drop(&mut self) {
        if self.leads.is_empty() {
            return;
        }
        self.leads.sort_by_key(|&(at, _)| at);
        let mut leads = self.leads.drain(..).peekable();
        let items = std::mem::take(&mut self.plan.items);
        self.plan.items.reserve_exact(items.len() + leads.len());
        for (at, item) in items.into_iter().enumerate() {
            while let Some((_, bytes)) = leads.next_if(|&(before, _)| before == at) {
                self.plan.items.push(ScriptItem::Advance(bytes));
            }
            self.plan.items.push(item);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_layout_merge_types::OutputSectionId;

    fn plan(items: Vec<ScriptItem>) -> ScriptSecPlan {
        ScriptSecPlan {
            address_sensitive: true,
            input_policy: 0,
            memory_eligible: true,
            zero_contents: false,
            out_sec: OutputSectionId::from_u32(0),
            subalign: None,
            items,
            order_groups: Vec::new(),
        }
    }

    /// The body after each insertion alone, searched and shifted in turn.
    fn one_by_one(items: &mut Vec<ScriptItem>, offsets: &[u64], call: (u32, u64, u64)) -> bool {
        let ids: Vec<_> = (items.iter().enumerate())
            .filter_map(|(at, item)| {
                let ScriptItem::Input { section, .. } = item else { return None };
                Some((at, section.section().index()))
            })
            .collect();
        let (kind, value, bytes) = call;
        let lead = match kind {
            0 => ids.iter().find(|&&(_, id)| id as u64 == value),
            1 => ids.iter().find(|&&(_, id)| offsets[id] >= value),
            _ => None,
        };
        if let Some(&(at, _)) = lead {
            items.insert(at, ScriptItem::Advance(bytes));
            return true;
        }
        if kind == 0 {
            return false;
        }
        let before = ids.iter().rev().find(|&&(_, id)| offsets[id] < value);
        match (before, ids.first()) {
            (Some(&(at, id)), _) => {
                let ScriptItem::Input { advance, .. } = &mut items[at] else { unreachable!() };
                *advance = (value - offsets[id]).max(*advance) + bytes;
                true
            }
            (None, Some(&(first, _))) => {
                items.insert(first, ScriptItem::Advance(bytes));
                true
            }
            (None, None) => false,
        }
    }

    #[test]
    fn many_insertions_give_the_body_that_one_at_a_time_gives() {
        let mut state = 7u32;
        let mut next = |bound: u64| {
            state = state.wrapping_mul(1_103_515_245).wrapping_add(12345);
            u64::from(state >> 16) % bound
        };
        for round in 0..2000 {
            // Repeated inputs, equal offsets and offsets that go back.
            let sections = next(8);
            let mut row: Vec<Placement> = (0..8)
                .map(|_| Placement { out_sec: OutputSectionId::from_u32(0).into(), offset: next(6) * 8 })
                .collect();
            if round % 2 == 0 {
                row.sort_by_key(|placement| placement.offset);
            }
            let offsets: Vec<u64> = row.iter().map(|placement| placement.offset).collect();
            let items: Vec<ScriptItem> = (0..next(12))
                .map(|_| match next(4) {
                    0 => ScriptItem::Align(16),
                    1 => ScriptItem::Advance(1),
                    _ => ScriptItem::Input {
                        section: InputSectionId::from_u32(0, next(sections.max(1)) as u32),
                        align: 1,
                        advance: next(9),
                        sh_type: 1,
                        merge: false,
                        scripted: true,
                    },
                })
                .collect();
            let calls: Vec<_> = (0..next(9))
                .map(|_| (next(3) as u32, next(9) * if round % 3 == 0 { 1 } else { 7 }, next(5) + 1))
                .collect();
            let mut expected = items.clone();
            let found: Vec<bool> = calls.iter().map(|&call| one_by_one(&mut expected, &offsets, call)).collect();
            let placements = [&mut row[..]];
            for insertions in [1, INDEXED] {
                let mut plan = plan(items.clone());
                let mut room = ScriptRoom::new(&mut plan, &placements, insertions);
                let made: Vec<bool> = (calls.iter())
                    .map(|&(kind, value, bytes)| match kind {
                        0 => room.at_input((0, value as usize, 0), bytes),
                        1 => room.before_input(value, bytes),
                        _ => room.at(value, bytes),
                    })
                    .collect();
                drop(room);
                assert_eq!(made, found);
                assert_eq!(format!("{:?}", plan.items), format!("{expected:?}"), "{items:?} {offsets:?} {calls:?}");
            }
        }
    }
}
