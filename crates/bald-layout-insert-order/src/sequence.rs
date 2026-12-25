//! The layout order while INSERT statements move its sections.
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use rustc_hash::FxHashMap;

/// Before the first section and after the last.
const END: usize = usize::MAX;

/// A ring of the sections through its start, so that moving one costs the
/// same wherever it is.
pub struct Sequence<'a> {
    outputs: &'a [OutputSection],
    /// By section; the start comes last.
    next: Vec<usize>,
    previous: Vec<usize>,
    /// The sections of the script's commands, by command.
    commands: Vec<(usize, OutputSectionId)>,
    /// The sections of each name, if there are many statements.
    names: Option<FxHashMap<&'a [u8], Vec<OutputSectionId>>>,
}

impl<'a> Sequence<'a> {
    pub fn new(outputs: &'a [OutputSection], order: &[OutputSectionId], statements: usize) -> Self {
        let start = outputs.len();
        let (mut next, mut previous) = (vec![END; start + 1], vec![END; start + 1]);
        let mut last = start;
        for id in order.iter().map(|id| id.index()).chain([start]) {
            (next[last], previous[id]) = (id, last);
            last = id;
        }
        let commands = order.iter().filter_map(|&id| Some((outputs[id].script_index()?, id)));
        let mut commands: Vec<_> = commands.collect();
        commands.sort_unstable();
        let names = (statements > 8).then(|| {
            let mut names = FxHashMap::<_, Vec<_>>::default();
            order.iter().for_each(|&id| names.entry(outputs[id].name.as_ref()).or_default().push(id));
            names
        });
        Self { outputs, next, previous, commands, names }
    }
    /// The place before every section.
    pub fn start(&self) -> usize {
        self.outputs.len()
    }
    pub fn before(&self, place: usize) -> usize {
        self.previous[place]
    }
    /// The section after `place`.
    pub fn after(&self, place: usize) -> Option<OutputSectionId> {
        self.section(self.next[place])
    }
    fn section(&self, place: usize) -> Option<OutputSectionId> {
        (place != self.start()).then(|| OutputSectionId::from_usize_unchecked(place))
    }
    pub fn iter(&self) -> impl Iterator<Item = OutputSectionId> {
        std::iter::successors(self.after(self.start()), |id| self.after(id.index()))
    }
    fn iter_back(&self) -> impl Iterator<Item = OutputSectionId> {
        let before = |place: usize| self.section(self.previous[place]);
        std::iter::successors(before(self.start()), move |id| before(id.index()))
    }
    fn contains(&self, id: OutputSectionId) -> bool {
        self.next[id.index()] != END
    }
    /// The one section in the order that `ids` holds, or else which of them `found` finds.
    fn pick(
        &self,
        ids: &[OutputSectionId],
        found: impl FnOnce() -> Option<OutputSectionId>,
    ) -> Option<OutputSectionId> {
        let mut present = ids.iter().copied().filter(|&id| self.contains(id));
        let first = present.next()?;
        if present.next().is_none() { Some(first) } else { found() }
    }
    fn named(&self, name: &[u8]) -> Option<&[OutputSectionId]> {
        self.names.as_ref().map(|names| names.get(name).map_or(&[][..], Vec::as_slice))
    }
    pub fn first_named(&self, name: &[u8]) -> Option<OutputSectionId> {
        let find = || self.iter().find(|&id| self.outputs[id].name.as_ref() == name);
        self.named(name).map_or_else(find, |ids| self.pick(ids, find))
    }
    pub fn last_named(&self, name: &[u8]) -> Option<OutputSectionId> {
        let find = || self.iter_back().find(|&id| self.outputs[id].name.as_ref() == name);
        self.named(name).map_or_else(find, |ids| self.pick(ids, find))
    }
    pub fn any_named(&self, name: &[u8], holds: impl Fn(&OutputSection) -> bool) -> bool {
        let holds = |id| self.contains(id) && self.outputs[id].name.as_ref() == name && holds(&self.outputs[id]);
        match self.named(name) {
            Some(ids) => ids.iter().copied().any(holds),
            None => self.iter().any(holds),
        }
    }
    /// The first section of `name` that the linker made and no command describes.
    pub fn linker_made(&self, name: &[u8]) -> Option<OutputSectionId> {
        let made = |id: OutputSectionId| self.outputs[id].linker_made(name);
        match self.named(name) {
            Some(ids) if !ids.iter().copied().any(made) => None,
            _ => self.iter().find(|&id| made(id)),
        }
    }
    /// Whether `command` has a section, also while that is moved.
    pub fn describes(&self, command: usize) -> bool {
        self.commands.binary_search_by_key(&command, |&(ci, _)| ci).is_ok()
    }
    pub fn first_of(&self, command: usize) -> Option<OutputSectionId> {
        let first = self.commands.partition_point(|&(ci, _)| ci < command);
        let mut sections = self.commands[first..].iter().take_while(|&&(ci, _)| ci == command);
        let &(_, id) = sections.next()?;
        if sections.next().is_some() {
            return self.iter().find(|&id| self.outputs[id].script_index() == Some(command));
        }
        self.contains(id).then_some(id)
    }
    pub fn remove(&mut self, id: OutputSectionId) {
        let (before, after) = (self.previous[id.index()], self.next[id.index()]);
        (self.next[before], self.previous[after]) = (after, before);
        self.next[id.index()] = END;
    }
    pub fn insert_after(&mut self, place: usize, id: OutputSectionId) {
        let after = std::mem::replace(&mut self.next[place], id.index());
        self.previous[after] = id.index();
        (self.previous[id.index()], self.next[id.index()]) = (place, after);
    }
}
