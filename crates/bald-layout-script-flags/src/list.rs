//! ld's statement list while orphans join it.
use bald_layout_merge_types::OutputSectionId;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Entry {
    /// A script command, by index.
    Command(usize),
    /// An orphan, by output section index.
    Orphan(OutputSectionId),
}

/// The list's start. An entry goes in after a node, or after the start.
pub const START: usize = 0;

/// The script's commands (command `i` is node `i + 1`) and the orphans placed
/// among them (the nodes after those, in the order they were placed). A
/// script can leave a section for each function an orphan, so each joins
/// without moving the others.
pub struct List {
    commands: usize,
    orphans: Vec<OutputSectionId>,
    /// By node; the list is a ring through its start.
    next: Vec<usize>,
    previous: Vec<usize>,
    /// The node itself, or for an orphan the last command before it.
    command: Vec<usize>,
}

impl List {
    pub fn new(commands: usize) -> Self {
        Self {
            commands,
            orphans: Vec::new(),
            next: (1..=commands).chain([START]).collect(),
            previous: std::iter::once(commands).chain(0..commands).collect(),
            command: (0..=commands).collect(),
        }
    }

    pub fn command(index: usize) -> usize {
        index + 1
    }

    pub fn entry(&self, node: usize) -> Entry {
        match node.checked_sub(self.commands + 1) {
            Some(orphan) => Entry::Orphan(self.orphans[orphan]),
            None => Entry::Command(node - 1),
        }
    }

    pub fn after(&self, node: usize) -> impl Iterator<Item = usize> {
        std::iter::successors(Some(self.next[node]), |&node| Some(self.next[node])).take_while(|&node| node != START)
    }

    pub fn before(&self, node: usize) -> impl Iterator<Item = usize> {
        std::iter::successors(Some(self.previous[node]), |&node| Some(self.previous[node]))
            .take_while(|&node| node != START)
    }

    pub fn nodes(&self) -> impl Iterator<Item = usize> {
        self.after(START)
    }

    pub fn insert(&mut self, at: usize, orphan: OutputSectionId) -> usize {
        let (node, next) = (self.next.len(), self.next[at]);
        self.orphans.push(orphan);
        self.next.push(next);
        self.previous.push(at);
        self.command.push(self.command[at]);
        self.next[at] = node;
        self.previous[next] = node;
        node
    }

    /// The earlier of two places, where no orphan lies between `end` and the
    /// command after it.
    pub fn earlier(&self, at: usize, end: usize) -> usize {
        if self.command[at] <= self.command[end] { at } else { end }
    }
}
