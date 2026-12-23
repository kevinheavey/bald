//! A reference queued for the archive-extraction drain, and the definition
//! states it is settled by.

pub mod order;
pub mod repeats;
use bald_input_types::LazySym;
use bald_resolve_extract_types::WhyReferrer;
use bald_resolve_lazy_providers::MemberIndex;
use bald_resolve_lazy_table::{Definition, EntryRef, LazyTable};

pub type Cause<'link> = (&'link [u8], WhyReferrer);

/// How a member's symbol defines its name, if it does.
#[inline(always)]
pub fn defines(symbol: &LazySym<'_>) -> Option<Definition> {
    match symbol {
        LazySym::Def(_) => Some(Definition::Weak),
        LazySym::Common(_) => Some(Definition::Common),
        LazySym::StrongDef(_) => Some(Definition::Real),
        LazySym::StrongUndef(_) | LazySym::WeakUndef(_) => None,
    }
}

/// Borrow a queue with its optional parallel trace. Eager seed collection
/// retains names only for reports. Ordered replay needs causes even when
/// there are no names, so it uses a separate writer with a different row type.
pub struct QueueWriter<'a, 'table, T> {
    queue: &'a mut Vec<QueueEntry<'table>>,
    trace: Option<&'a mut Vec<T>>,
}

impl<'a, 'table, T: Copy> QueueWriter<'a, 'table, T> {
    #[inline]
    pub fn new(queue: &'a mut Vec<QueueEntry<'table>>, trace: Option<&'a mut Vec<T>>) -> Self {
        debug_assert!(trace.as_ref().is_none_or(|rows| rows.len() == queue.len()));
        Self { queue, trace }
    }

    #[inline]
    pub fn push(&mut self, entry: QueueEntry<'table>, row: impl FnOnce() -> T) {
        self.queue.push(entry);
        if let Some(trace) = &mut self.trace {
            trace.push(row());
        }
    }

    /// Compact both columns in the same order, evaluating the predicate once.
    #[inline]
    pub fn retain(&mut self, mut keep: impl FnMut(&QueueEntry<'table>) -> bool) {
        let Some(trace) = &mut self.trace else {
            self.queue.retain(keep);
            return;
        };
        let (mut read, mut written) = (0, 0);
        self.queue.retain(|entry| {
            let retain = keep(entry);
            if retain {
                trace[written] = trace[read];
                written += 1;
            }
            read += 1;
            retain
        });
        trace.truncate(written);
    }
}

/// A definition or reference's exact point within an eager input. Ordinary
/// objects publish definitions at zero; DSOs retain dynsym order.
#[derive(Clone, Copy)]
pub struct ReadDefinition<'table> {
    pub input: usize,
    pub state: &'table std::sync::atomic::AtomicU8,
    pub symbol: u32,
    pub value: Definition,
    pub reference: bool,
}
impl ReadDefinition<'_> {
    pub fn point(&self) -> (usize, u32) {
        (self.input, self.symbol)
    }
}
const _: [(); 24] = [(); std::mem::size_of::<ReadDefinition<'_>>()];

/// A queued reference, already resolved to its extraction-table entry.
/// Names absent from the table can never extract a member and are not queued.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct QueueEntry<'table> {
    pub entry: EntryRef<'table>,
    /// The member the reference extracts; for a common, the member whose
    /// real definition upgrades it, if there is one.
    pub member: Option<MemberIndex>,
    pub fallback: MemberIndex,
    pub upgrade_common: bool,
    /// An input read after the archive of `member` made this
    /// plain reference: a definition raised since it was queued settles it.
    pub after_provider: bool,
    /// The input shares a group with that archive, which GNU ld scans
    /// again before anything after the group.
    pub in_group: bool,
    /// A hidden, internal or protected reference: only a regular input's
    /// definition settles it.
    pub local: bool,
    /// An explicit -u reference, read before any inputs by LLD.
    pub early: bool,
    pub blocked: bool,
    /// An expression read needs no archive upgrade once any definition exists.
    pub expression: bool,
    /// LLD script value reads run after undefined-glob extraction.
    pub late_expression: bool,
}

impl<'table> QueueEntry<'table> {
    pub fn new<const UPGRADE_COMMON: bool>(lazy: &LazyTable, entry: EntryRef<'table>) -> Self {
        let (_, any_member, real_member) = entry.state_and_members(lazy);
        Self {
            entry,
            fallback: any_member,
            member: if UPGRADE_COMMON { real_member } else { Some(any_member) },
            upgrade_common: UPGRADE_COMMON,
            after_provider: false,
            in_group: false,
            local: false,
            early: false,
            blocked: false,
            expression: false,
            late_expression: false,
        }
    }

    /// A plain reference extracting `member`, as `LazyTable::pick` chose.
    #[inline]
    pub fn picked(entry: EntryRef<'table>, member: MemberIndex) -> Self {
        Self {
            entry,
            member: Some(member),
            fallback: member,
            upgrade_common: false,
            after_provider: false,
            in_group: false,
            local: false,
            early: false,
            blocked: false,
            expression: false,
            late_expression: false,
        }
    }

    /// A plain reference from the eager input at position `file`.
    #[inline]
    pub fn reference_from(lazy: &LazyTable, entry: EntryRef<'table>, file: usize) -> Self {
        let member = lazy.pick(entry, file);
        let after_provider = file > member.index();
        Self {
            after_provider,
            in_group: after_provider && !lazy.order().backward(member.index(), file),
            blocked: lazy.order().blocks(member.index(), file),
            ..Self::picked(entry, member)
        }
    }

    /// The reference to queue for an undefined name of the extracted member
    /// `referrer`; none if its provider is extracted already.
    #[inline]
    pub fn from_member(
        lazy: &LazyTable,
        entry: EntryRef<'table>,
        referrer: usize,
        live: &[bool],
        local: bool,
    ) -> Option<Self> {
        let provider = lazy.pick(entry, referrer);
        if live[provider.index()] {
            return None;
        }
        let blocked = lazy.order().blocks(provider.index(), referrer);
        Some(Self { blocked, local, ..Self::picked(entry, provider) })
    }

    /// The member a plain reference extracts.
    #[inline]
    pub fn target(&self) -> usize {
        self.member.unwrap_or(self.fallback).index()
    }

    /// LLD common upgrades follow the regular COMMON even when a DSO
    /// supplies the name; ordinary references still see shared definitions.
    #[inline]
    pub fn definition_state(&self, lazy: &LazyTable) -> Definition {
        if self.local || self.upgrade_common && lazy.order().is_lld() {
            self.entry.regular_state(lazy)
        } else {
            self.entry.definition_state(lazy)
        }
    }

    /// The member that a plain reference extracts now, in an archive walk
    /// with these extracted members.
    #[inline]
    pub fn wanted(&self, lazy: &LazyTable, live: &[bool]) -> Option<usize> {
        if self.settled(lazy) {
            return None;
        }
        let member = self.member?.index();
        if live[member] { None } else { Some(member) }
    }

    /// Whether a reference read after its provider's archive needs nothing
    /// more: a definition raised since settles it.
    #[inline]
    pub fn settled(&self, lazy: &LazyTable) -> bool {
        let state = self.definition_state(lazy);
        self.blocked
            || lazy.default_blocked(self.entry, self.target())
            || ((self.after_provider || self.expression) && state.is_defined())
    }
}

const _: [(); 24] = [(); std::mem::size_of::<QueueEntry<'_>>()];
