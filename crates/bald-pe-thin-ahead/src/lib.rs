#![forbid(unsafe_code)]

//! Members of thin archives, which are files of their own, read ahead of
//! their selection.
use bald_input_cache_notes::dependencies::Ledger;
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::PathBuf;

/// A member's place: its archive's slot, and its offset there. A large link
/// takes tens of thousands of members with long paths.
type Member = (usize, u64);

/// A thin member's file as it was read, and the dependencies noted by that
/// (`Ledger::deferring`), to record once it is selected.
pub struct ThinMember<'link> {
    pub path: PathBuf,
    pub bytes: &'link [u8],
    pub deferred: Vec<PathBuf>,
}

/// The thin members read ahead and those selected.
#[derive(Default)]
pub struct ThinMembers<'link> {
    ahead: FxHashMap<Member, ThinMember<'link>>,
    /// Members selected and read.
    selected: FxHashSet<Member>,
    /// The paths of those selected that `ahead` never had.
    paths: Vec<PathBuf>,
}

impl<'link> ThinMembers<'link> {
    /// Keep `member`, read ahead of its turn, for [`Self::take`].
    pub fn adopt(&mut self, at: Member, member: ThinMember<'link>) {
        self.ahead.entry(at).or_insert(member);
    }

    /// The bytes of the member at `at`, if it was read ahead; what its read
    /// noted is recorded now, in load order.
    pub fn take(&mut self, at: Member, ledger: &Ledger) -> Option<&'link [u8]> {
        let member = self.ahead.get_mut(&at)?;
        ledger.record_all(std::mem::take(&mut member.deferred));
        Some(member.bytes)
    }

    /// Select `members`, in load order, that were read ahead and are parsed:
    /// their bytes are not asked for again.
    pub fn select(&mut self, members: impl IntoIterator<Item = (Member, ThinMember<'link>)>, ledger: &Ledger) {
        let mut noted = Vec::new();
        for (at, member) in members {
            if self.selected.insert(at) {
                noted.extend(member.deferred);
            }
            self.paths.push(member.path);
        }
        ledger.record_all(noted);
    }

    /// `more` members may be selected next.
    pub fn expect(&mut self, more: usize) {
        self.selected.reserve(more);
        self.paths.reserve(more);
    }

    /// Whether the member at `at` was selected and read before; it is from
    /// now on. Its later selections need not read it again.
    pub fn selected_before(&mut self, at: Member) -> bool {
        !self.selected.insert(at)
    }

    /// The path of every member read ahead.
    pub fn into_paths(self) -> impl Iterator<Item = PathBuf> {
        self.ahead.into_values().map(|member| member.path).chain(self.paths)
    }
}
