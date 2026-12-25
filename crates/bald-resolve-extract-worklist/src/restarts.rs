//! Which order the first selection of archive members follows, whether a conflict may stop it, and when a finished one is given up.
use bald_resolve_extract_chosen::{Chosen, DrainOrder};

/// What a link knows before it selects members.
#[derive(Clone, Copy)]
pub struct Known {
    /// It links like ld.lld, and not like GNU ld.
    pub lld: bool,
    /// An --as-needed library is in a group.
    pub groups: bool,
    /// The order in which files are loaded matters.
    pub loads: bool,
    /// The command line forces a name.
    pub forced: bool,
    /// The names of the archives are in several tables.
    pub partitioned: bool,
}

impl Known {
    /// Whether a link follows GNU ld's scan at once. `script` says whether expressions of a script load members or a script
    /// defines names, and `large` whether that is faster for these archives.
    #[inline(always)]
    pub fn scans_first(self, script: impl FnOnce() -> bool, large: impl FnOnce() -> bool) -> bool {
        !self.lld && (self.groups || self.loads || script() || self.forced || self.partitioned && large())
    }

    /// The argument of [`crate::initial_choice`]: `stops` is [`stops_early`], and `conditional` says whether shared libraries
    /// may leave out definitions.
    #[inline(always)]
    pub fn compact(self, stops: bool, conditional: bool) -> bool {
        stops || self.partitioned || self.forced || conditional || self.loads
    }
}

/// Whether a conflict stops the first selection: with wildcards, for a report like ld.lld's, and on hosts where that is faster.
#[inline(always)]
pub fn stops_early(globs: bool, host: impl FnOnce() -> bool, lld_report: bool) -> bool {
    globs || host() || lld_report
}

/// Whether a selection ends here: at a conflict, or if the last step `released` no more references.
#[inline(always)]
pub fn ends(chosen: &Chosen<'_>, released: bool) -> bool {
    chosen.needs_restart() || !released
}

/// Whether libraries that a group shows late can leave the selection as it is: it loaded files in the order of the command
/// line (`sorted`), or released no references of a library that it needs.
#[inline(always)]
pub fn may_stand(chosen: &Chosen<'_>, sorted: bool) -> bool {
    sorted || !chosen.released_needed
}

/// Whether a finished selection is given up for one in ld.lld's order.
#[inline(always)]
pub fn replays_lld(chosen: &Chosen<'_>, lld: bool) -> bool {
    lld && chosen.lld_conflict()
}

/// A selection in ld.lld's order. `frontiers` has the files whose references it follows first, if that order matters.
pub fn in_lld_order<'link>(frontiers: Option<Vec<usize>>) -> Chosen<'link> {
    let mut chosen = Chosen::default();
    chosen.order = DrainOrder::LldDepthFirst;
    chosen.lld_frontiers = frontiers;
    chosen
}

/// Whether a finished selection is given up for one in GNU ld's scan order. `sorted` says whether it loaded files in the
/// order of the command line.
#[inline(always)]
pub fn replays_gnu(chosen: &Chosen<'_>, lld: bool, sorted: impl FnOnce() -> bool) -> bool {
    !lld && !chosen.in_order() && (chosen.contested() || !sorted())
}

/// Whether references that only a dropped library's definition held back drew their members in after all others.
#[inline(always)]
pub fn out_of_order(chosen: &Chosen<'_>, sorted: impl FnOnce() -> bool) -> bool {
    chosen.missed_late || chosen.released_late && !sorted()
}
