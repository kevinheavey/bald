#![forbid(unsafe_code)]

//! A selection walk's own state, which a resumed walk saves and restores.
//!
//! [`WalkMut`] is the state a load changes, by reference; [`WalkView`] reads
//! it, [`WalkState`] owns a copy, and [`Loaded`] keeps what a walk loaded up
//! to its checkpoint. Each conversion between them names every field, so a
//! field added to one that is not carried through the others fails to
//! compile.
use bald_pe_extract_queue::{Checkpoint, Stage};
use bald_pe_extract_steps::Parsed;
use bald_pe_extract_types::{ArchiveSymbols, MemberKey, ParsedCoff};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

type Member = (usize, u64);

/// A walk's state, as its caller holds it: the objects, summaries and
/// locations, the imports and their name IDs, the names claimed, the
/// members loaded, and each loaded member's queue entry.
pub struct WalkMut<'k, 'a> {
    pub objects: &'k mut Vec<ParsedCoff<'a>>,
    pub summaries: &'k mut Vec<Arc<ArchiveSymbols>>,
    pub locs: &'k mut Vec<Option<MemberKey>>,
    pub imports: &'k mut Vec<bald_coff_archive::ShortImport>,
    pub import_ids: &'k mut Vec<(usize, usize)>,
    pub claims: &'k mut FxHashSet<usize>,
    pub members: &'k mut FxHashSet<Member>,
    pub replay: &'k mut FxHashMap<Member, Arc<Parsed>>,
}

/// [`WalkMut`]'s state, read, with the counts before the walk (`base`,
/// `import_base`) and how many libraries have their requesters.
pub struct WalkView<'k, 'a> {
    pub base: usize,
    pub objects: &'k [ParsedCoff<'a>],
    pub summaries: &'k [Arc<ArchiveSymbols>],
    pub locs: &'k [Option<MemberKey>],
    pub import_base: usize,
    pub imports: &'k [bald_coff_archive::ShortImport],
    pub import_ids: &'k [(usize, usize)],
    pub claims: &'k FxHashSet<usize>,
    pub members: &'k FxHashSet<Member>,
    pub replay: &'k FxHashMap<Member, Arc<Parsed>>,
    pub requesters: usize,
}

/// [`WalkMut`]'s state, owned: what a test build walks afresh from.
#[derive(Clone)]
pub struct WalkState<'a> {
    objects: Vec<ParsedCoff<'a>>,
    summaries: Vec<Arc<ArchiveSymbols>>,
    locs: Vec<Option<MemberKey>>,
    imports: Vec<bald_coff_archive::ShortImport>,
    import_ids: Vec<(usize, usize)>,
    claims: FxHashSet<usize>,
    members: FxHashSet<Member>,
    replay: FxHashMap<Member, Arc<Parsed>>,
}

impl<'a> WalkMut<'_, 'a> {
    pub fn view(&self, (base, import_base): (usize, usize), requesters: usize) -> WalkView<'_, 'a> {
        let WalkMut { objects, summaries, locs, imports, import_ids, claims, members, replay } = self;
        WalkView {
            base,
            objects,
            summaries,
            locs,
            import_base,
            imports,
            import_ids,
            claims,
            members,
            replay,
            requesters,
        }
    }

    pub fn state(&self) -> WalkState<'a> {
        let WalkMut { objects, summaries, locs, imports, import_ids, claims, members, replay } = self;
        WalkState {
            objects: objects.to_vec(),
            summaries: summaries.to_vec(),
            locs: locs.to_vec(),
            imports: imports.to_vec(),
            import_ids: import_ids.to_vec(),
            claims: (*claims).clone(),
            members: (*members).clone(),
            replay: (*replay).clone(),
        }
    }

    /// What differs between this walk's state and `other`'s, by field:
    /// objects by identity, name and origin, and imports as they print.
    pub fn differs(&self, other: &WalkMut<'_, 'a>) -> Vec<&'static str> {
        let WalkMut { objects, summaries, locs, imports, import_ids, claims, members, replay } = self;
        let object = |o: &ParsedCoff<'_>| (o.data.as_ptr(), o.data.len(), o.name.clone(), format!("{:?}", o.origin));
        let entry = |e: &Arc<Parsed>| (e.symbols.defined.clone(), e.symbols.undefined.clone(), e.libraries.clone());
        let mut replays: Vec<_> = replay.iter().map(|(k, e)| (*k, entry(e))).collect();
        let mut others: Vec<_> = other.replay.iter().map(|(k, e)| (*k, entry(e))).collect();
        replays.sort_unstable();
        others.sort_unstable();
        let same_summaries = |a: &[Arc<ArchiveSymbols>], b: &[Arc<ArchiveSymbols>]| {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.defined == b.defined && a.undefined == b.undefined)
        };
        [
            ("objects", objects.iter().map(object).ne(other.objects.iter().map(object))),
            ("summaries", !same_summaries(summaries, other.summaries)),
            ("locations", **locs != *other.locs),
            ("imports", format!("{imports:?}") != format!("{:?}", other.imports)),
            ("import names", **import_ids != *other.import_ids),
            ("claims", **claims != *other.claims),
            ("members", **members != *other.members),
            ("queue entries", replays != others),
        ]
        .into_iter()
        .filter_map(|(what, differs)| differs.then_some(what))
        .collect()
    }
}

impl<'a> WalkState<'a> {
    pub fn walk(&mut self) -> WalkMut<'_, 'a> {
        let WalkState { objects, summaries, locs, imports, import_ids, claims, members, replay } = self;
        WalkMut { objects, summaries, locs, imports, import_ids, claims, members, replay }
    }
}

/// A walk's loads up to its [`Checkpoint`]: the objects, summaries and
/// locations past `base` (the inputs before the walk), the imports past
/// theirs, the names claimed, the members loaded and their queue entries;
/// and how many libraries had their requesters then.
pub struct Loaded<'a> {
    base: usize,
    objects: Vec<ParsedCoff<'a>>,
    summaries: Vec<Arc<ArchiveSymbols>>,
    locs: Vec<Option<MemberKey>>,
    import_base: usize,
    imports: Vec<bald_coff_archive::ShortImport>,
    import_ids: Vec<(usize, usize)>,
    claims: FxHashSet<usize>,
    members: FxHashSet<Member>,
    replay: FxHashMap<Member, Arc<Parsed>>,
    requesters: usize,
}

impl<'a> Loaded<'a> {
    pub fn new(view: WalkView<'_, 'a>) -> Self {
        let WalkView {
            base,
            objects,
            summaries,
            locs,
            import_base,
            imports,
            import_ids,
            claims,
            members,
            replay,
            requesters,
        } = view;
        Self {
            base,
            objects: objects[base..].to_vec(),
            summaries: summaries[base..].to_vec(),
            locs: locs[base..].to_vec(),
            import_base,
            imports: imports[import_base..].to_vec(),
            import_ids: import_ids[import_base..].to_vec(),
            claims: claims.clone(),
            members: members.clone(),
            replay: replay.clone(),
            requesters,
        }
    }

    /// Restore these loads into `walk`, which holds the inputs before them.
    fn restore(self, walk: &mut WalkMut<'_, 'a>) {
        let Loaded {
            base: _,
            objects,
            summaries,
            locs,
            import_base: _,
            imports,
            import_ids,
            claims,
            members,
            replay,
            requesters: _,
        } = self;
        let WalkMut {
            objects: walk_objects,
            summaries: walk_summaries,
            locs: walk_locs,
            imports: walk_imports,
            import_ids: walk_import_ids,
            claims: walk_claims,
            members: walk_members,
            replay: walk_replay,
        } = walk;
        walk_objects.extend(objects);
        walk_summaries.extend(summaries);
        walk_locs.extend(locs);
        walk_imports.extend(imports);
        walk_import_ids.extend(import_ids);
        **walk_claims = claims;
        **walk_members = members;
        **walk_replay = replay;
    }
}

/// A round's checkpoint and its caller's loads, for the next round.
pub struct Resume<'a> {
    pub checkpoint: Checkpoint,
    pub loaded: Loaded<'a>,
    /// The walk's state after its first stage, which the checkpoint is past
    /// or before: the libraries that may be new were not asked for by then.
    pub stage: Option<Stage>,
}

impl<'a> Resume<'a> {
    /// Continue the next round from here, restoring these loads into
    /// `walk`, if it can: `walk` holds the same inputs as before them, the
    /// member stopped at is the last one loaded, every object loaded is the
    /// one still kept (`kept`: not after a reset), and no library added since
    /// (past this round's count of `requesters`) was requested by an input
    /// before that member. Returns the checkpoint, with that member's queue
    /// entry as this round makes it (`entry`), also put in `walk`'s.
    pub fn resume(
        self: Box<Self>,
        walk: &mut WalkMut<'_, 'a>,
        requesters: &[(usize, String)],
        kept: impl Fn(MemberKey) -> bool,
        entry: impl FnOnce(&ParsedCoff<'a>, &Arc<ArchiveSymbols>) -> Parsed,
    ) -> Option<(Checkpoint, Arc<Parsed>, Option<Stage>)> {
        let Resume { checkpoint, loaded, stage } = *self;
        let before = |by: &str| {
            let earlier = &loaded.objects[..loaded.objects.len().saturating_sub(1)];
            walk.objects.iter().chain(earlier).any(|object| object.name == by)
        };
        let added = requesters.get(loaded.requesters..)?;
        let usable = (walk.objects.len(), walk.imports.len()) == (loaded.base, loaded.import_base)
            && loaded.locs.last().copied().flatten().map(MemberKey::location) == Some(checkpoint.member())
            && loaded.locs.iter().flatten().all(|&loc| kept(loc))
            && added.iter().all(|(_, by)| !before(by));
        if !usable {
            return None;
        }
        let member = checkpoint.member();
        let (object, symbols) = (loaded.objects.last()?.clone(), loaded.summaries.last()?.clone());
        loaded.restore(walk);
        let entry = Arc::new(entry(&object, &symbols));
        walk.replay.insert(member, entry.clone());
        let stage = stage.filter(|_| checkpoint.is_late());
        Some((checkpoint, entry, stage))
    }
}
