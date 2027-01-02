//! COMDAT and legacy linkonce deduplication.

use anyhow::{Result, bail};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_elf_abi::Shdr;
use bald_elf_types::SHF_LINK_ORDER;
use bald_input_storage::{ArenaAlloc, LinkStorage, par_collect_ok};
use bald_input_types::{COMDAT_BYTES_UNKNOWN, ComdatGroup, ComdatGroupId, FileId, FileRef, SectionId};
use bald_par::Par;
use bald_parallel_write::{prefetch_ahead, prefetch_read};
use bald_resolve_types::{NSHARDS, same_name};
use bald_section_class::SectionClass;

/// COMDAT group deduplication: for each GRP_COMDAT signature, the first file
/// in link order owns the group; other files' members are discarded. Runs
/// after archive extraction: only live files can own a group.
///
/// Run `beside` once during selection. Walk large input sets by file.
/// When there are few files, queue the fixed set of shard walks first
/// so their last worker can start before the smaller parallel jobs.
pub fn dedup_comdats<'link, R: Send>(
    par: &Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    lld: bool,
    beside: impl FnOnce(&Par) -> R + Send,
) -> (Result<Discards>, R) {
    // Plain-C links have no COMDAT groups; skip all three passes.
    if files.iter().all(|o| o.comdat_groups.is_empty()) {
        let beside = beside(par);
        let masks = dedup_linkonce(par, storage, files, (0..files.len()).map(|_| None).collect(), lld);
        let dropped = vec![None; files.len()];
        return (Ok(followed_away(par, files, masks, dropped)), beside);
    }

    if files.len() >= 32 {
        let (direct, beside) = par.join(|par| by_file(par, storage, files, lld), beside);
        if let Some(selected) = direct {
            return (selected, beside);
        }
        return (sharded(par, storage, files, lld, |_| ()).0, beside);
    }
    sharded(par, storage, files, lld, beside)
}

// A bounded shared table lets each worker visit a whole file. No mask
// is published until every winner has been decided. A long probe chain
// or an unrepresentable signature returns the entire link to the shards.
fn by_file<'link>(
    par: &Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    lld: bool,
) -> Option<Result<Discards>> {
    let order = bald_resolve_load_order::group_files(files);
    let selection = bald_comdat_election::select(par, files, order.as_deref().unwrap_or(&[]))?;
    let filled = par_collect_ok(
        par,
        par.iter(files).enumerate().map(|(fi, obj)| {
            let mut mask = None;
            let mut dropped = (!obj.section_features.has_linkonce()).then_some(0);
            let groups = obj.comdat_groups;
            for (i, lost) in selection.file(fi, groups.len()).enumerate() {
                if lost {
                    let bytes = obj.comdat_bytes.get(i).copied().unwrap_or(COMDAT_BYTES_UNKNOWN);
                    dropped = add_bytes(dropped, bytes);
                    if !mark_group(&mut mask, obj.sections.len(), groups, ComdatGroupId::from_usize_unchecked(i)) {
                        bail!("{}: group member section index out of range", obj.name)
                    }
                }
            }
            Ok((mask, dropped))
        }),
    );
    Some(filled.map(|rows| {
        let (masks, dropped) = rows.into_iter().unzip();
        followed_away(par, files, dedup_linkonce(par, storage, files, masks, lld), dropped)
    }))
}

fn sharded<'link, R: Send>(
    par: &Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    lld: bool,
    beside: impl FnOnce(&Par) -> R + Send,
) -> (Result<Discards>, R) {
    // Sharded by name route: a signature's occurrences all land in one shard
    // and each shard walks files in command-line order, so the winner matches
    // the serial scan's.

    // Phase A (parallel per shard): first occurrence wins, later ones lose and
    // keep their content slice for the mask fill.
    let read_order = bald_resolve_load_order::group_files(files);
    let prefetch = prefetch_ahead();
    let reordered_prefetch: Option<Vec<FileRef<'link>>> =
        read_order.as_ref().filter(|_| prefetch).map(|order| order.iter().map(|&file| files[file]).collect());
    let prefetch_files = reordered_prefetch.as_deref().unwrap_or(files);
    let shard = |sh: usize| {
        // Size once from the shard's occurrence count to avoid rehashing. C++
        // links repeat each signature about three times, so half the bound still
        // avoids rehashing while faulting in half the pages. The loser list
        // reserves the full bound: untouched capacity costs no faults.
        let cap: usize = files.iter().map(|o| (o.comdat_offsets[sh + 1] - o.comdat_offsets[sh]) as usize).sum();
        let mut seen = Signatures(hashbrown::HashTable::with_capacity_in(cap / 2, ArenaAlloc::new(storage)));
        let mut lost = Vec::with_capacity(cap);
        let mut ahead = Ahead(prefetch.then(|| Lookahead::new(prefetch_files, sh)));
        walk_shard(files, read_order.as_deref().unwrap_or(&[]), sh, &mut seen, &mut ahead, &mut lost);
        if read_order.is_some() {
            lost.sort_unstable_by_key(|group| group.file);
        }
        lost
    };
    let mut losers: Vec<Vec<LostGroup>> = (0..NSHARDS).map(|_| Vec::new()).collect();
    let mut other = None;
    par.in_place_scope_fifo(|_, scope| {
        for (sh, lost) in losers.iter_mut().enumerate() {
            let shard = &shard;
            scope.spawn_fifo(move |_, _| *lost = shard(sh));
        }
        scope.spawn_fifo(|par, _| other = Some(beside(par)));
    });
    let beside = other.expect("the scope ran it");
    (discards(par, storage, files, &losers, lld), beside)
}

/// The signatures that one shard has seen: keyed hash and length.
struct Signatures(hashbrown::HashTable<(u64, u32), ArenaAlloc>);

impl Signatures {
    /// Whether an earlier call had this signature. Remember it otherwise.
    #[inline(always)]
    fn repeats(&mut self, confirm: u64, len: u32) -> bool {
        match self.0.entry(confirm, |e| same_name(e.0, e.1 as usize, confirm, len as usize), |e| e.0) {
            hashbrown::hash_table::Entry::Occupied(_) => true,
            hashbrown::hash_table::Entry::Vacant(v) => {
                v.insert((confirm, len));
                false
            }
        }
    }
}

/// The groups of one shard that lose. The first group of a signature wins,
/// and files are visited in the order that they were loaded, which is their
/// own order if `read_order` is empty.
#[inline(always)]
fn walk_shard(
    files: &[FileRef<'_>],
    read_order: &[usize],
    sh: usize,
    seen: &mut Signatures,
    ahead: &mut Ahead<'_, '_>,
    lost: &mut Vec<LostGroup>,
) {
    for ordinal in 0..files.len() {
        let fi = visited(read_order, ordinal);
        walk_file(files, fi, sh, seen, ahead, lost);
    }
}

/// The file at this place of the walk.
#[inline(always)]
fn visited(read_order: &[usize], ordinal: usize) -> usize {
    if read_order.is_empty() { ordinal } else { read_order[ordinal] }
}

/// The same for one file.
#[inline(always)]
fn walk_file(
    files: &[FileRef<'_>],
    fi: usize,
    sh: usize,
    seen: &mut Signatures,
    ahead: &mut Ahead<'_, '_>,
    lost: &mut Vec<LostGroup>,
) {
    let (obj, file) = (files[fi], FileId::from_usize_unchecked(fi));
    for at in obj.comdat_offsets[sh] as usize..obj.comdat_offsets[sh + 1] as usize {
        ahead.step();
        visit(obj, obj.comdat_order[at], file, seen, lost);
    }
}

/// The same for one group.
#[inline(always)]
fn visit(obj: FileRef<'_>, group: ComdatGroupId, file: FileId, seen: &mut Signatures, lost: &mut Vec<LostGroup>) {
    let g = &obj.comdat_groups[group.index()];
    if g.comdat && seen.repeats(g.confirm, g.sig_len) {
        let bytes = match obj.comdat_bytes.get(group.index()) {
            Some(&bytes) => bytes,
            None => COMDAT_BYTES_UNKNOWN,
        };
        lost.push(LostGroup { file, bytes, group });
    }
}

/// The masks of the losing groups' members, filled per file.
fn discards<'link>(
    par: &Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    losers: &[Vec<LostGroup>],
    lld: bool,
) -> Result<Discards> {
    // Each shard's groups are ordered by file. Search at the start of
    // a batch, then continue from where the preceding file stopped.
    // The iterator can split at any point, even when a batch is short.
    let filled = par_collect_ok(
        par,
        par.iter(files).enumerate().with_min_len(32).map_init(
            || (usize::MAX, [0usize; NSHARDS]),
            |(next, starts), (fi, obj)| -> Result<_> {
                let file = FileId::from_usize_unchecked(fi);
                let restart = *next != fi;
                match file_mask(losers, file, obj.comdat_groups, obj.sections.len(), starts, restart) {
                    Some(filled) => {
                        *next = fi + 1;
                        Ok(filled)
                    }
                    None => {
                        *next = usize::MAX;
                        bail!("{}: group member section index out of range", obj.name)
                    }
                }
            },
        ),
    )?;
    let (masks, mut dropped): (Vec<_>, Vec<_>) = filled.into_iter().unzip();
    // Legacy linkonce discards are rare; their files' bytes are recomputed.
    for (dropped, obj) in dropped.iter_mut().zip(files) {
        if obj.section_features.has_linkonce() {
            *dropped = None;
        }
    }
    Ok(followed_away(par, files, dedup_linkonce(par, storage, files, masks, lld), dropped))
}

/// Drop what follows the lost sections, too.
fn followed_away(
    par: &Par,
    files: &[FileRef<'_>],
    masks: Vec<Option<Vec<bool>>>,
    mut dropped: Vec<Option<u64>>,
) -> Discards {
    let (masks, followed) = drop_link_order_dependents(par, files, masks, &mut dropped);
    let orphans = if followed.is_empty() { Vec::new() } else { orphans(files, followed) };
    Discards { masks, dropped_bytes: dropped, orphans }
}

/// One file's mask, absent if it lost nothing, and the copied bytes that it
/// drops. On success each cursor points to the first group of a later
/// file, or the end. Restart unless the previous file succeeded and was
/// its immediate predecessor. A missing section fails the file.
#[inline(always)]
fn file_mask(
    losers: &[Vec<LostGroup>],
    file: FileId,
    groups: &[ComdatGroup<'_>],
    sections: usize,
    starts: &mut [usize],
    restart: bool,
) -> Option<(Option<Vec<bool>>, Option<u64>)> {
    let mut mask: Option<Vec<bool>> = None;
    let mut dropped = Some(0u64);
    for (s, shard) in losers.iter().enumerate() {
        // A shard's losers are in file order.
        let mut at = if restart { shard.partition_point(|lost| lost.file < file) } else { starts[s] };
        while let Some(lost) = lost_by(shard, at, file) {
            dropped = add_bytes(dropped, lost.bytes);
            if !mark_group(&mut mask, sections, groups, lost.group) {
                return None;
            }
            at += 1;
        }
        starts[s] = at;
    }
    Some((mask, dropped))
}

/// Mark one losing group. The file's first one allocates its mask.
#[inline(always)]
fn mark_group(mask: &mut Option<Vec<bool>>, sections: usize, groups: &[ComdatGroup<'_>], group: ComdatGroupId) -> bool {
    if mask.is_none() {
        *mask = Some(vec![false; sections]);
    }
    match mask {
        Some(mask) => mark_members(mask, groups[group.index()].members),
        None => true,
    }
}

/// The loser at this position, if it belongs to the file.
#[inline(always)]
fn lost_by(shard: &[LostGroup], at: usize, file: FileId) -> Option<LostGroup> {
    if at < shard.len() && shard[at].file == file { Some(shard[at]) } else { None }
}

/// The bytes that a file drops so far, if they are known for every group.
#[inline(always)]
fn add_bytes(dropped: Option<u64>, bytes: u32) -> Option<u64> {
    match dropped {
        Some(sum) if bytes != COMDAT_BYTES_UNKNOWN => Some(sum + u64::from(bytes)),
        _ => None,
    }
}

/// Accumulate one losing group in this file's section mask. Stop at
/// the first invalid member so the caller can report the input name.
#[inline]
fn mark_members(mask: &mut [bool], members: &[SectionId]) -> bool {
    for &member in members {
        let index = member.index();
        if index >= mask.len() {
            return false;
        }
        mask[index] = true;
    }
    true
}

#[test]
fn group_mask_accumulates_members_and_stops_on_error() {
    let id = SectionId::from_u32;
    let mut mask = [false, true, false, false, false];
    assert!(mark_members(&mut mask, &[]));
    assert!(mark_members(&mut mask, &[id(4), id(2), id(4)]));
    assert_eq!(mask, [false, true, true, false, true]);
    assert!(!mark_members(&mut mask, &[id(3), id(5), id(0)]));
    assert_eq!(mask, [false, true, true, true, true]);
    assert!(!mark_members(&mut [], &[id(u32::MAX)]));
}

/// Discard masks, and per file the copied bytes they drop when known
/// without re-reading headers (`None`: sum the masked headers instead).
pub struct Discards {
    pub masks: Vec<Option<Vec<bool>>>,
    pub dropped_bytes: Vec<Option<u64>>,
    /// Global symbols of sections that left only because they follow a lost one: file and index.
    pub orphans: Vec<(FileId, u32)>,
}

/// Per file, the sections that left with the one they follow.
type Followed = Vec<(usize, Vec<u32>)>;

/// A link-order section outside the group it describes (GCC <= 10's
/// `__patchable_function_entries`) goes with the losing copy, as in ld.
/// Only files that lost a section pay for the header walk.
/// Sections it newly drops add their copied bytes to `dropped`. Returns them,
/// too, for each file that has some.
fn drop_link_order_dependents(
    par: &Par,
    files: &[FileRef<'_>],
    mut masks: Vec<Option<Vec<bool>>>,
    dropped: &mut [Option<u64>],
) -> (Vec<Option<Vec<bool>>>, Followed) {
    let followed = bald_par::Mutex::new(Vec::new());
    (par.iter_mut(&mut masks).zip(par.iter_mut(dropped)).zip(par.iter(files))).enumerate().for_each(
        |(file, ((mask, dropped), obj))| {
            if let Some(mask) = mask.as_mut().filter(|_| obj.may_have_link_order) {
                let before = lost_followers(obj, mask);
                drop_followers(obj.link_order_sections, obj.sections, obj.sec_class, mask, dropped);
                let mut new = lost_followers(obj, mask);
                if new.len() != before.len() {
                    // Both have the same order.
                    let mut before = before.into_iter().peekable();
                    new.retain(|section| before.next_if_eq(section).is_none());
                    followed.with(|files| files.push((file, new)));
                }
            }
        },
    );
    (masks, followed.into_inner())
}

/// The link-order sections of the file that are lost. If it lists none, any lost section.
fn lost_followers(obj: &FileRef<'_>, mask: &[bool]) -> Vec<u32> {
    if obj.link_order_sections.is_empty() {
        (0u32..).zip(mask).filter(|&(_, &lost)| lost).map(|(section, _)| section).collect()
    } else {
        obj.link_order_sections.iter().copied().filter(|&section| mask[section as usize]).collect()
    }
}

/// The global symbols in these sections, which left only because they follow
/// a lost one. They can be in a group that stays. GNU ld and LLD keep such a
/// definition, and refuse a link that needs it.
#[cold]
fn orphans(files: &[FileRef<'_>], mut followed: Followed) -> Vec<(FileId, u32)> {
    followed.sort_unstable();
    let mut orphans = Vec::new();
    for (file, sections) in followed {
        let obj = files[file];
        let sections: FxHashSet<usize> = sections.into_iter().map(|section| section as usize).collect();
        for symbol in obj.first_global..obj.symbols.len() {
            if obj.sym_real_section(symbol).is_some_and(|section| sections.contains(&section.index())) {
                orphans.push((FileId::from_usize_unchecked(file), symbol as u32));
            }
        }
    }
    orphans
}

/// [`drop_link_order_dependents`] for one file. A follower can come before
/// the section it follows, and that one can follow another. Those that wait
/// for one that a later step may drop are looked up from there, so that a
/// long chain takes one pass.
fn drop_followers(
    listed: &[u32],
    sections: &[Shdr],
    classes: &[SectionClass],
    mask: &mut [bool],
    dropped: &mut Option<u64>,
) {
    // Parse listed the link-order sections; synthetic objects list none.
    let count = if listed.is_empty() { sections.len() } else { listed.len() };
    let mut drop = |mask: &mut [bool], si: usize| {
        if let Some(bytes) = dropped {
            *bytes += copied_bytes(&sections[si], classes, si);
        }
        mask[si] = true;
    };
    // Owners that follow another section, and who follows them.
    let mut waiting: Vec<(usize, usize)> = Vec::new();
    for at in 0..count {
        let si = if listed.is_empty() { at } else { listed[at] as usize };
        if follows_lost(&sections[si], mask, si) {
            drop(mask, si);
        } else if sections[si].sh_flags & SHF_LINK_ORDER != 0 && !mask[si] {
            let owner = sections[si].sh_link as usize;
            if owner != 0 && sections.get(owner).is_some_and(|header| header.sh_flags & SHF_LINK_ORDER != 0) {
                waiting.push((owner, si));
            }
        }
    }
    if waiting.is_empty() {
        return;
    }
    waiting.sort_unstable();
    let mut lost: Vec<usize> = waiting.iter().map(|&(owner, _)| owner).filter(|&owner| mask[owner]).collect();
    lost.dedup();
    while let Some(owner) = lost.pop() {
        let first = waiting.partition_point(|&(other, _)| other < owner);
        for &(_, si) in waiting[first..].iter().take_while(|&&(other, _)| other == owner) {
            if !mask[si] {
                drop(mask, si);
                lost.push(si);
            }
        }
    }
}

/// Whether section `si` is still kept and follows one that is lost. It
/// follows none if its `sh_link` is zero.
#[inline]
fn follows_lost(header: &Shdr, mask: &[bool], si: usize) -> bool {
    let owner = header.sh_link as usize;
    header.sh_flags & SHF_LINK_ORDER != 0 && owner != 0 && !mask[si] && owner < mask.len() && mask[owner]
}

/// The bytes of section `si` if the linker would copy them.
#[inline]
fn copied_bytes(header: &Shdr, classes: &[SectionClass], si: usize) -> u64 {
    if si < classes.len() && classes[si].copied() { header.sh_size } else { 0 }
}

/// The drop mask and dropped bytes for sections with these flags and links, of which `gone` are lost.
#[cfg(test)]
fn after_dropping(links: &[(u64, u32)], listed: &[u32], gone: &[usize]) -> (Vec<bool>, Option<u64>) {
    let sections: Vec<Shdr> = (links.iter())
        .map(|&(sh_flags, sh_link)| Shdr {
            sh_name: 0,
            sh_type: bald_elf_types::SHT_PROGBITS,
            sh_flags,
            sh_addr: 0,
            sh_offset: 0,
            sh_size: 3,
            sh_link,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
        })
        .collect();
    let classes: Vec<SectionClass> = sections.iter().map(SectionClass::of).collect();
    let mut mask = vec![false; sections.len()];
    for &section in gone {
        mask[section] = true;
    }
    let mut dropped = Some(0);
    drop_followers(listed, &sections, &classes, &mut mask, &mut dropped);
    (mask, dropped)
}

#[test]
fn sections_go_with_the_lost_one_they_follow() {
    // 1 is lost, so 4 goes, and 3 and 2, which come before the one they follow. 5 and 6 follow each other, 7 itself,
    // 8 nothing, 9 a section that stays, 10 one that does not exist, and 11 has a link but no flag.
    let follow = bald_elf_types::SHF_ALLOC | SHF_LINK_ORDER;
    let mut links = vec![(0, 0), (follow, 0), (follow, 3), (follow, 4), (follow, 1), (follow, 6), (follow, 5)];
    links.extend([(follow, 7), (follow, 0), (follow, 8), (follow, 99), (bald_elf_types::SHF_ALLOC, 1)]);
    let listed: Vec<u32> = (1..=10).collect();
    for listed in [&listed[..], &[]] {
        let (mask, dropped) = after_dropping(&links, listed, &[1]);
        let gone: Vec<usize> = (0..mask.len()).filter(|&section| mask[section]).collect();
        assert_eq!((gone, dropped), (vec![1, 2, 3, 4], Some(9)));
    }
}

/// A pass over the file for every link of the chain took minutes.
#[test]
fn a_long_chain_of_followers_goes_in_one_pass() {
    let count = 200_000;
    let mut links: Vec<(u64, u32)> = (0..count).map(|section| (SHF_LINK_ORDER, section + 1)).collect();
    links[0] = (0, 0);
    links.push((0, 0));
    let start = std::time::Instant::now();
    let (mask, _) = after_dropping(&links, &[], &[count as usize]);
    assert!(!mask[0] && mask[1..].iter().all(|&lost| lost));
    assert!(start.elapsed() < std::time::Duration::from_secs(10), "{:?}", start.elapsed());
}

/// Groups ahead of the shard walk whose descriptors are fetched.
const GROUP_AHEAD: usize = 12;
/// Files ahead whose headers are fetched; their shard rows and first order
/// entries follow at half and a quarter of the distance.
const FILE_AHEAD: usize = 8;

/// A cursor over one shard's group occurrences, kept a fixed distance ahead
/// of the deduplicating walk, whose scattered descriptor and per-file header
/// reads are memory-latency bound. Only large links run it
/// (`prefetch_ahead`).
struct Lookahead<'a, 'link> {
    files: &'a [FileRef<'link>],
    shard: usize,
    /// The file `rest` belongs to (`usize::MAX` before the first).
    file: usize,
    rest: &'link [ComdatGroupId],
}

/// The cursor, if this link runs one. It only fetches memory early.
struct Ahead<'a, 'link>(Option<Lookahead<'a, 'link>>);

impl Ahead<'_, '_> {
    #[inline(always)]
    fn step(&mut self) {
        if let Some(ahead) = &mut self.0 {
            ahead.step();
        }
    }
}

impl<'a, 'link> Lookahead<'a, 'link> {
    fn new(files: &'a [FileRef<'link>], shard: usize) -> Self {
        let mut ahead = Self { files, shard, file: usize::MAX, rest: &[] };
        for _ in 0..GROUP_AHEAD {
            ahead.step();
        }
        ahead
    }

    #[inline(always)]
    fn step(&mut self) {
        loop {
            if let Some((gi, rest)) = self.rest.split_first() {
                self.rest = rest;
                if let Some(group) = self.files[self.file].comdat_groups.get(gi.index()) {
                    prefetch_read(group);
                }
                return;
            }
            if !self.next_file() {
                return;
            }
        }
    }

    #[inline(never)]
    fn next_file(&mut self) -> bool {
        let file = self.file.wrapping_add(1);
        let Some(obj) = self.files.get(file) else {
            self.file = self.files.len();
            return false;
        };
        let sh = self.shard;
        if let Some(far) = self.files.get(file + FILE_AHEAD) {
            prefetch_read(&far.comdat_order);
            prefetch_read(&far.comdat_offsets);
            prefetch_read(&far.comdat_groups);
        }
        if let Some(mid) = self.files.get(file + FILE_AHEAD / 2) {
            prefetch_read(&mid.comdat_offsets[sh]);
        }
        if let Some(near) = self.files.get(file + FILE_AHEAD / 4)
            && let Some(first) = near.comdat_order.get(near.comdat_offsets[sh] as usize)
        {
            prefetch_read(first);
        }
        let offsets = obj.comdat_offsets;
        self.file = file;
        self.rest = obj.comdat_order.get(offsets[sh] as usize..offsets[sh + 1] as usize).unwrap_or(&[]);
        true
    }
}

#[derive(Clone, Copy)]
struct LostGroup {
    file: FileId,
    /// The group's parse-time copied bytes.
    bytes: u32,
    group: ComdatGroupId,
}

#[derive(Clone, Copy)]
struct LinkonceSection<'link> {
    section: SectionId,
    name: &'link [u8],
    /// The (confirm, length) name key of the symbol this section defines
    /// under its own key (`.gnu.linkonce.t.thunk` → `thunk`), which a
    /// single-member COMDAT group of that signature stands for.
    key: Option<(u64, u32)>,
}

struct FileLinkonceSections<'link> {
    file: FileId,
    sections: Vec<LinkonceSection<'link>>,
}

const LINKONCE: &[u8] = b".gnu.linkonce.";

/// GNU looks up both constructions by the suffix, then compares their symbols.
fn key_linkonce(storage: &LinkStorage, hits: &mut [LinkonceSection<'_>]) {
    for hit in hits {
        let rest = &hit.name[LINKONCE.len()..];
        if let Some(dot) = rest.iter().position(|&b| b == b'.') {
            let name = &rest[dot + 1..];
            hit.key = Some((bald_resolve_types::name_confirm(storage.name_hash().keys(), name), name.len() as u32));
        }
    }
}

/// `.gnu.linkonce.*`: COMDAT before there were section groups.
///
/// One section per vague-linkage definition, named after it, and the rule is
/// the same as a group's: the first one wins and every later section of that
/// name is discarded, symbols and all. Without this a second copy is a
/// duplicate-symbol error. As in ld, a single-member COMDAT group signed
/// with a section's key is a copy too, whichever comes first.
fn dedup_linkonce<'link>(
    par: &Par,
    storage: &LinkStorage,
    files: &[FileRef<'link>],
    mut masks: Vec<Option<Vec<bool>>>,
    lld: bool,
) -> Vec<Option<Vec<bool>>> {
    // Parse already looked at every section's name (it has to, for
    // `.gnu.lto_`) and recorded the answer; rescanning here is measurable on
    // large links for a construction no current compiler emits.
    if files.iter().all(|obj| !obj.section_features.has_linkonce()) {
        return masks;
    }
    let mut found: Vec<FileLinkonceSections<'link>> = par
        .iter(files)
        .enumerate()
        .filter(|(_, obj)| obj.section_features.has_linkonce())
        .map(|(fi, obj)| {
            let mut hits: Vec<LinkonceSection<'link>> = obj
                .sections
                .iter()
                .enumerate()
                .filter_map(|(shndx, shdr)| {
                    let name = obj.section_name(shdr);
                    (name.starts_with(LINKONCE)
                        && (!lld
                            || matches!(
                                name,
                                b".gnu.linkonce.t.__x86.get_pc_thunk.bx"
                                    | b".gnu.linkonce.t.__i686.get_pc_thunk.bx"
                                    // In uClibc-ng's crti.o and crtn.o.
                                    | b".gnu.linkonce.t.__get_pc_thunk_bx"
                            )))
                    .then_some(LinkonceSection {
                        section: SectionId::from_usize_unchecked(shndx),
                        name,
                        key: None,
                    })
                })
                .collect();
            if !lld {
                key_linkonce(storage, &mut hits);
            }
            FileLinkonceSections { file: FileId::from_usize_unchecked(fi), sections: hits }
        })
        .collect();
    let keys: FxHashSet<(u64, u32)> =
        (found.iter()).flat_map(|f| f.sections.iter().filter_map(|hit| hit.key)).collect();
    // Few objects, few sections each: the first occurrence in command-line
    // order owns the name, exactly as with a group signature. A key's owner
    // is a linkonce section (true) or a group (false).
    let mut seen: FxHashSet<&'link [u8]> =
        FxHashSet::with_capacity_and_hasher(found.iter().map(|f| f.sections.len()).sum(), Default::default());
    let mut owners: FxHashMap<(u64, u32), Owners> = FxHashMap::with_capacity_and_hasher(keys.len(), Default::default());
    let mut symbol_sets = SymbolSets((0..files.len()).map(|_| None).collect());
    let read_order = bald_resolve_load_order::group_files(files);
    if let Some(order) = &read_order {
        let mut ranks = vec![0; files.len()];
        for (rank, &file) in order.iter().enumerate() {
            ranks[file] = rank;
        }
        found.sort_unstable_by_key(|found| ranks[found.file.index()]);
    }
    let mut found = found.into_iter().peekable();
    for ordinal in 0..files.len() {
        let fi = read_order.as_ref().map_or(ordinal, |order| order[ordinal]);
        let obj = files[fi];
        let lose = |masks: &mut [Option<Vec<bool>>], shndx: usize| {
            masks[fi].get_or_insert_with(|| vec![false; obj.sections.len()])[shndx] = true;
        };
        // Only a link with a keyed section looks at the groups at all.
        for g in obj.comdat_groups.iter().filter(|_| !keys.is_empty()) {
            let key = (g.confirm, g.sig_len);
            let [member] = g.members else { continue };
            let m = member.index();
            if !g.comdat
                || m >= obj.sections.len()
                || !keys.contains(&key)
                || masks[fi].as_ref().is_some_and(|mask| mask[m])
            {
                continue;
            }
            let earlier = owners.entry(key).or_default();
            if earlier.iter().any(|&(owner, section, linkonce)| {
                linkonce && symbol_sets.matches(files, (owner, section), (fi, *member))
            }) {
                lose(&mut masks, m);
            } else {
                earlier.push((fi, *member, false));
            }
        }
        let Some(found) = found.next_if(|found| found.file.index() == fi) else {
            continue;
        };
        for hit in &found.sections {
            let shndx = hit.section.index();
            if !lld && files[fi].sections[shndx].sh_flags & bald_elf_types::SHF_GROUP != 0 {
                continue;
            }
            if masks[fi].as_ref().is_some_and(|m| m[shndx]) {
                continue;
            }
            let duplicate = !seen.insert(hit.name)
                || hit.key.is_some_and(|key| {
                    let earlier = owners.entry(key).or_default();
                    if earlier.iter().any(|&(owner, section, linkonce)| {
                        !linkonce && symbol_sets.matches(files, (owner, section), (fi, hit.section))
                    }) {
                        true
                    } else {
                        earlier.push((fi, hit.section, true));
                        false
                    }
                });
            if duplicate {
                lose(&mut masks, shndx);
            }
        }
        if !lld {
            lose_orphaned_rodata(&found.sections, &mut masks[fi]);
        }
    }
    masks
}

/// `.gnu.linkonce.r.X` holds the PIC tables of its file's `.gnu.linkonce.t.X`
/// and refers into it: when the code lost to an earlier copy, its tables go
/// too, as in GNU ld (PR 6996), not left pointing into discarded code.
#[cold]
fn lose_orphaned_rodata(hits: &[LinkonceSection<'_>], mask: &mut Option<Vec<bool>>) {
    let Some(mask) = mask else { return };
    for hit in hits {
        let Some(suffix) = hit.name.strip_prefix(b".gnu.linkonce.r.") else { continue };
        let code = hits
            .iter()
            .find(|other| other.name.strip_prefix(b".gnu.linkonce.t.") == Some(suffix) && mask[other.section.index()]);
        if code.is_some() {
            mask[hit.section.index()] = true;
        }
    }
}

type Owner = (usize, SectionId, bool);
#[derive(Default)]
struct Owners {
    first: Option<Owner>,
    rest: Vec<Owner>,
}
impl Owners {
    fn iter(&self) -> impl Iterator<Item = &Owner> {
        self.first.iter().chain(&self.rest)
    }
    fn push(&mut self, owner: Owner) {
        if self.first.is_none() {
            self.first = Some(owner);
        } else {
            self.rest.push(owner);
        }
    }
}
/// GNU compares names, binding, type and visibility, excluding section symbols.
/// One flat table per file avoids an allocation per candidate section.
#[derive(Default)]
struct SymbolSets<'a>(Vec<Option<FileSymbols<'a>>>);
type SectionSymbol<'a> = (SectionId, (&'a [u8], u8, u8));
struct FileSymbols<'a> {
    symbols: Vec<SectionSymbol<'a>>,
    starts: Vec<usize>,
}
impl FileSymbols<'_> {
    fn section(&self, section: SectionId) -> &[SectionSymbol<'_>] {
        &self.symbols[self.starts[section.index()]..self.starts[section.index() + 1]]
    }
}
impl<'a> SymbolSets<'a> {
    fn matches(&mut self, files: &[FileRef<'a>], left: (usize, SectionId), right: (usize, SectionId)) -> bool {
        if files[left.0].sections[left.1.index()].sh_type != files[right.0].sections[right.1.index()].sh_type {
            return false;
        }
        for key in [left, right] {
            self.0[key.0].get_or_insert_with(|| {
                let obj = files[key.0];
                let mut symbols = Vec::with_capacity(obj.symbols.len());
                let mut starts = vec![0; obj.sections.len() + 1];
                for (i, sym) in obj.symbols.iter().enumerate() {
                    if sym.sym_type() != bald_elf_types::STT_SECTION
                        && let Some(section) = obj.sym_real_section(i)
                    {
                        starts[section.index() + 1] += 1;
                        symbols.push((section, (obj.sym_name(sym), sym.st_info, sym.st_other)));
                    }
                }
                symbols.sort_unstable();
                for i in 1..starts.len() {
                    starts[i] += starts[i - 1];
                }
                FileSymbols { symbols, starts }
            });
        }
        let left = self.0[left.0].as_ref().unwrap().section(left.1);
        !left.is_empty()
            && left.iter().map(|(_, s)| s).eq(self.0[right.0].as_ref().unwrap().section(right.1).iter().map(|(_, s)| s))
    }
}

#[test]
fn discard_cursors_handle_gaps_restarts_and_invalid_members() {
    let first = [SectionId::from_u32(1), SectionId::from_u32(3)];
    let last = [SectionId::from_u32(2)];
    let bad = [SectionId::from_u32(4)];
    let groups = [
        ComdatGroup { confirm: 4, members: &first, sig_len: 1, shard: 0, comdat: true },
        ComdatGroup { confirm: 5, members: &last, sig_len: 1, shard: 15, comdat: true },
        ComdatGroup { confirm: 6, members: &bad, sig_len: 1, shard: 15, comdat: true },
    ];
    let lost =
        |file, group, bytes| LostGroup { file: FileId::from_u32(file), group: ComdatGroupId::from_u32(group), bytes };
    let mut shards = vec![vec![]; NSHARDS];
    shards[0] = vec![lost(0, 0, 10), lost(2, 0, 15), lost(4, 0, 20), lost(5, 0, 30)];
    shards[15] = vec![lost(0, 1, 5), lost(0, 1, 6), lost(3, 1, COMDAT_BYTES_UNKNOWN), lost(4, 2, 5), lost(5, 1, 3)];
    let mut starts = [usize::MAX; NSHARDS];
    let mut check = |file, restart, expected| {
        let file = FileId::from_u32(file);
        let got = file_mask(&shards, file, &groups, 4, &mut starts, restart);
        assert_eq!(got, expected);
        if got.is_some() {
            for (shard, start) in shards.iter().zip(starts) {
                assert_eq!(start, shard.partition_point(|g| g.file <= file));
            }
        }
    };
    let both = || Some(vec![false, true, true, true]);
    check(2, true, Some((Some(vec![false, true, false, true]), Some(15))));
    check(3, false, Some((Some(vec![false, false, true, false]), None)));
    check(4, false, None);
    check(5, true, Some((both(), Some(33))));
    check(6, false, Some((None, Some(0))));
    check(0, true, Some((both(), Some(21))));
    check(1, false, Some((None, Some(0))));
    check(5, true, Some((both(), Some(33))));
}
