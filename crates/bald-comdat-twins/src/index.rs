use bald_input_types::{FileId, FileRef, InputSectionId, SectionId};
use bald_par::{Once, Par};
use hashbrown::HashTable;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

type Map = FxHashMap<InputSectionId, InputSectionId>;

/// The kept twin of each of a file's sections, by section index. Most
/// sections of an object with many inline functions are asked about several
/// times, so a table beats a map. One without a twin holds its own identity.
struct FileMap {
    twins: Box<[InputSectionId]>,
    found: usize,
}

/// The symbols defined in each COMDAT group member of a file, by section.
struct Definitions {
    /// One more than the index of a section's only symbol, zero without
    /// one, or `SEVERAL`.
    single: Box<[u32]>,
    several: FxHashMap<SectionId, Vec<u32>>,
}
const SEVERAL: u32 = u32::MAX;

// The parsed keyed hash supplies the table hash as well as signature identity.
// Retain the direct member slice so file-map construction needs no extra lookup.
#[derive(Clone, Copy)]
struct KeptGroup<'link> {
    confirm: u64,
    sig_len: u32,
    file: FileId,
    members: &'link [SectionId],
}

pub struct TwinIndex<'link> {
    files: Vec<FileRef<'link>>,
    /// Split by `table_of`.
    kept: Vec<HashTable<KeptGroup<'link>>>,
    dropped: Vec<Box<[bool]>>,
    maps: Vec<Once<FileMap>>,
    legacy: Once<Map>,
    definitions: Vec<Once<Definitions>>,
    has_linkonce: bool,
    lld: bool,
}

/// Fewer groups than this are indexed faster on one thread.
const PARALLEL: usize = 1 << 12;
/// Tables of a parallel build, a power of two.
const TABLES: usize = 64;

/// The table holding a group. A hash table spends the hash's lowest and
/// highest bits, so the choice takes others.
fn table_of(confirm: u64, tables: usize) -> usize {
    (confirm >> 32) as usize & (tables - 1)
}

/// Which of a file's sections the link discarded, and its groups with a
/// member a debug section may follow.
fn scan<'link>(
    fi: usize,
    object: FileRef<'link>,
    lld: bool,
    dropped: &impl Fn(usize, usize) -> bool,
    mut eligible: impl FnMut(KeptGroup<'link>),
) -> Box<[bool]> {
    let linkonce = object.section_features.has_linkonce();
    if object.comdat_groups.is_empty() && !linkonce {
        return Box::default();
    }
    let mut flags = vec![true; object.sections.len()];
    if linkonce {
        for (section, flag) in flags.iter_mut().enumerate() {
            *flag = dropped(fi, section);
        }
    }
    for group in object.comdat_groups {
        let mut found = false;
        for &member in group.members {
            let section = member.index();
            if let Some(flag) = flags.get_mut(section) {
                *flag = dropped(fi, section);
                found |= wanted(object, section, lld);
            }
        }
        if found {
            eligible(KeptGroup {
                confirm: group.confirm,
                sig_len: group.sig_len,
                file: FileId::from_usize_unchecked(fi),
                members: group.members,
            });
        }
    }
    flags.into_boxed_slice()
}

/// Look the members of longer groups up by name.
const MANY_MEMBERS: usize = 16;

/// Add a group unless an earlier file's copy is there.
fn keep<'link>(kept: &mut HashTable<KeptGroup<'link>>, group: KeptGroup<'link>) {
    kept.entry(
        group.confirm,
        |known| known.confirm == group.confirm && known.sig_len == group.sig_len,
        |known| known.confirm,
    )
    .or_insert(group);
}

impl<'link> TwinIndex<'link> {
    /// Index on this thread: for a caller that finds it needs the index
    /// inside a parallel job.
    pub fn new(files: &[FileRef<'link>], lld: bool, dropped: impl Fn(usize, usize) -> bool) -> Self {
        let mut kept = HashTable::new();
        let discarded = files
            .iter()
            .enumerate()
            .map(|(fi, &object)| scan(fi, object, lld, &dropped, |group| keep(&mut kept, group)))
            .collect();
        Self::assemble(files, lld, vec![kept], discarded)
    }

    /// The index `new` builds, on the pool: for a caller that knows ahead
    /// that jobs will ask for it.
    pub fn build(
        par: &Par,
        files: &[FileRef<'link>],
        lld: bool,
        dropped: impl Fn(usize, usize) -> bool + Sync,
    ) -> Self {
        let groups: usize = files.iter().map(|object| object.comdat_groups.len()).sum();
        if groups < PARALLEL || rayon::current_num_threads() == 1 {
            return Self::new(files, lld, dropped);
        }
        let runs = files.len().div_ceil(rayon::current_num_threads() * 4);
        type Run<'link> = (Vec<Box<[bool]>>, Vec<Vec<KeptGroup<'link>>>);
        let scanned: Vec<Run<'link>> = par
            .chunks(files, runs)
            .enumerate()
            .map(|(run, objects)| {
                let mut groups: Vec<_> = (0..TABLES).map(|_| Vec::new()).collect();
                let flags = objects
                    .iter()
                    .enumerate()
                    .map(|(at, &object)| {
                        scan(run * runs + at, object, lld, &dropped, |group| {
                            groups[table_of(group.confirm, TABLES)].push(group);
                        })
                    })
                    .collect();
                (flags, groups)
            })
            .collect();
        // Runs are in file order, so the first copy stays the kept one.
        let kept = par
            .into_iter(0..TABLES)
            .map(|table| {
                let mut kept = HashTable::new();
                for group in scanned.iter().flat_map(|(_, groups)| &groups[table]) {
                    keep(&mut kept, *group);
                }
                kept
            })
            .collect();
        let discarded = scanned.into_iter().flat_map(|(flags, _)| flags).collect();
        Self::assemble(files, lld, kept, discarded)
    }

    fn assemble(
        files: &[FileRef<'link>],
        lld: bool,
        kept: Vec<HashTable<KeptGroup<'link>>>,
        dropped: Vec<Box<[bool]>>,
    ) -> Self {
        Self {
            files: files.to_vec(),
            kept,
            dropped,
            maps: (0..files.len()).map(|_| Once::new()).collect(),
            legacy: Once::new(),
            definitions: (0..files.len()).map(|_| Once::new()).collect(),
            has_linkonce: files.iter().any(|object| object.section_features.has_linkonce()),
            lld,
        }
    }

    pub fn get(&self, section: &InputSectionId) -> Option<&InputSectionId> {
        let fi = section.file().index();
        let map = self.maps.get(fi)?.get_or_init(|| self.file_map(fi));
        map.twins.get(section.section().index()).filter(|twin| *twin != section).or_else(|| {
            self.has_linkonce
                .then(|| {
                    self.legacy.get_or_init(|| {
                        let mut map = Map::default();
                        super::legacy::extend(
                            &self.files,
                            &|object, section| wanted(object, section, self.lld),
                            &|file, section| self.is_dropped(file, section),
                            &mut map,
                        );
                        map
                    })
                })?
                .get(section)
        })
    }

    /// Which symbols COMDAT group members define. Only group members are
    /// asked about, so symbols elsewhere (the bulk of an object's local
    /// labels, which LoongArch keeps for relaxation and for its debug line
    /// tables) are not collected.
    fn definitions(&self, file: usize) -> &Definitions {
        self.definitions[file].get_or_init(|| {
            let object = self.files[file];
            const OUTSIDE: u32 = SEVERAL - 1;
            let mut single = vec![OUTSIDE; object.sections.len()].into_boxed_slice();
            for group in object.comdat_groups {
                for &section in group.members {
                    if let Some(slot) = single.get_mut(section.index()) {
                        *slot = 0;
                    }
                }
            }
            let mut several: FxHashMap<SectionId, Vec<u32>> = FxHashMap::default();
            for (index, symbol) in object.symbols.iter().enumerate() {
                if symbol.sym_type() == bald_elf_types::STT_SECTION {
                    continue;
                }
                let Some(section) = object.sym_real_section(index) else { continue };
                let index = index as u32;
                let slot = &mut single[section.index()];
                match *slot {
                    OUTSIDE => {}
                    0 => *slot = index + 1,
                    SEVERAL => several.entry(section).or_default().push(index),
                    first => {
                        several.insert(section, vec![first - 1, index]);
                        *slot = SEVERAL;
                    }
                }
            }
            Definitions { single, several }
        })
    }

    /// Whether two group members define the same symbols, as BFD compares
    /// them: by name, type, binding and visibility.
    fn same_symbols(&self, (af, a): (usize, SectionId), (bf, b): (usize, SectionId)) -> bool {
        let (ad, bd) = (self.definitions(af), self.definitions(bf));
        let (first, second) = (ad.single[a.index()], bd.single[b.index()]);
        if first != SEVERAL && second != SEVERAL {
            return match (first, second) {
                (0, 0) => true,
                (0, _) | (_, 0) => false,
                _ => self.same_symbol((af, first as usize - 1), (bf, second as usize - 1)),
            };
        }
        if first != second {
            return false;
        }
        let names = |file: usize, symbols: &[u32]| {
            let object = self.files[file];
            let mut names: Vec<_> = symbols
                .iter()
                .map(|&index| {
                    let symbol = &object.symbols[index as usize];
                    (object.sym_name(symbol), symbol.st_info, symbol.st_other)
                })
                .collect();
            names.sort_unstable();
            names
        };
        let (first, second) = (&ad.several[&a], &bd.several[&b]);
        first.len() == second.len() && names(af, first) == names(bf, second)
    }

    fn same_symbol(&self, (af, a): (usize, usize), (bf, b): (usize, usize)) -> bool {
        let (ao, bo) = (self.files[af], self.files[bf]);
        let (first, second) = (&ao.symbols[a], &bo.symbols[b]);
        if first.st_info != second.st_info || first.st_other != second.st_other {
            return false;
        }
        // The parsed keyed hash identifies a global's name without reading it.
        let global = |object: FileRef<'link>, index: usize| {
            index.checked_sub(object.first_global).and_then(|global| object.gsym_meta_all().get(global))
        };
        match (global(ao, a), global(bo, b)) {
            (Some(first), Some(second)) => first.c == second.c && first.len == second.len,
            _ => ao.sym_name(first) == bo.sym_name(second),
        }
    }

    fn is_dropped(&self, file: usize, section: usize) -> bool {
        self.dropped[file].get(section).is_none_or(|&flag| flag)
    }

    fn file_map(&self, fi: usize) -> FileMap {
        let object = self.files[fi];
        let own = |section| InputSectionId::from_usize_unchecked(fi, section);
        let mut twins: Box<[_]> = if object.comdat_groups.is_empty() {
            Box::default()
        } else {
            (0..object.sections.len()).map(own).collect()
        };
        let mut found = 0;
        for group in object.comdat_groups {
            let asked = |section: usize| self.is_dropped(fi, section) && wanted(object, section, self.lld);
            if !group.members.iter().any(|member| asked(member.index())) {
                continue;
            }
            let Some(kept) = self.kept[table_of(group.confirm, self.kept.len())]
                .find(group.confirm, |known| known.confirm == group.confirm && known.sig_len == group.sig_len)
            else {
                continue;
            };
            let kf = kept.file.index();
            if kf == fi {
                continue;
            }
            let survivor = self.files[kf];
            // By name, for a group of thousands of members.
            let mut named: FxHashMap<&[u8], Vec<SectionId>> = FxHashMap::default();
            let many = kept.members.len() > MANY_MEMBERS;
            if many {
                for &member in kept.members {
                    if let Some(section) = survivor.sections.get(member.index()) {
                        named.entry(survivor.section_name(section)).or_default().push(member);
                    }
                }
            }
            for &member in group.members {
                let section = member.index();
                if !asked(section) {
                    continue;
                }
                let name = object.section_name(&object.sections[section]);
                let size = object.section_geometry(section).0;
                let members = if many { named.get(name).map_or(&[][..], Vec::as_slice) } else { kept.members };
                if let Some(&twin) = members.iter().find(|candidate| {
                    let section = candidate.index();
                    section < survivor.sections.len()
                        && !self.is_dropped(kf, section)
                        && survivor.section_name(&survivor.sections[section]) == name
                        && survivor.section_geometry(section).0 == size
                        && (self.lld || self.same_symbols((fi, member), (kf, **candidate)))
                }) {
                    let slot = &mut twins[section];
                    found += usize::from(*slot == own(section));
                    *slot = InputSectionId::new(FileId::from_usize_unchecked(kf), twin);
                }
            }
        }
        FileMap { twins, found }
    }

    /// Entries materialized so far; reporting never triggers another scan.
    pub fn len(&self) -> usize {
        let normal: usize = self.maps.iter().filter_map(Once::get).map(|map| map.found).sum();
        normal
            + self.legacy.get().map_or(0, |legacy| {
                legacy
                    .keys()
                    .filter(|section| {
                        self.maps[section.file().index()]
                            .get()
                            .and_then(|map| map.twins.get(section.section().index()))
                            .is_none_or(|twin| twin == *section)
                    })
                    .count()
            })
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

fn wanted(object: FileRef<'_>, section: usize, lld: bool) -> bool {
    object.sections.get(section).is_some_and(|header| super::debug_twin_candidate(lld, header.sh_type, header.sh_flags))
}
