//! What first reached each section a collecting link kept, kept beside
//! the cache for the re-placing patch.
//!
//! A link that collects unused sections keeps one for a chain of
//! references from a root. A patch takes an unchanged object's section for
//! kept, and for a use of what it refers to, only while that holds: an
//! edit can take a link of the chain away, and two sections that refer to
//! each other keep neither. The collection notes what first marked each
//! section, so one chain from a root to each is on record: while no object
//! on it changes, the section is kept as it was.

pub mod archive;
pub mod input;
use bald_binary_read::endian::{ByteOrder, Le};
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"BALDRECH";
/// A chain noted as held; one more, as not.
const HELD: u8 = 1;
use bald_gc_edges::parent::{Parent, ParentWord};

#[derive(Copy, Clone, Eq, PartialEq, Hash)]
struct CacheOwner(u32);
impl CacheOwner {
    // New objects and synthetic files have no entry in the original
    // symbol table. They must never share an owner or a rescue route.
    fn recorded(word: u32) -> Option<Self> {
        (word != u32::MAX).then_some(Self(word))
    }
}
#[derive(Copy, Clone)]
struct FileSlot(usize);
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FlatSection(u32);
struct SectionInFile(usize);
/// The next section of a chain, or whether a root ends it.
enum Step {
    To(FlatSection),
    Ends(bool),
}

/// Whether the object of an owner changes.
type Changed<'a> = &'a dyn Fn(u32) -> bool;
/// Whether a section (by its object's owner and index) is kept all the same.
type Rescued<'a> = &'a dyn Fn(u32, usize) -> bool;

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".elf-reach")
}

/// Leave the record of the link that records `generation` beside `cache`:
/// each file's first `.symtab` entry of its local symbols (`u32::MAX` for
/// a file that has none), which tells it to a patch, the index of each
/// file's first section among `parents` (and their count), and what first
/// marked each section.
pub fn write(cache: &Path, generation: [u8; 16], owners: &[u32], base: &[u32], parents: &[ParentWord]) {
    use std::io::Write as _;
    let path = path(cache);
    let mut head = Vec::with_capacity(32 + (owners.len() + base.len()) * 4);
    head.extend_from_slice(MAGIC);
    head.extend_from_slice(&generation);
    head.extend_from_slice(&(owners.len() as u64).to_le_bytes());
    for word in owners.iter().chain(base) {
        head.extend_from_slice(&word.to_le_bytes());
    }
    // A large link has millions of sections: their words are written as
    // they are in memory, which is how a little-endian host has them.
    let temporary = bald_input_cache_io::side_file(&path, ".tmp");
    let mut check = bald_input_cache_check::BlobCheck::default();
    check.write(&head);
    check.write(bytemuck::cast_slice(parents));
    let written = || {
        bald_atomic_write::replace_named(&path, &temporary, bald_input_cache_io::create_regular, |file| {
            file.write_all(&head)?;
            file.write_all(bytemuck::cast_slice(parents))?;
            file.write_all(&check.finish().to_le_bytes())
        })
    };
    if base.len() != owners.len() + 1 || cfg!(target_endian = "big") || written().is_err() {
        let _ = std::fs::remove_file(&path);
    }
}

/// One full link's record, mapped: a large link has millions of sections,
/// of which a patch asks about a few.
pub struct Reach {
    map: memmap2::Mmap,
    files: usize,
    /// The first file of each owner: a patch asks of thousands of sections.
    by_owner: std::collections::HashMap<CacheOwner, FileSlot>,
}

impl Reach {
    /// The record of the full link whose cache has `generation`, if it
    /// left one.
    pub fn read(cache: &Path, generation: &[u8; 16]) -> Option<Self> {
        let file = bald_input_cache_io::open_regular::<false>(&path(cache)).ok()?;
        // SAFETY: a link replaces the record by renaming a new file over
        // it, so the bytes mapped here stay those of the file opened.
        let map = unsafe { memmap2::Mmap::map(&file) }.ok()?;
        let files = usize::try_from(Le::read::<u64>(&map, 24)?).ok()?;
        let (record, check) = map.split_last_chunk::<4>()?;
        // A chain read wrong would keep a section nothing refers to, or drop one.
        let sound = map.get(..8)? == MAGIC
            && map.get(8..24)? == generation
            && map.len() % 4 == 0
            && bald_input_cache_check::blob_check(record).to_le_bytes() == *check;
        let mut reach = (sound && map.len() >= 40usize.checked_add(files.checked_mul(8)?)?).then_some(Self {
            map,
            files,
            by_owner: std::collections::HashMap::new(),
        })?;
        for file in (0..files).rev() {
            let file = FileSlot(file);
            if let Some(owner) = CacheOwner::recorded(reach.word(file.0)?) {
                reach.by_owner.insert(owner, file);
            }
        }
        Some(reach)
    }

    fn word(&self, index: usize) -> Option<u32> {
        let at = 32usize.checked_add(index.checked_mul(4)?)?;
        Le::read::<u32>(&self.map, at)
    }

    fn owner(&self, file: FileSlot) -> Option<CacheOwner> {
        (file.0 < self.files).then(|| self.word(file.0))?.and_then(CacheOwner::recorded)
    }
    fn base(&self, file: FileSlot) -> Option<FlatSection> {
        self.word(self.files + file.0).filter(|_| file.0 <= self.files).map(FlatSection)
    }
    fn parent(&self, section: FlatSection) -> Option<Parent> {
        Some(ParentWord::from_raw(self.word((self.files * 2 + 1).checked_add(section.0 as usize)?)?).decode())
    }
    /// The file whose sections start at or before `section`, the last of
    /// those.
    fn file_of(&self, section: FlatSection) -> Option<FileSlot> {
        let (mut low, mut high) = (0, self.files);
        while low < high {
            let middle = (low + high) / 2;
            if self.base(FileSlot(middle + 1))? <= section { low = middle + 1 } else { high = middle }
        }
        (low < self.files).then_some(FileSlot(low))
    }

    /// Whether the chain on record for section `section` of the object
    /// whose local symbols start at `.symtab` entry `owner` reaches a root
    /// through no object `changed` holds of (by that entry too), the
    /// section's own aside.
    pub fn holds(&self, owner: u32, section: usize, changed: &dyn Fn(u32) -> bool) -> bool {
        let start = CacheOwner::recorded(owner).and_then(|owner| self.start(owner, SectionInFile(section)));
        start.is_some_and(|at| self.follow(at, changed, &[], &mut Vec::new()))
    }

    /// Whether the full link kept the section, for whatever reason.
    pub fn kept(&self, owner: u32, section: usize) -> bool {
        let start = CacheOwner::recorded(owner).and_then(|owner| self.start(owner, SectionInFile(section)));
        start.is_none_or(|at| !matches!(self.parent(at), Some(Parent::Unknown)))
    }

    #[cfg(test)]
    /// [`Self::holds`], asked of many sections for the same `changed`:
    /// `noted` keeps what each section on a chain came to, and a chain that
    /// meets one already asked of stops there. An edit asks of thousands
    /// of sections whose chains are long and mostly shared.
    fn holds_noting(&self, owner: u32, section: usize, changed: &dyn Fn(u32) -> bool, noted: &mut Vec<u8>) -> bool {
        self.holds_rescued(owner, section, (changed, &|_, _| false), noted)
    }

    /// [`Self::holds_noting`], with a chain that comes to an object that
    /// changes, or to a section kept for a reason not on record, held all
    /// the same where `rescued` holds of the section it came to there (by
    /// its object's owner and its index in it): what the changed objects
    /// refer to now keeps it.
    pub fn holds_rescued(
        &self,
        owner: u32,
        section: usize,
        (changed, rescued): (Changed<'_>, Rescued<'_>),
        noted: &mut Vec<u8>,
    ) -> bool {
        let Some(owner) = CacheOwner::recorded(owner) else { return false };
        if noted.is_empty() {
            noted.resize(self.map.len() / 4, 0);
        }
        // A section the record does not have, as one kept for a reason not
        // on record.
        let Some(at) = self.start(owner, SectionInFile(section)) else {
            return rescued(owner.0, section);
        };
        let mut chain = Vec::new();
        let held = self.follow(at, changed, noted, &mut chain);
        self.settle(chain, held, rescued, noted)
    }
}

impl Reach {
    /// The owner of the object that has section `at`, and its index in it.
    fn place(&self, at: FlatSection) -> Option<(CacheOwner, SectionInFile)> {
        let file = self.file_of(at)?;
        Some((self.owner(file)?, SectionInFile(at.0.checked_sub(self.base(file)?.0)? as usize)))
    }

    /// What marked section `at`, unless an object that changes did.
    fn step(&self, at: FlatSection, changed: Changed<'_>) -> Step {
        let unchanged = |file: FileSlot| self.owner(file).is_some_and(|owner| !changed(owner.0));
        match self.parent(at) {
            Some(Parent::Root) => Step::Ends(true),
            Some(Parent::File(file)) => Step::Ends(unchanged(FileSlot(file))),
            Some(Parent::Section(parent)) if self.file_of(FlatSection(parent)).is_some_and(unchanged) => {
                Step::To(FlatSection(parent))
            }
            // Kept for a reason not on record, or through an object that
            // changes: what the changed objects refer to now may hold it.
            Some(Parent::Unknown | Parent::Section(_)) | None => Step::Ends(false),
        }
    }

    /// Section `section` of the object of `owner`, if the record has it.
    fn start(&self, owner: CacheOwner, section: SectionInFile) -> Option<FlatSection> {
        let file = *self.by_owner.get(&owner)?;
        let (first, next) = (self.base(file)?, self.base(FileSlot(file.0 + 1))?);
        first.0.checked_add(u32::try_from(section.0).ok()?).map(FlatSection).filter(|&at| at < next)
    }

    /// Whether the chain of section `at` comes to a root, or to a section `noted` as held. Lists in `chain` the
    /// sections before that.
    fn follow(&self, mut at: FlatSection, changed: Changed<'_>, noted: &[u8], chain: &mut Vec<FlatSection>) -> bool {
        // Each step is to a section marked earlier: a chain ends.
        for _ in 0..=self.map.len() / 4 {
            let known = noted.get(at.0 as usize).copied().unwrap_or(0);
            if known != 0 {
                return known == HELD;
            }
            chain.push(at);
            match self.step(at, changed) {
                Step::Ends(held) => return held,
                Step::To(parent) => at = parent,
            }
        }
        false
    }

    /// Whether the first section of `chain` is kept, if the chain is `held`. A new root may enter anywhere along it.
    /// Propagate that towards the user only, never back into the lost ancestors.
    fn settle(&self, mut chain: Vec<FlatSection>, mut held: bool, rescued: Rescued<'_>, noted: &mut [u8]) -> bool {
        while let Some(at) = chain.pop() {
            if !held && let Some((owner, section)) = self.place(at) {
                held = rescued(owner.0, section.0);
            }
            if let Some(known) = noted.get_mut(at.0 as usize) {
                *known = if held { HELD } else { HELD + 1 };
            }
        }
        held
    }
}

#[cfg(test)]
mod tests {
    use super::{ParentWord, Reach, write};

    #[test]
    fn synthetic_owners_never_join_rescue_chains() {
        let directory = tempfile::tempdir().unwrap();
        let cache = directory.path().join("out.bald-cache");
        let owners = [u32::MAX, 0, u32::MAX, u32::MAX - 1];
        write(&cache, [1; 16], &owners, &[0, 1, 2, 3, 4], &[ParentWord::from_raw(1); 4]);
        let reach = Reach::read(&cache, &[1; 16]).unwrap();
        assert_eq!(reach.by_owner.len(), 2);
        let mut noted = Vec::new();
        assert!(!reach.holds_rescued(u32::MAX, 0, (&|_| false, &|_, _| true), &mut noted));
        assert_eq!(noted.capacity(), 0);
        assert!(reach.holds(0, 0, &|_| false));
        assert!(reach.holds(u32::MAX - 1, 0, &|_| false));
    }

    #[test]
    fn chains_hold_while_no_object_on_them_changes() {
        let directory = tempfile::tempdir().unwrap();
        let cache = directory.path().join("out.bald-cache");
        assert!(Reach::read(&cache, &[1; 16]).is_none());
        // Three files of two sections each: the first's are roots, the
        // second's hang off them, and the third's two keep each other.
        let parents = [1, 0, 2, 4, 7, 6, 0x8000_0001].map(ParentWord::from_raw);
        write(&cache, [1; 16], &[1, 9, 20, u32::MAX], &[0, 2, 4, 6, 7], &parents);
        let reach = Reach::read(&cache, &[1; 16]).unwrap();
        assert!(Reach::read(&cache, &[2; 16]).is_none());
        let whole = std::fs::read(super::path(&cache)).unwrap();
        for at in 0..whole.len() {
            let mut damaged = whole.clone();
            damaged[at] ^= 4;
            // `reach` maps the file: replace it by another one.
            std::fs::remove_file(super::path(&cache)).unwrap();
            std::fs::write(super::path(&cache), &damaged).unwrap();
            assert!(Reach::read(&cache, &[1; 16]).is_none(), "byte {at}");
        }
        let none = |_: u32| false;
        assert!(reach.holds(1, 0, &none) && !reach.holds(1, 1, &none) && !reach.holds(1, 2, &none));
        assert!(reach.holds(9, 0, &none) && reach.holds(9, 1, &none));
        assert!(!reach.holds(9, 1, &|owner| owner == 1) && reach.holds(9, 0, &|owner| owner == 9));
        assert!(!reach.holds(20, 0, &none) && !reach.holds(20, 1, &none));
        assert!(!reach.holds(u32::MAX, 0, &none) && !reach.holds(7, 0, &none));
        // Asked of every section with what the others came to kept, in
        // either order, a chain comes to what it does asked alone.
        for changed in [None, Some(1), Some(9), Some(20)] {
            let changed = |owner: u32| Some(owner) == changed;
            for backwards in [false, true] {
                let mut noted = Vec::new();
                let mut asked: Vec<(u32, usize)> = [1, 9, 20].into_iter().flat_map(|o| [(o, 0), (o, 1)]).collect();
                if backwards {
                    asked.reverse();
                }
                for (owner, section) in asked {
                    let alone = reach.holds(owner, section, &changed);
                    assert_eq!(reach.holds_noting(owner, section, &changed, &mut noted), alone, "{owner} {section}");
                }
            }
        }
    }
}
