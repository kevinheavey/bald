// The side proof may be unavailable, or reject a changed PDB ctime
// before the later destination check sees an additional hard link.
use std::cell::Cell;

struct Path {
    links: Option<u64>,
    queried: Cell<bool>,
}

struct Metadata(u64);
impl Metadata {
    fn nlink(&self) -> u64 {
        self.0
    }
}
impl Path {
    fn metadata(&self) -> Result<Metadata, ()> {
        assert!(!self.queried.replace(true));
        self.links.map(Metadata).ok_or(())
    }
}

struct Request<'a> {
    image: &'a Path,
    options: Options<'a>,
    ctime: u64,
}
struct Options<'a> {
    pdb: Option<&'a Path>,
}
impl Request<'_> {
    fn output(&self) -> &Path {
        self.image
    }
}

// Model one requested side output. Opening the file, stat and the
// subsequent read may fail independently. Its length can change between
// stat and read. The real bounded reader decides whether to accept it.
struct Cache {
    opened: bool,
    reported: Option<u64>,
    read_len: Option<usize>,
    saved: u64,
}
impl Cache {
    fn read(&self) -> &Self {
        self
    }
}
mod bounded {
    use super::Cache as Path;
    use super::Cache;

    pub struct Vec<T>(usize, std::marker::PhantomData<T>);
    impl<T> Vec<T> {
        fn new() -> Self {
            Self(0, std::marker::PhantomData)
        }
        fn len(&self) -> usize {
            self.0
        }
    }
    struct Metadata(u64);
    impl Metadata {
        fn len(&self) -> u64 {
            self.0
        }
    }
    struct File(Option<usize>);
    impl File {
        fn read_to_end(self, bytes: &mut Vec<u8>) -> Result<usize, ()> {
            bytes.0 = self.0.ok_or(())?;
            Ok(bytes.0)
        }
    }
    impl Cache {
        fn metadata(&self) -> Result<Metadata, ()> {
            self.reported.map(Metadata).ok_or(())
        }
        fn take(&self, limit: u64) -> File {
            File(self.read_len.map(|n| n.min(limit as usize)))
        }
    }
    mod bald_input_cache_io {
        pub fn open_regular<const WRITE: bool>(path: &super::Cache) -> Result<&super::Cache, ()> {
            assert!(!WRITE);
            path.opened.then_some(path).ok_or(())
        }
    }
    include!("../../bald-output-side/src/read_bounded.rs");
}
struct Proof;
impl Proof {
    fn read(_: (), cache: &Cache, request: &Request<'_>) -> Option<Self> {
        bounded::read_bounded::<{ 1 << 20 }>(cache)?;
        // Abstract the decoded record to the stored PDB change time.
        (request.options.pdb.is_none() || request.ctime == cache.saved).then_some(Self)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Reason {
    HardLinks,
    NoProof,
}

fn attempt(cache: &Cache, request: &Request<'_>, stats: bool, diagnostic: &Cell<Option<Reason>>) -> Option<Proof> {
    macro_rules! eprintln {
        ("bald: fast relink declined: the output or PDB has other hard links") => {
            assert!(diagnostic.replace(Some(Reason::HardLinks)).is_none())
        };
        ("bald: fast relink declined: PE side outputs changed or proof unavailable") => {
            assert!(diagnostic.replace(Some(Reason::NoProof)).is_none())
        };
    }
    let par = ();
    let proof = include!("side_proof.rs");
    Some(proof)
}

#[kani::proof]
#[kani::unwind(4)]
fn changed_pdb_ctime_cannot_hide_an_extra_link() {
    let path = || Path { links: kani::any(), queried: Cell::new(false) };
    let image = path();
    let pdb = path();
    let stats: bool = kani::any();
    let has_pdb: bool = kani::any();
    let request = Request { image: &image, options: Options { pdb: has_pdb.then_some(&pdb) }, ctime: kani::any() };
    let cache = Cache { opened: kani::any(), reported: kani::any(), read_len: kani::any(), saved: kani::any() };
    let diagnostic = Cell::new(None);
    let proof = attempt(&cache, &request, stats, &diagnostic);

    let admitted = cache.opened && matches!(cache.reported, Some(0..=1_048_576));
    let readable = admitted && matches!(cache.read_len, Some(0..=1_048_576));
    let changed = readable && has_pdb && cache.saved != request.ctime;
    let declined = changed || !readable;
    let shared_image = image.links.unwrap_or(0) >= 2;
    let shared_pdb = has_pdb && pdb.links.unwrap_or(0) >= 2;
    let reason = if shared_image || shared_pdb { Reason::HardLinks } else { Reason::NoProof };
    let report = stats && declined;
    assert!(proof.is_none() == declined);
    assert!(diagnostic.get() == report.then_some(reason));
    assert!(image.queried.get() == report);
    assert!(pdb.queried.get() == (report && has_pdb && !shared_image));
    kani::cover!(report && !cache.opened && !shared_image && shared_pdb, "missing proof with PDB hard link");
    kani::cover!(report && admitted && cache.read_len.is_none() && !shared_image && !shared_pdb, "failed read");
    kani::cover!(report && admitted && cache.read_len == Some(1_048_577) && shared_image, "grew past limit");
    kani::cover!(!declined && cache.read_len == Some(1_048_576), "exactly at read limit");
    kani::cover!(stats && changed && !shared_image && shared_pdb, "new PDB link invalidated the proof");
    kani::cover!(stats && changed && !shared_image && !shared_pdb, "other change to the PDB");
    kani::cover!(report && shared_image, "image hard link");
    kani::cover!(!stats && changed && shared_pdb, "statistics disabled");
    kani::cover!(stats && !declined, "successful proof bypasses fallback");
}
