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

struct Cache {
    saved: Option<u64>,
}
impl Cache {
    fn read(&self) -> Option<u64> {
        self.saved
    }
}
struct Proof;
impl Proof {
    fn read(_: (), saved: Option<u64>, request: &Request<'_>) -> Option<Self> {
        let old = saved?;
        (request.options.pdb.is_none() || request.ctime == old).then_some(Self)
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
    let cache = Cache { saved: kani::any() };
    let diagnostic = Cell::new(None);
    let proof = attempt(&cache, &request, stats, &diagnostic);

    let changed = has_pdb && cache.saved.is_some_and(|saved| saved != request.ctime);
    let declined = changed || cache.saved.is_none();
    let shared_image = image.links.unwrap_or(0) >= 2;
    let shared_pdb = has_pdb && pdb.links.unwrap_or(0) >= 2;
    let reason = if shared_image || shared_pdb { Reason::HardLinks } else { Reason::NoProof };
    let report = stats && declined;
    assert!(proof.is_none() == declined);
    assert!(diagnostic.get() == report.then_some(reason));
    assert!(image.queried.get() == report);
    assert!(pdb.queried.get() == (report && has_pdb && !shared_image));
    kani::cover!(stats && changed && !shared_image && shared_pdb, "new PDB link invalidated the proof");
    kani::cover!(stats && changed && !shared_image && !shared_pdb, "other change to the PDB");
    kani::cover!(report && shared_image, "image hard link");
    kani::cover!(!stats && changed && shared_pdb, "statistics disabled");
    kani::cover!(stats && !declined, "successful proof bypasses fallback");
}
