// One or two side outputs classified as drifted. Stat, artifact reads and
// parsed CodeView/PDB associations are independent symbolic observations.
#[derive(Clone, Copy)]
struct Identity {
    inode: u64,
    device: u64,
    size: u64,
    mtime_ns: u64,
}

struct Loaded {
    out_ino: u64,
    out_dev: u64,
    out_size: u64,
    out_mtime_ns: u64,
}

struct Cache(Option<Loaded>);
impl Cache {
    fn loaded(&self) -> Option<&Loaded> {
        self.0.as_ref()
    }
}

#[derive(Clone, Copy)]
struct Path {
    name: u8,
    stat: Option<Identity>,
    association: Option<(u128, u32)>,
    contents: Option<u32>,
}
impl PartialEq for Path {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}

struct Options {
    pdb: Option<Path>,
}
struct Request {
    image: Path,
    options: Options,
}
impl Request {
    fn output(&self) -> &Path {
        &self.image
    }
}

mod bald_output_stat {
    use super::{Identity, Path};
    pub(super) struct Stat {
        pub(super) identity: Identity,
    }
    pub(super) fn stat_output(path: &Path) -> Option<Stat> {
        Some(Stat { identity: path.stat? })
    }
}

fn pdb_names_image(image: &Path, pdb: &Path) -> bool {
    image.association.is_some() && image.association == pdb.association
}

mod std {
    pub(super) mod fs {
        pub(crate) fn read(path: &super::super::Path) -> Result<u32, ()> {
            path.contents.ok_or(())
        }
    }
}

struct Artifact(Option<u32>);
impl Artifact {
    fn bytes(&self) -> Option<u32> {
        self.0
    }
}

fn admit(
    cache: &Cache,
    request: &Request,
    sealed: bool,
    maps: [(Path, Artifact); 2],
    drifted: Vec<Path>,
) -> Option<()> {
    let dated = include!("../../src/dated.rs");
    include!("../../src/drifted.rs");
    Some(())
}

#[kani::proof]
#[kani::unwind(3)]
fn a_drifted_pdb_needs_bytes_or_a_joint_redate() {
    let saved = Loaded { out_ino: kani::any(), out_dev: kani::any(), out_size: kani::any(), out_mtime_ns: kani::any() };
    let now = Identity { inode: kani::any(), device: kani::any(), size: kani::any(), mtime_ns: kani::any() };
    let same_file = now.inode == saved.out_ino && now.device == saved.out_dev && now.size == saved.out_size;
    let changed = now.mtime_ns != saved.out_mtime_ns;
    let side_time: u64 = kani::any();
    let cache = Cache(kani::any::<bool>().then_some(saved));
    let image = Path { name: 0, stat: kani::any::<bool>().then_some(now), association: kani::any(), contents: None };
    let side = Path {
        name: 1,
        stat: kani::any::<bool>().then_some(Identity { mtime_ns: side_time, ..now }),
        association: kani::any(),
        contents: kani::any(),
    };
    let is_pdb: bool = kani::any();
    let request = Request { image, options: Options { pdb: is_pdb.then_some(side) } };
    let (sealed, kept): (bool, Option<u32>) = kani::any();
    // A different side file can share both the timestamp and association.
    // Only the requested PDB can use that evidence instead of sealed bytes.
    let other = Path { name: 2, contents: kani::any(), ..side };
    let extra: Option<u32> = kani::any();
    let maps = [(other, Artifact(extra)), (side, Artifact(kept))];
    let two: bool = kani::any();
    let mut drifted = Vec::with_capacity(2);
    drifted.push(side);
    if two {
        drifted.push(other);
    }
    let accepted = admit(&cache, &request, sealed, maps, drifted).is_some();
    let bytes_match = sealed && kept.is_some() && kept == side.contents;
    let paired = match (image.association, side.association) {
        (Some((guid, age)), Some((other_guid, other_age))) => guid == other_guid && age == other_age,
        _ => false,
    };
    let stats = cache.0.is_some() && image.stat.is_some() && side.stat.is_some();
    let joint = stats && same_file && changed && now.mtime_ns == side_time;
    let first = bytes_match || (is_pdb && paired && joint);
    let second = sealed && extra.is_some() && extra == other.contents;
    let expected = first && (!two || second);
    assert!(accepted == expected);
    kani::cover!(two && first && !second, "invalid second artifact vetoes the first");
    kani::cover!(two && accepted && !bytes_match, "jointly redated PDB and matching side file");
    kani::cover!(bytes_match && !joint, "sealed bytes still suffice");
    kani::cover!(accepted && !bytes_match, "matching GUID and age after joint re-date");
    kani::cover!(!accepted && joint && is_pdb && !paired, "matching dates but wrong association");
    let named = stats && same_file && is_pdb && paired && !bytes_match;
    kani::cover!(named && !changed, "unchanged image time cannot authorize drift");
    kani::cover!(named && changed && now.mtime_ns != side_time, "PDB dated differently from the image");
    kani::cover!(!accepted && joint && paired && !is_pdb, "non-PDB artifact needs bytes");
}
