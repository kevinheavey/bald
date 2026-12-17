use super::Target;
use std::cell::Cell;

// Stand in for filesystem access with six distinct path IDs and the
// presence and target of each file. Record every lookup in order.
mod bald_par {
    pub struct Par;
}
struct Path;
impl Path {
    fn as_os_str(&self) -> &Self {
        self
    }
    fn display(&self) -> u8 {
        0
    }
}
#[derive(Clone)]
struct PathBuf(usize);
impl PathBuf {
    fn join(&self, _: &Path) -> Self {
        self.clone()
    }
}
// Both directory joins produce the path ID of that directory's candidate.
fn gnu_candidate_path(dir: &PathBuf, _: &Path) -> PathBuf {
    dir.clone()
}
struct InputContext<'a> {
    lld: bool,
    present: [bool; 6],
    found: &'a [Option<Target>; 6],
    calls: Cell<usize>,
}
impl InputContext<'_> {
    fn lld(&self) -> bool {
        self.lld
    }
}
fn probe(context: &InputContext<'_>, path: PathBuf) -> Result<PathBuf, PathBuf> {
    assert_eq!(path.0, context.calls.get());
    context.calls.set(path.0 + 1);
    if context.present[path.0] { Ok(path) } else { Err(path) }
}
struct LibrarySearch<'a> {
    target: Option<Target>,
    dirs: &'a [PathBuf],
    defaults: Option<&'a LibrarySearch<'a>>,
}
impl LibrarySearch<'_> {
    fn defaults(&self, _: &InputContext<'_>) -> Option<&LibrarySearch<'_>> {
        self.defaults
    }
    fn probe_compatible_for(
        &self,
        _: &bald_par::Par,
        context: &InputContext<'_>,
        path: PathBuf,
        _: std::fmt::Arguments<'_>,
    ) -> Result<PathBuf, PathBuf> {
        let path = probe(context, path)?;
        if self.target.is_none_or(|target| matches_target(target, context.found[path.0])) {
            Ok(path)
        } else {
            Err(path)
        }
    }
}
include!("script.rs");

#[kani::proof]
#[kani::unwind(7)]
fn script_input_stops_at_first_compatible_path() {
    let lld = kani::any();
    let present = kani::any::<[bool; 6]>();
    let wanted = kani::any::<Option<u32>>();
    let ids = kani::any::<[Option<u32>; 6]>();
    let identity = |id: u32| Target(id.to_le_bytes());
    let found = ids.map(|id| id.map(identity));
    let context = InputContext { lld, present, found: &found, calls: Cell::new(0) };
    // Split the candidate tail between explicit paths and the lazily
    // obtained defaults. Either source can be empty.
    let dirs = [PathBuf(2), PathBuf(3), PathBuf(4), PathBuf(5)];
    let n = usize::from(kani::any::<u8>() % 5);
    let split = usize::from(kani::any::<u8>() % 5);
    kani::assume(split <= n);
    let target = wanted.map(identity);
    let defaults = LibrarySearch { target, dirs: &dirs[split..n], defaults: None };
    let libraries = LibrarySearch { target, dirs: &dirs[..split], defaults: (split < n).then_some(&defaults) };
    let (path, searched) = libraries.search_script_input(&bald_par::Par, &context, &Path, PathBuf(0), PathBuf(1));

    // Independent oracle on packed identities. Lowest acceptable slot
    // wins, and exhaustion falls back to the direct name at slot 1.
    let wrong = |i: usize| ids[i].is_some() && wanted.is_some() && ids[i] != wanted;
    let count = n + 2;
    let mut first = count;
    for i in (0..count).rev() {
        if present[i] && (lld || !wrong(i)) {
            first = i;
        }
    }
    let expected = if first == count { 1 } else { first };
    assert!(path.0 == expected);
    assert_eq!(searched, first >= 2);
    assert_eq!(context.calls.get(), (first + 1).min(count));
    kani::cover!(
        !lld && split > 0 && present[0] && wrong(0) && first == 2 && ids[2] == wanted,
        "skip local file for -L"
    );
    kani::cover!(
        !lld && split == 1 && n > 1 && present[2] && wrong(2) && first == 3 && ids[3] == wanted,
        "continue to second directory"
    );
    kani::cover!(lld && first == 0 && wrong(0), "LLD keeps first existing path");
    kani::cover!(!lld && first == 1 && wanted.is_some() && ids[1].is_none(), "unknown format stays eligible");
    kani::cover!(!lld && n == 4 && first == count && present[5], "even the last file is incompatible");
}
