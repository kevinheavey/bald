use super::Target;
use std::cell::Cell;

// Stand in for filesystem access with four distinct path IDs and the
// presence and target of each file. Record every lookup in order.
mod bald_par {
    pub struct Par;
}
struct Path;
impl Path {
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
struct InputContext<'a> {
    lld: bool,
    present: [bool; 4],
    found: &'a [Option<Target>; 4],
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
}
impl LibrarySearch<'_> {
    fn all_dirs(&self, _: &InputContext<'_>) -> impl Iterator<Item = &PathBuf> {
        self.dirs.iter()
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
#[kani::unwind(5)]
fn script_input_stops_at_first_compatible_path() {
    let lld = kani::any();
    let present = kani::any::<[bool; 4]>();
    let wanted = kani::any::<Option<u32>>();
    let ids = kani::any::<[Option<u32>; 4]>();
    let identity = |id: u32| Target(id.to_le_bytes());
    let found = ids.map(|id| id.map(identity));
    let context = InputContext { lld, present, found: &found, calls: Cell::new(0) };
    let libraries = LibrarySearch { target: wanted.map(identity), dirs: &[PathBuf(2), PathBuf(3)] };
    let (path, searched) = libraries.search_script_input(&bald_par::Par, &context, &Path, PathBuf(0), PathBuf(1));

    // Independent oracle on packed identities. Lowest acceptable slot
    // wins, and exhaustion falls back to the direct name at slot 1.
    let wrong = |i: usize| ids[i].is_some() && wanted.is_some() && ids[i] != wanted;
    let mut first = 4;
    for i in (0..4).rev() {
        if present[i] && (lld || !wrong(i)) {
            first = i;
        }
    }
    let expected = if first == 4 { 1 } else { first };
    assert!(path.0 == expected);
    assert_eq!(searched, first >= 2);
    assert_eq!(context.calls.get(), (first + 1).min(4));
    kani::cover!(!lld && present[0] && wrong(0) && first == 2 && ids[2] == wanted, "skip local file for -L");
    kani::cover!(!lld && present[2] && wrong(2) && first == 3 && ids[3] == wanted, "continue to second directory");
    kani::cover!(lld && first == 0 && wrong(0), "LLD keeps first existing path");
    kani::cover!(!lld && first == 1 && wanted.is_some() && ids[1].is_none(), "unknown format stays eligible");
    kani::cover!(!lld && first == 4 && present[3], "even the last file is incompatible");
}
