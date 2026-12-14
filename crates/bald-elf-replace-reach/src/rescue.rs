use super::{CacheOwner, Changed, FileSlot, FlatSection, HELD, Parent, Rescued, SectionInFile};

// Three files with one section each, reached in order from a fourth
// file. Project the disk indexes, retaining the walk and its memo writes.
struct Directory;
impl Directory {
    fn get(&self, owner: &CacheOwner) -> Option<&FileSlot> {
        match owner.0 {
            0 => Some(&FileSlot(0)),
            1 => Some(&FileSlot(1)),
            2 => Some(&FileSlot(2)),
            _ => None,
        }
    }
}
struct Reach {
    by_owner: Directory,
    map: [u8; 12],
}
impl Reach {
    fn file_of(&self, section: FlatSection) -> Option<FileSlot> {
        (section.0 < 3).then_some(FileSlot(section.0 as usize))
    }
    fn base(&self, file: FileSlot) -> Option<FlatSection> {
        (file.0 <= 3).then_some(FlatSection(file.0 as u32))
    }
    fn owner(&self, file: FileSlot) -> Option<CacheOwner> {
        (file.0 <= 3).then_some(CacheOwner(file.0 as u32))
    }
    fn parent(&self, at: FlatSection) -> Option<Parent> {
        Some(if at.0 == 0 { Parent::File(3) } else { Parent::Section(at.0 - 1) })
    }
}
include!("walk.rs");

#[kani::proof]
#[kani::unwind(6)]
fn rescued_sections_hold_descendants_but_not_ancestors() {
    let reach = Reach { by_owner: Directory, map: [0; 12] };
    let root_changed: bool = kani::any();
    let roots: [bool; 3] = kani::any();
    let root = !root_changed || roots[0];
    let middle = root || roots[1];
    let leaf = middle || roots[2];
    let mut noted = vec![0; 3];
    let changed = |owner| owner == 3 && root_changed;
    let rescued = |owner: u32, section| section == 0 && roots[owner as usize];
    // A prior query can populate the memo before the dependent section is visited.
    let warm: bool = kani::any();
    if warm {
        let prior = reach.walk(CacheOwner(1), SectionInFile(0), (&changed, Some(&rescued)), Some(&mut noted));
        assert!(prior == middle);
    }
    let held = reach.walk(CacheOwner(2), SectionInFile(0), (&changed, Some(&rescued)), Some(&mut noted));
    assert!(held == leaf);
    let note = |value| if value { HELD } else { HELD + 1 };
    assert!(noted[0] == note(root));
    assert!(noted[1] == note(middle));
    assert!(noted[2] == note(leaf));
    kani::cover!(warm && !root && middle && !roots[2] && held, "leaf inherits a cached rescue");
    kani::cover!(root_changed && !root && middle && !roots[2], "rescue in middle only");
    kani::cover!(!middle && leaf, "leaf only");
    kani::cover!(!leaf, "lost chain");
    kani::cover!(!root_changed && !roots[0] && !roots[1] && !roots[2], "original chain");
}
