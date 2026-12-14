use super::{
    ALIGN_2, ALIGN_4, ALIGN_8, DATA, IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_SYM_CLASS_EXTERNAL,
};
use bald_coff_types::IMAGE_FILE_MACHINE_I386;

type Result<T> = std::result::Result<T, ()>;

// Project complete COFF records to a member kind and the sole external.
// Names identify disjoint DLLs by an arbitrary byte, plus a tag for
// head or tail. The historically shared name uses a third tag.
type Member = ((u8, u8), (u8, u8));

struct Section {
    name: &'static [u8; 8],
    data: &'static [u8],
    relocations: Vec<()>,
    characteristics: u32,
}

fn object(machine: u16, sections: &[Section], symbols: &[(&(u8, u8), i16, u8)]) -> Result<(u8, u8)> {
    let (external, index, class) = symbols[0];
    assert!(symbols.len() == 1 && class == IMAGE_SYM_CLASS_EXTERNAL);
    if sections.len() == 4 {
        let end = &sections[3];
        assert!(end.name == b".idata$3" && end.data.len() == 20 && end.relocations.is_empty());
        assert!(end.characteristics == ALIGN_4 | DATA);
        let probe: usize = kani::any();
        kani::assume(probe < 20);
        assert!(end.data[probe] == 0);
        let width = if machine == IMAGE_FILE_MACHINE_I386 { 4 } else { 8 };
        assert!(sections[0].name == b".idata$5" && sections[0].data.len() == width);
        assert!(sections[1].name == b".idata$4" && sections[1].data.len() == width);
        let at = usize::from(kani::any::<u8>()) % width;
        for slot in &sections[..2] {
            assert!(slot.data[at] == 0 && slot.relocations.is_empty());
            assert!(slot.characteristics == DATA | if width == 4 { ALIGN_4 } else { ALIGN_8 });
        }
        let dll = &sections[2];
        assert!(index == 3 && dll.name == b".idata$7" && dll.data == b"x\0");
        assert!(dll.characteristics == ALIGN_2 | DATA && dll.relocations.is_empty());
    } else {
        assert!(sections.len() == 1 && sections[0].name == b".idata$3");
    }
    Ok(*external)
}

// Back zero-filled section data with a fixed buffer, retaining both
// the requested length and fill byte. The member list is a real Vec.
macro_rules! vec {
    ($byte:expr; $len:expr) => { &[$byte; 20][..$len] };
    ($($entry:expr),*) => { std::vec![$($entry),*] };
}

fn members(machine: u16, dll: u8) -> Result<Vec<Member>> {
    const GNU: bool = true;
    let wide = machine != IMAGE_FILE_MACHINE_I386;
    let name = b"x\0";
    let descriptor = (0, dll);
    let head = descriptor;
    let null_descriptor = (2, 0);
    let null_thunk = (1, dll);
    include!("../../src/descriptor/tail.rs")
}

#[kani::proof]
#[kani::unwind(9)]
fn gnu_tails_terminate_without_a_shared_external() {
    let (a, b): (u8, u8) = kani::any();
    kani::assume(a != b);
    let machine = if kani::any() {
        IMAGE_FILE_MACHINE_I386
    } else if kani::any() {
        IMAGE_FILE_MACHINE_AMD64
    } else {
        IMAGE_FILE_MACHINE_ARM64
    };
    let left = members(machine, a).unwrap();
    let right = members(machine, b).unwrap();
    for (defined, advertised) in &left {
        assert!(defined == advertised);
        for (other, indexed) in &right {
            assert!(other == indexed);
            assert!(defined != other);
        }
    }
    assert!(left.len() == 2 && right.len() == 2);
    assert!(left[0].0 == (0, a) && left[1].0 == (1, a));
    assert!(right[0].0 == (0, b) && right[1].0 == (1, b));
    kani::cover!(machine == IMAGE_FILE_MACHINE_I386 && a < b, "i386 slots");
    kani::cover!(machine == IMAGE_FILE_MACHINE_AMD64 && a > b, "AMD64 reverse order");
    kani::cover!(machine == IMAGE_FILE_MACHINE_ARM64 && b == 255, "ARM64 slots");
}
