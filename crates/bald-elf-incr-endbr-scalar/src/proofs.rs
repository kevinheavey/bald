use super::{
    BoundTarget, FieldTarget, Member, PatchMode, Reference, Repair, Scalar, SectionId, Targets, Writes, nonallocated,
};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_incr_endbr_codec::Binding;
pub type Headers = (bald_elf_image_headers::Header, Vec<bald_elf_abi::Shdr>);
// One placed section, no other patches or recorded landing pads. These
// stand-ins provide only external data. Both row choices and the complete
// preparation logic come from the production source below.
pub struct PatchBlobView<'a> {
    pub jobs: Jobs<'a>,
}
pub struct Jobs<'a>(pub &'a (u64, u64));
impl Jobs<'_> {
    fn get(&self, id: &SectionId) -> Option<&(u64, u64)> {
        (id.index() == 7).then_some(self.0)
    }
}
pub struct PatchFile;
impl PatchFile {
    fn outputs(&self) -> std::iter::Empty<&bald_input_cache_patch::OutputPatch> {
        std::iter::empty()
    }
}
pub struct Tree<'a>(pub &'a [u64]);
fn target(_: &[bald_elf_abi::Shdr], _: u64, tree: &Tree<'_>) -> Option<Targets> {
    Targets::from_slice(tree.0)
}
fn overlaps(tree: &Tree<'_>, _: u64, _: u64) -> Option<bool> {
    Some(!tree.0.is_empty())
}

include!("prepare.rs");

fn row(index: u32, addend: i64) -> [u8; 24] {
    let mut row = [0; 24];
    row[8..12].copy_from_slice(&bald_elf_types::R_X86_64_64.to_le_bytes());
    row[12..16].copy_from_slice(&index.to_le_bytes());
    row[16..].copy_from_slice(&addend.to_le_bytes());
    row
}

// A whole ET_EXEC absolute field. Binding 3 is deliberately absent.
// Use the actual prior field as input to the next repair, including no-ops.
#[kani::proof]
#[kani::unwind(18)]
fn production_rows_drive_successive_repairs() {
    let addresses: [u64; 2] = kani::any();
    let binding = |index, address| Binding { index, address, gnu_hidden: false };
    let member = Member {
        bindings: vec![binding(1, addresses[0]), binding(2, addresses[1])],
        name: String::new(),
        heads: vec![],
        references: vec![],
        owner: None,
    };
    let mut symbol = 1;
    let mut addend: i64 = kani::any();
    let mut image = addresses[0].wrapping_add_signed(addend);
    let offset = u64::from(kani::any::<bool>());
    let headers = (
        bald_elf_image_headers::Header {
            file_type: bald_elf_types::ET_EXEC,
            ident: [0; 16],
            machine: 62,
            names_index: 0,
        },
        vec![],
    );
    let mut reference = None;
    for step in 0..2 {
        let index = kani::any_where(|i: &u32| (1..=3).contains(i));
        let next: i64 = kani::any();
        let mut bytes = [0; 9];
        bytes[offset as usize..offset as usize + 8].copy_from_slice(&image.to_le_bytes());
        let repair = prepare(
            &member,
            &PatchBlobView { jobs: Jobs(&(offset, 8)) },
            Context {
                surviving: 255,
                loader: None,
                allocated: true,
                file: &PatchFile,
                image: &bytes,
                tree: &Tree(&[]),
                headers: &headers,
            },
            reference.as_ref(),
            (7, 4, false),
            (&row(symbol, addend), &row(index, next)),
        );
        assert!(repair.is_some() == (index != 3));
        let Some(repair) = repair else {
            kani::cover!(step == 1, "second edit has no binding");
            return;
        };
        let fresh = (i128::from(addresses[index as usize - 1]) + i128::from(next)) as u64;
        assert!(repair.reference.section == 7 && repair.reference.ordinal == 4);
        assert!(repair.reference.plain && !repair.reference.executable && !repair.reference.direct);
        reference = Some(repair.reference);
        let writes = repair.writes;
        assert!(writes.changed() == (image != fresh));
        assert!(!matches!(writes, Writes::Fragments(_)));
        let mut queued = Vec::with_capacity(1);
        writes.append(&mut queued);
        assert!(queued.len() == usize::from(image != fresh));
        if let Some(w) = queued.first() {
            assert!(w.target == FieldTarget::Section);
            assert!(w.output_offset == offset && w.width == 8);
            image = w.value;
        }
        assert!(image == fresh);
        kani::cover!(step == 1 && queued.is_empty(), "second edit needs no write");
        kani::cover!(step == 1 && symbol != index && addend == next, "second edit changes symbol");
        kani::cover!(step == 1 && symbol == index && addend != next, "second edit changes addend");
        symbol = index;
        addend = next;
    }
}
// A whole ET_EXEC absolute field. Binding 3 is deliberately absent.
// Use the actual prior field as input to the next repair, including no-ops.
#[kani::proof]
#[kani::unwind(4)]
fn two_repairs_use_the_selected_binding_and_addend() {
    let addresses: [u64; 2] = kani::any();
    let binding = |index, address| Binding { index, address, gnu_hidden: false };
    let member = Member {
        bindings: vec![binding(1, addresses[0]), binding(2, addresses[1])],
        name: String::new(),
        heads: vec![],
        references: vec![],
        owner: None,
    };
    let mut symbol = 1;
    let mut addend: i64 = kani::any();
    let mut image = addresses[0].wrapping_add_signed(addend);
    let offset: u64 = kani::any();
    for step in 0..2 {
        let index = kani::any_where(|i: &u32| (1..=3).contains(i));
        let next: i64 = kani::any();
        let old = BoundTarget::resolve(&member, &row(symbol, addend)).unwrap();
        let target = BoundTarget::resolve(&member, &row(index, next));
        assert_eq!(target.is_some(), index != 3);
        let Some(target) = target else {
            kani::cover!(step == 1, "second edit has no binding");
            return;
        };
        let fresh = (i128::from(addresses[index as usize - 1]) + i128::from(next)) as u64;
        let writes = target.repair(old, Scalar::Absolute64, &image.to_le_bytes(), offset).unwrap();
        assert_eq!(writes.changed(), image != fresh);
        match writes {
            Writes::Empty => {}
            Writes::One(w) => {
                assert!(w.target == FieldTarget::Section);
                assert_eq!(w.output_offset, offset);
                assert_eq!(w.width, 8);
                image = w.value;
            }
            Writes::Fragments(_) => panic!("whole field fragmented"),
        }
        assert_eq!(image, fresh);
        kani::cover!(step == 1 && symbol != index && addend == next, "second edit changes symbol");
        kani::cover!(step == 1 && symbol == index && addend != next, "second edit changes addend");
        symbol = index;
        addend = next;
    }
}
