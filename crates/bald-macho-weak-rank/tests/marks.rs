use bald_macho_ids::InputSectionId;
use bald_macho_input::MachoObject;
use bald_macho_names::{NameTable, ObjectNames, ObjectNamesBuilder};
use bald_macho_types::{CPU_TYPE_ARM64, N_EXT, N_SECT, N_WEAK_DEF, N_WEAK_REF, Nlist64};
use bald_macho_weak_rank::{outrank, outrank_unnumbered, rank};

const PRIVATE: u8 = 0x10;

/// An object with one section for each symbol, which is at `offset` in it,
/// by the type bits, the description, the alignment and the offset.
fn object(symbols: &[(u8, u16, u32, u64)]) -> MachoObject<'static> {
    // `_f`, at 1 in the string table.
    let mut object = MachoObject::empty(CPU_TYPE_ARM64);
    object.sections.clear();
    (object.data, object.strtab_off, object.strtab_len) = (b"\0_f\0", 0, 4);
    for (index, &(kind, n_desc, align, offset)) in symbols.iter().enumerate() {
        object.sections.push(bald_macho_input::MachoSection {
            segname: bald_macho_section_name::SectionName::literal("__TEXT"),
            sectname: bald_macho_section_name::SectionName::literal("__const"),
            addr: 0x1000,
            size: 0x100,
            offset: 0,
            align_pow2: align,
            alignment_offset: 0,
            flags: 0,
            input_section: InputSectionId::from_usize_unchecked(index),
            relocs: Vec::new(),
            extras: None,
        });
        object.sym_sect.push(InputSectionId::from_usize_unchecked(index));
        object.symbols.push(Nlist64 {
            n_strx: 1,
            n_type: N_EXT | N_SECT | kind,
            n_sect: 1,
            n_desc: N_WEAK_DEF | n_desc,
            n_value: 0x1000 + offset,
        });
    }
    object.has_weak_definitions = true;
    object
}

fn names(objects: &[MachoObject<'_>]) -> (ObjectNames, usize) {
    let mut table = NameTable::default();
    let id = table.intern_unchecked(b"_f");
    let mut names = ObjectNamesBuilder::with_capacity(objects.len(), 8);
    for object in objects {
        let mut row = names.start_object();
        object.symbols.iter().for_each(|_| row.push(id));
    }
    (names.finish(), table.len())
}

fn marked(make: impl Fn() -> Vec<MachoObject<'static>>) -> Vec<(Vec<usize>, bool)> {
    let of = |objects: Vec<MachoObject<'static>>| -> Vec<(Vec<usize>, bool)> {
        (objects.into_iter())
            .map(|object| (object.lto_weak_losers.map(|rows| *rows).unwrap_or_default(), object.outranked))
            .collect()
    };
    let (mut numbered, mut unnumbered, mut first) = (make(), make(), make());
    let (names, count) = names(&numbered);
    bald_test_support_par::par(|par| {
        outrank(par, &mut numbered, &names, count);
        outrank_unnumbered(par, false, &mut unnumbered);
        outrank_unnumbered(par, true, &mut first);
    });
    let numbered = of(numbered);
    assert_eq!(numbered, of(unnumbered));
    assert_eq!(of(first), of(make()));
    numbered
}

#[test]
fn visibility_comes_before_alignment() {
    let copies = object(&[
        (0, 0, 4, 0),
        (0, 0, 4, 8),
        (0, 0, 2, 0),
        (PRIVATE, 0, 12, 0),
        (PRIVATE, 0, 2, 0),
        (0, N_WEAK_REF, 12, 0),
        (0, N_WEAK_REF, 2, 0),
    ]);
    let ranks: Vec<_> = (0..copies.symbols.len()).map(|index| rank(&copies, index).unwrap()).collect();
    assert!(ranks.is_sorted_by(|left, right| left < right), "{ranks:?}");
    // A piece of a section is as aligned as its place in the whole one.
    let mut piece = object(&[(0, 0, 4, 0)]);
    piece.sections[0].alignment_offset = 8;
    assert_eq!(rank(&piece, 0), rank(&copies, 1));
}

#[test]
fn what_is_no_weak_copy_has_no_rank() {
    let mut copy = object(&[(0, 0, 4, 0)]);
    copy.symbols[0].n_desc = 0;
    assert_eq!(rank(&copy, 0), None);
    copy.symbols[0].n_desc = N_WEAK_DEF;
    copy.symbols[0].n_type = N_SECT;
    assert_eq!(rank(&copy, 0), None);
    copy.symbols[0].n_type = N_EXT;
    assert_eq!(rank(&copy, 0), None);
}

#[test]
fn only_worse_copies_are_marked() {
    let (good, bad) = ((0, 0, 4, 0), (0, 0, 2, 0));
    let none = || (Vec::new(), false);
    assert_eq!(marked(|| vec![object(&[good]), object(&[good])]), [none(), none()]);
    assert_eq!(
        marked(|| vec![object(&[bad]), object(&[good]), object(&[bad])]),
        [(vec![0], true), none(), (vec![0], true)]
    );
    assert_eq!(marked(|| vec![object(&[bad]), object(&[bad, good])]), [(vec![0], true), (vec![0], true)]);
}

#[test]
fn a_copy_that_lost_to_bitcode_outranks_nothing() {
    let (good, bad) = ((0, 0, 4, 0), (0, 0, 2, 0));
    let lost = |symbols: &[_], losers: Vec<usize>| {
        let mut object = object(symbols);
        object.lto_weak_losers = Some(Box::new(losers));
        object
    };
    assert_eq!(marked(|| vec![lost(&[good], vec![0]), object(&[bad])]), [(vec![0], false), (Vec::new(), false)]);
    // Marks join those of LTO, which keep their atoms.
    assert_eq!(
        marked(|| vec![lost(&[bad, good], vec![1]), object(&[good])]),
        [(vec![0, 1], false), (Vec::new(), false)]
    );
}
