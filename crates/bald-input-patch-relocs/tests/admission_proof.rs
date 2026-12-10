//! Check one ELF64 RELA pair against the x86-64 scalar transplant contract.
#![cfg(kani)]
use bald_elf_types::{
    Arch, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_NONE, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32,
};
use bald_input_patch_relocs::{PatchReloc, Section, prepare};

#[derive(kani::Arbitrary)]
struct Rela {
    offset: u64,
    kind: u32,
    symbol: u32,
    addend: i64,
}

impl Rela {
    fn bytes(&self) -> [u8; 24] {
        let mut row = [0; 24];
        row[..8].copy_from_slice(&self.offset.to_le_bytes());
        row[8..12].copy_from_slice(&self.kind.to_le_bytes());
        row[12..16].copy_from_slice(&self.symbol.to_le_bytes());
        row[16..].copy_from_slice(&self.addend.to_le_bytes());
        row
    }
}

// Prove the single-field independence result separately. At the planner
// call site check its preconditions, so a second field or a wrapped endpoint
// cannot silently pass through the substitute.
#[allow(dead_code, reason = "called through kani::stub")]
fn singleton_independent<I: Iterator<Item = (u64, u64)> + Clone>(mut ranges: I) -> bool {
    if let Some((start, width)) = ranges.next() {
        assert!(start.checked_add(width).is_some());
        assert!(ranges.next().is_none());
    }
    true
}

#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_sort<T: Ord>(_: &mut [T]) {
    unreachable!("one field cannot require sorting")
}

#[kani::proof]
#[kani::unwind(3)]
#[kani::stub(<[(u64, u64)]>::sort_unstable, unexpected_sort)]
fn empty_or_single_valid_field_is_independent() {
    let field: Option<(u64, u64)> = kani::any();
    kani::assume(field.is_none_or(|(start, width)| start.checked_add(width).is_some()));
    assert!(bald_input_cache_fingerprint::fields::independent(field.into_iter()));
}

#[kani::proof]
#[kani::unwind(25)]
#[kani::stub(bald_input_cache_fingerprint::fields::independent, singleton_independent)]
fn scalar_transplant_requires_matching_target_and_reports_route_change() {
    let old: Rela = kani::any();
    let new: Rela = kani::any();
    let capacity: u64 = kani::any();
    let size: u64 = kani::any();
    let section = Section {
        arch: Arch::X86_64,
        index: kani::any(),
        blob_offset: kani::any(),
        old_size: kani::any(),
        capacity,
        size,
        unchanged_windows: kani::any(),
        alloc: kani::any(),
    };
    let identity = (section.blob_offset, section.index);
    let plan = prepare(section, &old.bytes(), &new.bytes());
    let switch = matches!((old.kind, new.kind), (R_X86_64_PC32, R_X86_64_PLT32) | (R_X86_64_PLT32, R_X86_64_PC32));
    let same_target = old.symbol == new.symbol && old.addend == new.addend;
    let width: u8 = match old.kind {
        R_X86_64_NONE => 0,
        R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_32 | R_X86_64_32S => 4,
        R_X86_64_PC64 | R_X86_64_64 => 8,
        _ => {
            assert!(plan.is_none());
            return;
        }
    };
    // Use wide mathematical endpoints independently of the planner's checked
    // additions and its narrowing to persisted 32-bit coordinates.
    let fits = |offset: u64, limit: u64| {
        offset <= u64::from(u32::MAX) && u128::from(offset) + u128::from(width) <= u128::from(limit)
    };
    let expected = same_target
        && (old.kind == new.kind || switch)
        && (width == 0 || fits(old.offset, capacity) && fits(new.offset, size));
    assert_eq!(plan.is_some(), expected);
    let Some(plan) = plan else { return };
    assert_eq!(plan.route_changes.len(), usize::from(switch));
    if switch {
        let change = plan.route_changes[0];
        assert_eq!((change.blob_offset, change.section, change.ordinal), (identity.0, identity.1, 0));
    }
    assert_eq!(plan.transplants.len(), usize::from(width != 0));
    if let Some(t) = plan.transplants.first() {
        assert_eq!((u64::from(t.old_offset), u64::from(t.new_offset)), (old.offset, new.offset));
        assert_eq!(t.reloc.width(), width);
        match t.reloc {
            PatchReloc::Pc(_) => {
                assert!(matches!(old.kind, R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_PC64));
            }
            PatchReloc::Abs(_) => {
                assert!(matches!(old.kind, R_X86_64_32 | R_X86_64_32S | R_X86_64_64));
            }
            PatchReloc::Fixed(_) | PatchReloc::Branch26(_) => unreachable!(),
        }
    }
    kani::cover!(switch && old.offset != new.offset, "moved PC32/PLT32 field carries a route obligation");
}
