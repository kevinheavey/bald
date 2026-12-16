use bald_elf_replace_reloc::{Context, Paired, Target};
use bald_elf_replace_reloc_riscv64::apply;
use bald_elf_types::R_RISCV_PCREL_LO12_I;

// `addi a0, a0, %pcrel_lo(.L0+4)` with high parts at .L0 and .L0+4: a full
// LLD link takes .L0's value and ignores the addend; GNU ld checks it.
#[test]
fn low_part_addend_follows_the_full_link() {
    let mut paired = Paired::default();
    paired.highs.insert(0x1000, 0x123);
    paired.highs.insert(0x1004, 0x456);
    let label = Target { address: 0x1000, ..Target::default() };
    let addi = 0x0005_0513u32; // addi a0, a0, 0
    let lld = Context { pie: false, shared: false, relax: false, lld: true, thread_pointer: None };
    let mut bytes = addi.to_le_bytes();
    apply(&mut bytes, 0, (R_RISCV_PCREL_LO12_I, 0, 4), &label, &lld, &paired).unwrap();
    assert_eq!(u32::from_le_bytes(bytes), addi | 0x123 << 20);

    let gnu = Context { lld: false, ..lld };
    let mut bytes = addi.to_le_bytes();
    assert!(apply(&mut bytes, 0, (R_RISCV_PCREL_LO12_I, 0, 4), &label, &gnu, &paired).is_err());
    assert_eq!(u32::from_le_bytes(bytes), addi);
}
