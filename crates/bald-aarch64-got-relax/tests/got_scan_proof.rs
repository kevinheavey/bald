#![cfg(kani)]
use bald_aarch64_got_relax::{add_replacing, adr_pair, relaxed};
use bald_elf_abi::{Rela, Sym};
use bald_elf_types::{R_AARCH64_ADR_GOT_PAGE, R_AARCH64_LD64_GOT_LO12_NC};
use bald_reloc_records::Relocations;

#[kani::proof]
fn got_scan_agrees_with_both_halves() {
    let (adrp, ldr, address): (u32, u32, u64) = kani::any();
    let code = (u64::from(adrp) | (u64::from(ldr) << 32)).to_le_bytes();
    let rows = [
        Rela { r_offset: 0, r_info: (1 << 32) | u64::from(R_AARCH64_ADR_GOT_PAGE), r_addend: 0 },
        Rela { r_offset: 4, r_info: (1 << 32) | u64::from(R_AARCH64_LD64_GOT_LO12_NC), r_addend: 0 },
    ];
    let relas = Relocations::Full(&rows);
    let sym = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 1, st_value: 0, st_size: 0 };
    let scan = relaxed(&relas, 0, &code, &sym, Some(true), true);
    assert!(scan == relaxed(&relas, 1, &code, &sym, Some(true), true));
    let reg = adrp & 31;
    // Independent field-level specification, including SP/XZR exclusion.
    let valid = adrp >> 31 == 1
        && (adrp >> 24) & 31 == 16
        && ldr >> 22 == 0x3e5
        && reg != 31
        && (ldr >> 5) & 31 == reg
        && ldr & 31 == reg;
    assert!(scan == valid);
    assert!(
        adr_pair::<true>(&relas, 0, &code).map(|p| (p.parts().0, p.parts().1.bits())) == valid.then_some((true, reg))
    );
    assert!(
        adr_pair::<true>(&relas, 1, &code).map(|p| (p.parts().0, p.parts().1.bits())) == valid.then_some((false, reg))
    );
    if scan {
        let add = add_replacing(adr_pair::<true>(&relas, 1, &code).unwrap(), address);
        assert!(add >> 22 == 0x244 && (add >> 5) & 31 == reg && add & 31 == reg);
        let result = (address & !4095) + u64::from((add >> 10) & 4095);
        assert!(result == address);
    }
}

// Vary the metadata independently of the opcode proof. A valid pair
// must fit in the section, even if its offsets would wrap around.
#[kani::proof]
fn pair_metadata_and_compact_view() {
    use bald_reloc_records::CompactRela;
    let record = || Rela { r_offset: kani::any(), r_info: kani::any(), r_addend: kani::any() };
    let rows = [record(), record()];
    let [a, b] = rows;
    let code = [3, 0, 0, 0x90, 0x63, 0, 0x40, 0xf9];
    let valid = a.r_offset == 0
        && b.r_offset == 4
        && a.sym() == b.sym()
        && a.rtype() == R_AARCH64_ADR_GOT_PAGE
        && b.rtype() == R_AARCH64_LD64_GOT_LO12_NC
        && a.r_addend == 0
        && b.r_addend == 0;
    let index = usize::from(kani::any::<bool>());
    let expected = valid.then_some((index == 0, 3));
    assert!(
        adr_pair::<true>(&Relocations::Full(&rows), index, &code).map(|p| (p.parts().0, p.parts().1.bits()))
            == expected
    );
    if let (Some(x), Some(y)) = (CompactRela::encode(a), CompactRela::encode(b)) {
        assert!(
            adr_pair::<true>(&Relocations::Compact(&[x, y]), index, &code).map(|p| (p.parts().0, p.parts().1.bits()))
                == expected
        );
    }
}
