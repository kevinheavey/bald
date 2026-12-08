#![cfg(kani)]
use bald_elf_types::{R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32};

// Relinking a moved contribution uses a distinct writer. Check each supported
// static encoding, including its range decision, over the full operand widths.
fn check(kind: u32) {
    use bald_elf_replace_reloc::{Context, Target, apply};
    let (base, symbol, addend): (u64, u64, i64) = kani::any();
    let offset = u64::from(kani::any::<u8>() & 3);
    let original: [u8; 12] = kani::any();
    let mut bytes = original;
    let result = apply(
        &mut bytes,
        base,
        true,
        (kind, offset, addend),
        &Target { address: symbol, ..Default::default() },
        &Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None },
    );
    let pc = matches!(kind, R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_PC64);
    let wide = i128::from(symbol) + i128::from(addend) - if pc { i128::from(base) + i128::from(offset) } else { 0 };
    let word = wide as u64;
    let narrow = !matches!(kind, R_X86_64_64 | R_X86_64_PC64);
    let fits = !narrow
        || if kind == R_X86_64_32 { word <= u64::from(u32::MAX) } else { i64::from(word as i32) == word as i64 };
    assert_eq!(result.is_ok(), fits);
    let mut expected = original;
    if fits {
        assert!(matches!(result, Ok(None)));
        let width = if narrow { 4 } else { 8 };
        expected[offset as usize..offset as usize + width].copy_from_slice(&word.to_le_bytes()[..width]);
    }
    let byte = kani::any_where(|i: &usize| *i < bytes.len());
    assert_eq!(bytes[byte], expected[byte]);
    if narrow {
        kani::cover!(!fits, "an unrepresentable word is refused");
        kani::cover!(fits, "a representable word is published");
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn replaced_64() {
    check(R_X86_64_64);
}

#[kani::proof]
#[kani::unwind(3)]
fn replaced_pc32() {
    check(R_X86_64_PC32);
}

#[kani::proof]
#[kani::unwind(3)]
fn replaced_plt32() {
    check(R_X86_64_PLT32);
}

#[kani::proof]
#[kani::unwind(3)]
fn replaced_32() {
    check(R_X86_64_32);
}

#[kani::proof]
#[kani::unwind(3)]
fn replaced_32s() {
    check(R_X86_64_32S);
}

#[kani::proof]
#[kani::unwind(3)]
fn replaced_pc64() {
    check(R_X86_64_PC64);
}
