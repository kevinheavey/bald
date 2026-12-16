use bald_elf_types::Arch;
use bald_layout_records::GnuProperty;
// The merged list is empty even when an input note was encountered.
#[kani::proof]
#[kani::unwind(4)]
fn stack_option_reaches_the_encoded_note_without_input_properties() {
    let arch = match kani::any::<u8>() & 3 {
        0 => Arch::Aarch64,
        1 => Arch::Aarch64Be,
        2 => Arch::X86,
        _ => Arch::X86_64,
    };
    let big = matches!(arch, Arch::Aarch64Be);
    let arm = matches!(arch, Arch::Aarch64 | Arch::Aarch64Be);
    let narrow = matches!(arch, Arch::X86);
    let (input, lld): (bool, bool) = kani::any();
    let size: u64 = kani::any();
    let mut records: Vec<GnuProperty> = Vec::with_capacity(1);
    super::finish_stack(&mut records, size, arch, narrow, lld, input);
    let active = !lld && size > 0 && (input || arm);
    assert!(records.len() == usize::from(active));
    if active {
        let n = size;
        let p = records[0];
        assert!(p.first() == n && p.encoded_size(narrow) == if narrow { 12 } else { 16 });
        let mut out = [0u8; 16];
        p.encode_into(&mut out, big);
        let word = |i: usize| {
            let b = out[i..i + 4].try_into().unwrap();
            if big { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) }
        };
        assert!(word(0) == 1 && word(4) == if narrow { 4 } else { 8 });
        assert!(word(8) == if big { (n >> 32) as u32 } else { n as u32 });
        if !narrow {
            assert!(word(12) == if big { n as u32 } else { (n >> 32) as u32 });
        }
    }
    // The maximum summarizes all preceding requests. Check one step
    // from any such value beside an existing memory seal, even in ELF32.
    let prior: u64 = kani::any();
    let seal = GnuProperty::MEMORY_SEAL;
    let mut merged = vec![GnuProperty::stack(prior, narrow), seal];
    super::finish_stack(&mut merged, size, arch, narrow, lld, true);
    let raised = if lld || size <= prior { prior } else { size };
    assert!(merged.len() == 2 && merged[1] == seal);
    let stack = merged[0];
    assert!(stack.kind() == 1 && stack.first() == raised);
    assert!(stack.payload_size() == if narrow { 4 } else { 8 });
    kani::cover!(!lld && size > 0 && size < prior, "smaller request keeps existing stack before seal");
    kani::cover!(!lld && size > prior && narrow && size > u32::MAX as u64, "ELF32 merges the full size");
    kani::cover!(active && !input && big && size > u32::MAX as u64, "big-endian AArch64 creates wide stack note");
    kani::cover!(active && !input && arm && !big, "little-endian AArch64 creates first note");
    kani::cover!(!arm && !input && size != 0 && !lld, "other target has no carrier");
    kani::cover!(active && narrow && size > u32::MAX as u64, "ELF32 truncates the emitted word");
    kani::cover!(active && !arm && input, "input note permits stack insertion");
    kani::cover!(lld && arm && size != 0 && !input, "LLD ignores option");
}
