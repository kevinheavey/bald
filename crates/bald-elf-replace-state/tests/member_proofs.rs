#![cfg(kani)]
use bald_elf_replace_state::{read_members, write_members};

/// Given a checksummed state, decoding its trailer recovers exactly the
/// selected owners, in order. A known empty selection survives publication.
#[kani::proof]
#[kani::unwind(9)]
fn published_membership_recovers_exactly_the_selected_owners() {
    let include: [bool; 2] = kani::any();
    let suffix: u8 = kani::any();
    let name = [b'b', suffix];
    let second = name.as_slice();
    let selected = if include[0] { [b"a".as_slice(), second] } else { [second, b"".as_slice()] };
    let count = usize::from(include[0]) + usize::from(include[1]);
    let known: bool = kani::any();
    let mut wire = [0u8; 27];
    let mut used = 0;
    write_members(known.then_some(&selected[..count]), |bytes| {
        for &byte in bytes {
            wire[used] = byte;
            used += 1;
        }
    });
    let mut read = 0;
    let recovered = read_members(&wire[..used], |key| {
        let expected = selected[read];
        assert!(key.len() == expected.len());
        for (i, byte) in key.iter().enumerate() {
            assert!(*byte == expected[i]);
        }
        read += 1;
        Some(())
    });
    assert!(recovered == Some(known));
    assert!(read == if known { count } else { 0 });
    let expected = 8 + if include[0] { 9 } else { 0 } + if include[1] { 10 } else { 0 };
    assert!(used == if known { expected } else { 0 });
    kani::cover!(known && count == 0, "authoritative empty ledger survives publication");
}
