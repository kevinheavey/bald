use super::{SortedIndex, Symbols, indexed, matching, name_hash};
use bald_elf_replace_elf::{RELA_SIZE, Rela, SYMBOL_SIZE};

// The ELF parser's platform-dispatched memchr is a trusted primitive.
#[allow(dead_code, reason = "called through kani::stub")]
fn terminated(table: &[u8], at: u32) -> Option<&[u8]> {
    let tail = table.get(at as usize..)?;
    Some(&tail[..tail.iter().position(|&b| b == 0)?])
}

#[allow(dead_code, reason = "called through kani::stub")]
fn collision(_: &[u8]) -> u64 {
    7
}

/// The bytes an unchanged object's direct call and stored pointer expose after
/// a four-byte entry moves. Use an unrelated name in the same hash bucket too.
#[cfg(test)]
#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(bald_elf_replace_elf::string, terminated)]
#[kani::stub(super::name_hash, collision)]
fn moved_entry_through_symbol_lookup_to_caller_bytes() {
    use bald_elf_replace_copies::entry::Pinned;
    use bald_elf_replace_reloc::{Context, Target, apply};
    use bald_elf_types::{R_X86_64_64, R_X86_64_PLT32};

    let base = kani::any::<u64>() & !0xffff;
    let addr = || base + u64::from(kani::any::<u16>());
    let old = Pinned {
        address: addr(),
        room: 4,
        function: true,
        size: 4,
        weak: kani::any(),
        visibility: Some(0),
        shared: false,
    };
    let body = addr();
    kani::assume(body != old.address);
    let entry = Pinned::publish(Some(&old), || None, true, false, (body, 128));
    let refers: bool = kani::any();
    let other = addr();
    let initial = if refers { old.address } else { other };
    let mut call = [0xe8, 0, 0, 0, 0];
    call[1..].copy_from_slice(&(initial.wrapping_sub(base + 5) as i32).to_le_bytes());
    let mut pointer = initial.to_le_bytes();

    let names = b"\0f\0g\0";
    let mut row = [0; SYMBOL_SIZE];
    row[0] = if refers { 1 } else { 3 };
    row[4] = if kani::any() { 0x10 } else { 0x20 };
    let table = Symbols { symtab: &row, strtab: names, first_global: 0, archive: false };
    let g = indexed(&table).unwrap()[0];
    // With one row the sorted index is its singleton. Actual name recovery
    // uses the symbol index in the ELF64 Rela, independent of its hash.
    let mut raw = [0; RELA_SIZE];
    raw[0] = 1;
    raw[8] = R_X86_64_PLT32 as u8;
    raw[16..].copy_from_slice(&(-4i64).to_le_bytes());
    let r = Rela::read(&raw, 0).unwrap();
    let index = SortedIndex([super::key(g.hash, 0, 0)]);
    let globals = [[g]];
    let mut repaired = false;
    if entry.retired.is_some() {
        for (table, at) in matching(&index, name_hash(b"f")) {
            let g = globals[table][at];
            if g.symbol == r.sym && g.name(&row, names) == Some(b"f") {
                let target = Target { address: entry.address, ..Target::default() };
                let ctx = Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None };
                assert!(matches!(apply(&mut call, base, true, (r.kind, r.offset, r.addend), &target, &ctx), Ok(None)));
                assert!(matches!(apply(&mut pointer, base, false, (R_X86_64_64, 0, 0), &target, &ctx), Ok(None)));
                repaired = true;
            }
        }
    }
    let destination = if refers { body } else { other };
    let disp = i32::from_le_bytes(call[1..].try_into().unwrap());
    assert_eq!(call[0], 0xe8);
    assert_eq!((base + 5).wrapping_add_signed(i64::from(disp)), destination);
    assert_eq!(u64::from_le_bytes(pointer), destination);
    assert_eq!(repaired, refers);
    kani::cover!(refers && repaired, "both unchanged fields reach moved body");
    kani::cover!(!refers && !repaired, "unrelated hash collision retains both fields");
}
