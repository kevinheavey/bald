//! Lazy x86-64 PLT. Recover the actual slot from each RIP-relative
//! displacement and match the pushed resolver index to its JUMP_SLOT.
use crate::{Import, long, word};
use bald_validate_elf::{ReadError, dynamic};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

fn rip(place: u64, displacement: &[u8]) -> u64 {
    place.wrapping_add_signed(i64::from(word(displacement) as i32))
}

fn decode(stub: &[u8; 16], entry: u64, header: u64) -> Option<(u64, usize)> {
    if stub[..2] != [0xff, 0x25]
        || stub[6] != 0x68
        || stub[11] != 0xe9
        || rip(entry.checked_add(16)?, &stub[12..]) != header
    {
        return None;
    }
    Some((rip(entry + 6, &stub[2..]), word(&stub[7..]) as usize))
}

pub(super) fn check(view: &mut dynamic::Tables<'_>, imports: &mut [Import<'_>]) -> Result<(), ReadError> {
    let plt = view.section(b".plt").ok_or("missing .plt")?;
    let got = view.section(b".got.plt").ok_or("missing .got.plt")?;
    let reloc = view.section(b".rela.plt").ok_or("missing .rela.plt")?;
    let dynamic = view.section(b".dynamic").ok_or("missing .dynamic")?;
    view.tags.require(elf::DT_JMPREL, reloc.addr)?;
    view.tags.require(elf::DT_PLTREL, u64::from(elf::DT_RELA))?;
    view.tags.require(elf::DT_PLTRELSZ, reloc.size)?;
    view.tags.require(elf::DT_PLTGOT, got.addr)?;
    let n = imports.len() as u64;
    if plt.size != (n + 1) * 16 || got.size != (n + 3) * 8 || reloc.size != n * 24 {
        return Err("wrong lazy PLT dimensions".into());
    }
    if long(got.data) != dynamic.addr || got.data[8..24] != [0; 16] {
        return Err("wrong PLT GOT prefix".into());
    }
    let first = &plt.data[..16];
    if first[..2] != [0xff, 0x35]
        || rip(plt.addr + 6, &first[2..]) != got.addr + 8
        || first[6..8] != [0xff, 0x25]
        || rip(plt.addr + 12, &first[8..]) != got.addr + 16
        || (first[12..] != [0x90; 4] && first[12..] != [0x0f, 0x1f, 0x40, 0])
    {
        return Err("wrong PLT resolver entry".into());
    }
    let mut slots = BTreeMap::new();
    let mut symbols = BTreeSet::new();
    for (index, row) in reloc.data.as_chunks::<24>().0.iter().enumerate() {
        let address = long(row);
        let symbol = word(&row[12..]) as usize;
        if word(&row[8..]) != elf::R_X86_64_JUMP_SLOT
            || long(&row[16..]) != 0
            || !(1..=imports.len()).contains(&symbol)
            || !symbols.insert(symbol)
            || !(got.addr + 24..got.addr + got.size).contains(&address)
            || !address.is_multiple_of(8)
            || slots.insert(address, (index, symbol)).is_some()
        {
            return Err(format!("invalid JUMP_SLOT record {index}").into());
        }
    }
    for (i, stub) in plt.data.as_chunks::<16>().0.iter().enumerate().skip(1) {
        let entry = plt.addr + 16 * i as u64;
        let (slot, pushed) = decode(stub, entry, plt.addr).ok_or("invalid PLT stub")?;
        let (index, symbol) = slots.remove(&slot).ok_or("PLT jump has no unique JUMP_SLOT")?;
        if pushed != index || long(&got.data[(slot - got.addr) as usize..]) != entry + 6 {
            return Err(format!("wrong lazy PLT dispatch at {entry:#x}").into());
        }
        imports[symbol - 1].plt = entry;
    }
    Ok(())
}

#[cfg(kani)]
#[kani::proof]
fn decoded_stub_recovers_both_relative_targets_and_the_resolver_index() {
    let (entry, header, bytes): (u64, u64, [u8; 16]) = kani::any();
    let result = decode(&bytes, entry, header);
    let load = |i: usize| u32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]]);
    let end = i128::from(entry) + 16;
    let branch = end + i128::from(load(12) as i32);
    let slot = i128::from(entry) + 6 + i128::from(load(2) as i32);
    let opcodes = (bytes[0], bytes[1], bytes[6], bytes[11]) == (0xff, 0x25, 0x68, 0xe9);
    assert!(result.is_some() == (opcodes && end <= i128::from(u64::MAX) && branch as u64 == header));
    if let Some((address, pushed)) = result {
        assert!(address == slot as u64 && pushed == load(7) as usize);
    }
    kani::cover!(result.is_some() && header < entry && slot > end, "backward resolver and forward slot");
}

#[test]
fn negative_displacements_and_wrong_resolver() {
    // At VA 0x2010 the jump goes through 0x1000 and the fallback
    // must reach the header at 0x2000, immediately before this stub.
    let bytes = [0xff, 0x25, 0xea, 0xef, 0xff, 0xff, 0x68, 7, 0, 0, 0, 0xe9, 0xe0, 0xff, 0xff, 0xff];
    assert_eq!(decode(&bytes, 0x2010, 0x2000), Some((0x1000, 7)));
    assert_eq!(decode(&bytes, 0x2010, 0x2001), None);
    assert_eq!(decode(&bytes, u64::MAX - 15, 0), None);
}
