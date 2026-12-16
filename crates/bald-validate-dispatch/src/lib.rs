//! Lazy and eager x86-64 PLT/GOT. Recover the actual slot from each RIP-relative
//! displacement and match the pushed resolver index to its JUMP_SLOT.
#![forbid(unsafe_code)]

pub mod published;
pub mod versions;

use bald_validate_elf::{Elf, ReadError, Section, dynamic};
use bald_validate_tls::shared::hosted::Prefix;
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

/// Slot addresses for a single non-null dynamic symbol table row.
#[derive(Clone, Copy, Debug, Default)]
pub struct Slots {
    pub plt: Option<u64>,
    pub got: Option<u64>,
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn long(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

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

fn prefix_size(jumps: Option<Section<'_>>) -> u64 {
    24 + jumps.map_or(0, |s| s.size / 24 * 8)
}

// The protected data contribution has a separate quarter-sized spare.
// Both it and the GOT prefix round to pairs of words independently.
fn spare(image: &Elf<'_>) -> u64 {
    // After an otherwise empty reserve gives its tail to .tdata, every
    // remaining word must still be spare. The mapping pass requires a
    // verified prior image and accounts for all retired bytes.
    if image.entry != 0
        && image.sections.iter().any(|b| b.name == b".bald.data")
        && let Some(s) = image.sections.iter().find(|s| s.name == b".got" && s.size < 16384)
        && image.sections.iter().any(|t| {
            t.name == b".tdata" && t.size != 0 && t.size <= 16384 - s.size && s.addr.checked_add(s.size) == Some(t.addr)
        })
    {
        return s.size;
    }
    16384
        + image
            .sections
            .iter()
            .find(|s| s.name == b".data.rel.ro" && s.flags & 2 != 0)
            .map_or(0, |s| (s.size / 4).next_multiple_of(16))
}

/// A full client may keep slots for non-preemptible definitions. Propose
/// the words left after removing PLT and imported slots. The caller must
/// explain every word by an actual use and check its loader adjustment.
pub fn local_slots(
    image: &Elf<'_>,
    prefix: &Prefix<'_>,
    reserved: bool,
    stub: Option<(u64, u64)>,
    tls_spare: Option<u64>,
) -> Result<BTreeMap<u64, u64>, ReadError> {
    let mut local = BTreeMap::new();
    let Some(got) = prefix.got else { return Ok(local) };
    let max = if reserved {
        got.size.checked_sub(tls_spare.unwrap_or_else(|| spare(image))).ok_or("short GOT reserve")?
    } else {
        got.size
    };
    let skip = if !reserved && prefix.header.is_none() { prefix_size(prefix.jumps) } else { 0 };
    for (i, bytes) in got.data.as_chunks::<8>().0.iter().enumerate() {
        let offset = i as u64 * 8;
        if (skip..max).contains(&offset) {
            local.insert(got.addr.checked_add(offset).ok_or("GOT address overflow")?, long(bytes));
        }
    }
    for slot in &prefix.module_words {
        local.remove(slot).ok_or("TLS slot outside active GOT")?;
    }
    if let Some(reloc) = prefix.data {
        for row in reloc.data.as_chunks::<24>().0 {
            // An eliminated TLS helper can leave a zero relocation and
            // one unused word. Keep this existing profile separate.
            if row == &[0; 24] {
                return Ok(BTreeMap::new());
            }
            if matches!(word(&row[8..]), elf::R_X86_64_GLOB_DAT | elf::R_X86_64_TPOFF64)
                && local.remove(&long(row)).is_none()
                && !stub.is_some_and(|(_, slot)| slot == long(row))
            {
                return Err("invalid or duplicate GLOB_DAT or TPOFF64 site".into());
            }
        }
    }
    // An odd number of active words leaves one zero alignment word.
    // These local pointers require in-image targets and loader writes.
    // The full check below verifies the exact capacity and every spare byte.
    if reserved && max >= 8 && local.get(&(got.addr + (max - 8))) == Some(&0) {
        local.remove(&(got.addr + (max - 8)));
    }
    Ok(local)
}

/// Match every imported write by site, kind, symbol and addend. GNU packs
/// these into a suffix before IRELATIVE. LLD can interleave them with
/// GLOB_DAT and COPY. IRELATIVE layouts keep the suffix path.
pub fn pointers(
    rows: &[[u8; 24]],
    mut expected: BTreeMap<u64, (usize, i64, u32)>,
    tail: usize,
    lld: bool,
) -> Result<bool, ReadError> {
    let end = rows.len().checked_sub(tail).ok_or("short IRELATIVE suffix")?;
    let start = end.checked_sub(expected.len()).ok_or("missing imported pointer relocations")?;
    // A COPY and a GLOB_DAT for the same imported object are distinct
    // writes. COPY rows are checked independently by the storage proof.
    let mixed = lld
        && tail == 0
        && (rows[start..].iter().any(|r| !matches!(word(&r[8..]), 1 | 32 | 33))
            || rows.iter().any(|r| word(&r[8..]) == elf::R_X86_64_COPY));
    if mixed && rows.iter().any(|r| word(&r[8..]) == elf::R_X86_64_COPY && expected.contains_key(&long(r))) {
        return Err("COPY and imported pointer share a location".into());
    }
    for row in &rows[if mixed { 0 } else { start }..end] {
        let kind = word(&row[8..]);
        let pointer = matches!(kind, 1 | 32 | 33);
        if mixed && !pointer {
            continue;
        }
        let place = long(row);
        let index = word(&row[12..]) as usize;
        let addend = i64::from_le_bytes(row[16..].try_into().unwrap());
        if !pointer || expected.remove(&place) != Some((index, addend, kind)) {
            return Err(format!("wrong imported pointer relocation at {place:#x}").into());
        }
    }
    if !expected.is_empty() {
        return Err("missing imported pointer relocation".into());
    }
    Ok(mixed)
}

#[derive(Default)]
pub struct Counts {
    /// Only exports or unused forced imports remain in the executable.
    pub roots_only: bool,
    pub tls_spare: Option<u64>,
    pub relatives: usize,
    pub trailing: usize,
    /// Every non-GOT row after the prefix is a verified pointer or COPY.
    pub mixed: bool,
    pub iplt: usize,
    pub local_count: usize,
    /// One new RX jump stub and its eager GOT target in the spare.
    pub stub: Option<(u64, u64)>,
}

/// A split layout keeps the reserved words and JUMP_SLOT rows in
/// .got.plt, with GLOB_DAT or TPOFF64 slots in .got. GNU ld may concatenate those
/// regions into .got when all slots are bound before RELRO protection.
pub fn check(
    image: &Elf<'_>,
    view: &mut dynamic::Tables<'_>,
    now: bool,
    tls_resolver: Option<u32>,
    reserved: bool,
    Counts { roots_only, tls_spare, relatives, trailing, iplt, local_count, stub, mixed }: Counts,
    layout: &Prefix<'_>,
) -> Result<Vec<Slots>, ReadError> {
    let count = (view.symbols.data.len() / 24).checked_sub(1).ok_or("missing dynamic symbol sentinel")?;
    let mut slots = vec![Slots::default(); count];
    let plt = layout.plt;
    let indirect = view.section(b".plt.got");
    let secure = view.section(b".plt.sec");
    let mut jumps = layout.jumps;
    let full_size = view.section(b".rela.plt").map_or(0, |s| s.size);
    // Hosted GNU IFUNC initializers follow every ordinary JUMP_SLOT.
    // They contribute to DT_PLTRELSZ, but never to the lazy prefix.
    if iplt != 0 {
        let s = jumps.as_mut().ok_or("missing IRELATIVE suffix")?;
        let limit = s
            .data
            .len()
            .checked_sub(iplt.checked_mul(24).ok_or("IRELATIVE size overflow")?)
            .ok_or("short IRELATIVE suffix")?;
        s.data = &s.data[..limit];
        s.size = limit as u64;
    }
    let ibt = bald_validate_elf::properties::ibt(image)?;
    if indirect.is_some_and(|s| (s.entsize == 16) != ibt) {
        return Err("PLT GOT entry width disagrees with IBT".into());
    }
    if secure.is_some() != (ibt && jumps.is_some()) {
        return Err("split PLT disagrees with IBT and jump relocations".into());
    }
    let data = layout.data;
    let dynamic = view.section(b".dynamic").ok_or("missing .dynamic")?;
    let split = layout.header;
    let got = layout.got;
    let prefix = prefix_size(jumps);
    let rows = data.map_or(&[][..], |s| s.data.as_chunks::<24>().0);
    let trailing = if layout.pointer_tail == 0 {
        trailing
    } else if !mixed && stub.is_none() && layout.pointer_tail == trailing {
        // Both the verified pointer suffix and the TLS records before it
        // have already been removed from this view.
        0
    } else {
        return Err("unexpected pointer suffix after TLS module records".into());
    };

    let start = layout.start(relatives)?;
    let rows = layout.globals(rows.get(start..).ok_or("short relative relocation prefix")?)?;
    let globals =
        rows.get(..rows.len().checked_sub(trailing).ok_or("short relocation suffix")?).ok_or("short globals")?;
    let kept;
    let global_rows = if mixed {
        kept = rows
            .iter()
            .copied()
            .filter(|r| !matches!(word(&r[8..]), 1 | 32 | 33 | elf::R_X86_64_COPY))
            .collect::<Vec<_>>();
        if kept.len() != globals.len() {
            return Err("wrong interleaved pointer count".into());
        }
        &kept
    } else {
        globals
    };
    if let Some(reloc) = view.section(b".rela.dyn") {
        view.tags.require(elf::DT_RELA, reloc.addr)?;
        view.tags.require(elf::DT_RELASZ, reloc.size)?;
        view.tags.require(elf::DT_RELAENT, 24)?;
    }
    let appended = if let Some((_, address)) = stub {
        let row = rows.last().ok_or("missing incremental GLOB_DAT")?;
        if !reserved
            || split.is_none()
            || global_rows.is_empty()
            || got.is_none()
            || trailing == 0
            || count == 0
            || long(row) != address
            || word(&row[8..]) != elf::R_X86_64_GLOB_DAT
        {
            return Err("unavailable incremental import slot".into());
        }
        Some(row)
    } else {
        None
    };
    // A forced provider is needed even before an edit adds the
    // first import. Local pointers can still require loader writes.
    // A client with only absolute imported pointers may also lack a GOT.
    let empty_reserve = reserved && split.is_some() && got.is_some() && global_rows.is_empty() && local_count == 0;
    // An export-only DSO can have rebased initializer pointers without
    // any calls or accesses through dispatch tables.
    if (count == 0 || roots_only) && image.entry != 0 && !empty_reserve
        || (trailing > 0 || relatives > 0 && image.entry == 0 && !reserved) && got.is_none() && split.is_none()
    {
        if [got, split, jumps, plt, indirect].iter().any(Option::is_some)
            || !global_rows.is_empty()
            || tls_resolver.is_some()
            || local_count != 0
            || data.is_some_and(|s| s.size == 0)
        {
            return Err("unexpected dispatch without import slots".into());
        }
        return Ok(slots);
    }
    let header = split.or(got).ok_or("missing PLT GOT")?;
    if local_count > got.map_or(0, |s| s.data.len() / 8) {
        return Err("excess local GOT slots".into());
    }
    let global_bytes = (global_rows.len() + local_count + layout.module_words.len()) as u64 * 8;
    let capacity = if reserved && got.is_some() {
        global_bytes.next_multiple_of(16) + tls_spare.unwrap_or_else(|| spare(image))
    } else {
        global_bytes
    };
    // A data-only client can have just GLOB_DAT words, without a PLT
    // or a resolver prefix. Require the exact extent, sites and spare.
    let bare = reserved && split.is_none() && !global_rows.is_empty() && plt.is_none() && jumps.is_none();
    let header_size = if bare {
        capacity
    } else if split.is_some() {
        prefix
    } else {
        prefix + global_bytes
    };
    if !bare && split.is_none() && (!now || reserved)
        || got.is_some_and(|s| s.size == 0)
        || jumps.is_some_and(|s| s.size == 0)
        || data.is_some_and(|s| s.size == 0)
        || indirect.is_some_and(|s| s.size == 0)
        || header.size != header_size
        || split.is_some() && got.map_or(0, |s| s.size) != capacity
    {
        return Err("wrong GOT or relocation table dimensions".into());
    }
    if !bare && (long(header.data) != dynamic.addr || header.data[8..24] != [0; 16]) {
        return Err("wrong PLT GOT prefix".into());
    }
    let protected = image.segments.iter().find(|p| p.kind == elf::PT_GNU_RELRO).ok_or("missing PLT RELRO")?;
    let limit = protected.vaddr.checked_add(protected.memsz).ok_or("RELRO address overflow")?;
    if let Some(reloc) = jumps {
        view.tags.require(elf::DT_JMPREL, reloc.addr)?;
        view.tags.require(elf::DT_PLTREL, u64::from(elf::DT_RELA))?;
        view.tags.require(elf::DT_PLTRELSZ, full_size)?;
        if now {
            if header.addr < protected.vaddr || header.addr + prefix > limit {
                return Err("unprotected immediate PLT slots".into());
            }
        } else if header.addr + 24 < limit {
            return Err("lazy PLT slots inside RELRO".into());
        }
    }
    if let Some(plt) = plt {
        view.tags.require(elf::DT_PLTGOT, header.addr)?;
        let retpoline = plt.entsize == 32 || plt.data.first() == Some(&0xe8);
        let size = if retpoline {
            if ibt || indirect.is_some() || (plt.entsize == 32) == now {
                return Err("inconsistent retpoline profile".into());
            }
            (prefix / 8 - 3) * plt.entsize + if now { 32 } else { 48 }
        } else {
            (prefix / 8 - 2) * 16
        };
        if plt.size != size || (jumps.is_none() && indirect.is_none()) {
            return Err("wrong PLT dimensions".into());
        }
        // GNU ld can reserve a zero PLT entry for a removed GD helper.
        // glibc's lazy resolver rejects R_X86_64_NONE in DT_JMPREL.
        let rows = jumps.map_or(&[][..], |s| s.data);
        let empty = tls_resolver == Some(elf::R_X86_64_PLT32) && rows == [0; 24];
        if empty && (!now || plt.data[16..] != [0; 16] || header.data[24..32] != [0; 8]) {
            return Err("invalid or lazy empty TLS resolver slot".into());
        }
        check_stubs(plt, secure, header, rows, prefix, &mut slots, empty)?;
    } else if jumps.is_some() || indirect.is_some() {
        return Err("missing .plt".into());
    }
    let mut globals = BTreeMap::new();
    if !global_rows.is_empty() || local_count != 0 || empty_reserve {
        let got = got.ok_or("missing .got")?;
        let first = got.addr + if split.is_some() || bare { 0 } else { prefix };
        let end = first + global_bytes;
        if layout.module_words.iter().any(|addr| !(first..end).contains(addr)) {
            return Err("TLS slot outside active GOT".into());
        }
        if reserved && got.data[global_bytes as usize..].iter().any(|&b| b != 0) {
            return Err("nonzero incremental GOT spare".into());
        }
        if first < protected.vaddr || got.addr + got.size > limit {
            return Err("unprotected GLOB_DAT slots".into());
        }
        // With -fno-plt an eliminated helper may leave one empty
        // RELA at the front. Its GOT word can be anywhere in .got.
        let empty = tls_resolver == Some(elf::R_X86_64_GOTPCRELX) && global_rows.first() == Some(&[0; 24]);
        for row in global_rows[usize::from(empty)..].iter().chain(appended) {
            let slot = long(row);
            let symbol = word(&row[12..]) as usize;
            if !(1..=slots.len()).contains(&symbol) {
                return Err("GOT relocation symbol out of bounds".into());
            }
            let tls = view.symbols.data[24 * symbol + 4] & 15 == elf::STT_TLS;
            let kind = if tls { elf::R_X86_64_TPOFF64 } else { elf::R_X86_64_GLOB_DAT };
            let extra = stub.is_some_and(|(_, addr)| addr == slot);
            if word(&row[8..]) != kind
                || long(&row[16..]) != 0
                || (if extra {
                    tls || slot != first + global_bytes.next_multiple_of(16)
                } else {
                    !(first..end).contains(&slot)
                })
                || !slot.is_multiple_of(8)
                || slots[symbol - 1].got.replace(slot).is_some()
                || globals.insert(slot, symbol).is_some()
            {
                return Err(format!("invalid GLOB_DAT or TPOFF64 site at {slot:#x}").into());
            }
            // The loader overwrites this field. Bald can prefill the
            // symbol's PLT address when a call also takes the PLT route.
            let initial = long(&got.data[(slot - got.addr) as usize..]);
            // GNU-mode Bald can prefill a DSO's own definition or IFUNC resolver address.
            // The input-derived export must justify that exact value.
            let record = &view.symbols.data[24 * symbol..];
            let own = matches!(record[4] & 15, elf::STT_OBJECT | elf::STT_FUNC | elf::STT_GNU_IFUNC)
                && record[6..8] != [0; 2]
                && long(&record[8..]) == initial;
            if initial != 0 && !own && (tls || Some(initial) != slots[symbol - 1].plt) {
                return Err(format!("wrong GLOB_DAT or TPOFF64 initial value at {slot:#x}").into());
            }
        }
        if empty {
            // The dimension check and distinct sites leave exactly one
            // unused aligned word. Neither the loader nor a stub uses it.
            let slot = (first..end).step_by(8).find(|s| !globals.contains_key(s)).ok_or("missing TLS resolver word")?;
            if long(&got.data[(slot - got.addr) as usize..]) != 0 {
                return Err("nonzero unused TLS resolver word".into());
            }
        }
    }
    if let Some((pc, slot)) = stub {
        let row = *globals.get(&slot).ok_or("missing GLOB_DAT for incremental call stub")?;
        if slots[row - 1].plt.replace(pc).is_some() {
            return Err("duplicate incremental call target".into());
        }
    }
    // GNU ld can share an eager GOT slot with a jump stub when
    // the same function is both called and taken by address.
    if let Some(section) = indirect {
        for (i, stub) in section.data.chunks_exact(section.entsize as usize).enumerate() {
            let entry = section.addr + section.entsize * i as u64;
            let slot = if ibt {
                ibt_slot(stub, entry)?
            } else {
                if stub[..2] != [0xff, 0x25] || stub[6..] != [0x66, 0x90] {
                    return Err("invalid PLT GOT stub".into());
                }
                rip(entry + 6, &stub[2..])
            };
            let &symbol = globals.get(&slot).ok_or("PLT GOT stub targets a non-GLOB_DAT slot")?;
            if slots[symbol - 1].plt.replace(entry).is_some() {
                return Err("invalid or duplicate PLT GOT stub".into());
            }
        }
    }
    Ok(slots)
}

/// A DSO that uses GD or LD may have a single undefined helper.
/// Check its PLT path through the same parser as ordinary imports.
pub fn helper(view: &dynamic::Tables<'_>) -> Result<u64, ReadError> {
    let plt = view.section(b".plt").ok_or("missing TLS helper PLT")?;
    let got = view.section(b".got.plt").ok_or("missing TLS helper GOT")?;
    let rows = view.section(b".rela.plt").ok_or("missing TLS helper relocation")?;
    if plt.entsize != 16 || plt.size != 32 || got.size != 32 || rows.size != 24 {
        return Err("wrong TLS helper dispatch dimensions".into());
    }
    let mut slots = [Slots::default()];
    check_stubs(plt, None, got, rows.data, 32, &mut slots, false)?;
    slots[0].plt.ok_or_else(|| "missing __tls_get_addr stub".into())
}

fn check_stubs(
    plt: Section<'_>,
    secure: Option<Section<'_>>,
    got: Section<'_>,
    reloc: &[u8],
    prefix: u64,
    slots: &mut [Slots],
    empty: bool,
) -> Result<(), ReadError> {
    let first = &plt.data[..16];
    let retpoline = plt.entsize == 32 || first[0] == 0xe8;
    if !retpoline
        && (first[..2] != [0xff, 0x35]
            || rip(plt.addr + 6, &first[2..]) != got.addr + 8
            || first[6..8] != [0xff, 0x25]
            || rip(plt.addr + 12, &first[8..]) != got.addr + 16
            || (first[12..] != [0x90; 4] && first[12..] != [0x0f, 0x1f, 0x40, 0]))
    {
        return Err("wrong PLT resolver entry".into());
    }
    if secure.is_some_and(|s| empty || s.size != plt.size - 16) {
        return Err("wrong split PLT dimensions".into());
    }
    if empty {
        return Ok(());
    }
    let mut jumps = BTreeMap::new();
    let mut symbols = BTreeSet::new();
    for (index, row) in reloc.as_chunks::<24>().0.iter().enumerate() {
        let address = long(row);
        let symbol = word(&row[12..]) as usize;
        if word(&row[8..]) != elf::R_X86_64_JUMP_SLOT
            || long(&row[16..]) != 0
            || !(1..=slots.len()).contains(&symbol)
            || !symbols.insert(symbol)
            || !(got.addr + 24..got.addr + prefix).contains(&address)
            || !address.is_multiple_of(8)
            || jumps.insert(address, (index, symbol)).is_some()
        {
            return Err(format!("invalid JUMP_SLOT record {index}").into());
        }
    }
    if retpoline {
        return check_retpoline(plt, got, jumps, slots);
    }
    if let Some(calls) = secure {
        return check_split(calls, plt, got, jumps, slots);
    }
    for (i, stub) in plt.data.as_chunks::<16>().0.iter().enumerate().skip(1) {
        let entry = plt.addr + 16 * i as u64;
        let (slot, pushed) = decode(stub, entry, plt.addr).ok_or("invalid PLT stub")?;
        let (index, symbol) = jumps.remove(&slot).ok_or("PLT jump has no unique JUMP_SLOT")?;
        if pushed != index || long(&got.data[(slot - got.addr) as usize..]) != entry + 6 {
            return Err(format!("wrong lazy PLT dispatch at {entry:#x}").into());
        }
        slots[symbol - 1].plt = Some(entry);
    }
    Ok(())
}

// Each call entry names its own GOT word. That word initially points to
// an ENDBR64 landing pad in the lazy PLT. Recover both links rather than
// assuming that the order of either table matches the relocation order.
fn check_split(
    calls: Section<'_>,
    lazy: Section<'_>,
    got: Section<'_>,
    mut jumps: BTreeMap<u64, (usize, usize)>,
    slots: &mut [Slots],
) -> Result<(), ReadError> {
    for (i, stub) in calls.data.as_chunks::<16>().0.iter().enumerate() {
        let entry = calls.addr.checked_add(16 * i as u64).ok_or("split PLT overflow")?;
        let slot = ibt_slot(stub, entry)?;
        let (index, symbol) = jumps.remove(&slot).ok_or("split PLT jump has no unique JUMP_SLOT")?;
        let target = long(&got.data[(slot - got.addr) as usize..]);
        let offset = target.checked_sub(lazy.addr).ok_or("lazy PLT address below table")?;
        let row = usize::try_from(offset / 16).map_err(|_| "lazy PLT offset overflow")?;
        let resolver = lazy.data.as_chunks::<16>().0.get(row).ok_or("lazy PLT address outside table")?;
        if offset == 0
            || !offset.is_multiple_of(16)
            || resolver[..5] != [0xf3, 0x0f, 0x1e, 0xfa, 0x68]
            || word(&resolver[5..]) as usize != index
            || resolver[9] != 0xe9
            || rip(target.checked_add(14).ok_or("lazy PLT overflow")?, &resolver[10..]) != lazy.addr
            || resolver[14..] != [0x66, 0x90]
        {
            return Err(format!("wrong lazy PLT dispatch at {target:#x}").into());
        }
        slots[symbol - 1].plt = Some(entry);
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

#[test]
fn absolute_pointer_batches_have_exact_members() {
    let row = |kind: u32| {
        let mut bytes = [0u8; 24];
        bytes[..8].copy_from_slice(&0x1000u64.to_le_bytes());
        bytes[8..12].copy_from_slice(&kind.to_le_bytes());
        bytes[12..16].copy_from_slice(&7u32.to_le_bytes());
        bytes
    };
    let p = row(elf::R_X86_64_64);
    let g = row(elf::R_X86_64_GLOB_DAT);
    let c = row(elf::R_X86_64_COPY);
    let i = row(elf::R_X86_64_IRELATIVE);
    let check = |rows: &[[u8; 24]], tail, lld| pointers(rows, BTreeMap::from([(0x1000, (7, 0, 1))]), tail, lld);
    assert!(check(&[p, g], 0, true).unwrap());
    assert!(!check(&[g, c, p, i], 1, false).unwrap());
    assert!(check(&[p, g], 0, false).is_err());
    assert!(check(&[c, p, g], 0, true).is_err()); // same destination
    let mut separate = c;
    separate[..8].copy_from_slice(&0x2000u64.to_le_bytes());
    assert!(check(&[p, g, separate], 0, true).unwrap());
    assert!(check(&[p, g, i], 1, true).is_err());
    assert!(check(&[g], 0, true).is_err());
    assert!(check(&[p, p, g], 0, true).is_err());
}

fn ibt_slot(stub: &[u8], entry: u64) -> Result<u64, ReadError> {
    if stub[..6] != [0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x25] || stub[10..] != [0x66, 0x0f, 0x1f, 0x44, 0, 0] {
        return Err("invalid split PLT entry".into());
    }
    Ok(rip(entry.checked_add(10).ok_or("split PLT overflow")?, &stub[6..]))
}

// Both policies enter a common thunk that returns via r11. Lazy
// entries must additionally push the index of their own relocation.
fn check_retpoline(
    plt: Section<'_>,
    got: Section<'_>,
    mut jumps: BTreeMap<u64, (usize, usize)>,
    slots: &mut [Slots],
) -> Result<(), ReadError> {
    let lazy = plt.entsize == 32;
    let size = if lazy { 48 } else { 32 };
    let first = plt.data.get(..size).ok_or("short retpoline PLT")?;
    let thunk = plt.addr + size as u64 - 16;
    let mut call = first;
    if lazy {
        if first[..2] != [0xff, 0x35]
            || rip(plt.addr + 6, &first[2..]) != got.addr + 8
            || first[6..9] != [0x4c, 0x8b, 0x1d]
            || rip(plt.addr + 13, &first[9..]) != got.addr + 16
        {
            return Err("wrong retpoline PLT resolver slots".into());
        }
        call = &first[13..];
    }
    let spin = plt.addr + if lazy { 18 } else { 5 };
    if call[0] != 0xe8
        || rip(spin, &call[1..]) != thunk
        || call[5..12] != [0xf3, 0x90, 0x0f, 0xae, 0xe8, 0xeb, 0xf9]
        || call[12..call.len() - 16].iter().any(|b| *b != 0xcc)
        || first[size - 16..size - 11] != [0x4c, 0x89, 0x1c, 0x24, 0xc3]
        || first[size - 11..] != [0xcc; 11]
    {
        return Err("wrong retpoline PLT thunk".into());
    }
    for (i, s) in plt.data[size..].chunks_exact(plt.entsize as usize).enumerate() {
        let entry = plt.addr + size as u64 + plt.entsize * i as u64;
        let slot = rip(entry + 7, &s[3..]);
        let (index, symbol) = jumps.remove(&slot).ok_or("retpoline PLT GOT destination")?;
        let init = long(&got.data[(slot - got.addr) as usize..]);
        if s[..3] != [0x4c, 0x8b, 0x1d]
            || rip(entry + 12, &s[8..]) != if lazy { thunk } else { plt.addr }
            || if lazy {
                init != entry + 17
                    || s[7] != 0xe8
                    || s[12] != 0xe9
                    || rip(entry + 17, &s[13..]) != spin
                    || s[17] != 0x68
                    || word(&s[18..]) as usize != index
                    || s[22] != 0xe9
                    || rip(entry + 27, &s[23..]) != plt.addr
                    || s[27..] != [0xcc; 5]
            } else {
                init != 0 || s[7] != 0xe9 || s[12..] != [0xcc; 4]
            }
        {
            return Err("wrong retpoline PLT dispatch".into());
        }
        slots[symbol - 1].plt = Some(entry);
    }
    if !jumps.is_empty() {
        return Err("missing retpoline PLT entry".into());
    }
    Ok(())
}
