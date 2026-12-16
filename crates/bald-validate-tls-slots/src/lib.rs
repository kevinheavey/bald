//! Checks of TLS descriptor stubs and the loader's module/offset word pairs.
#![forbid(unsafe_code)]

use bald_validate_elf::{ReadError, Section};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

fn long(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

fn rip(code: &[u8], place: u64) -> Option<u64> {
    let displacement = i32::from_le_bytes(code[..4].try_into().ok()?);
    place.checked_add(4)?.checked_add_signed(i64::from(displacement))
}

// The second PLT entry has ENDBR64 and the same link_map push as
// PLT0. Its final jump must use the dedicated TLS resolver word.
pub fn resolver(plt: Section<'_>, header: u64, got: u64) -> bool {
    let b = plt.data;
    plt.addr.checked_add(32).is_some()
        && header.checked_add(16).is_some()
        && b.len() == 32
        && b[..2] == [0xff, 0x35]
        && rip(&b[2..], plt.addr + 2) == Some(header + 8)
        && b[6..8] == [0xff, 0x25]
        && rip(&b[8..], plt.addr + 8) == Some(header + 16)
        && (b[12..16] == [0x90; 4] || b[12..16] == [0x0f, 0x1f, 0x40, 0])
        && resolver_stub(&b[16..], plt.addr + 16, header, got)
}

pub fn resolver_stub(b: &[u8], address: u64, header: u64, got: u64) -> bool {
    address.checked_add(16).is_some()
        && header.checked_add(8).is_some()
        && b.len() == 16
        && b[..6] == [0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x35]
        && rip(&b[6..], address + 6) == Some(header + 8)
        && b[10..12] == [0xff, 0x25]
        && rip(&b[12..], address + 12) == Some(got)
}

#[cfg(kani)]
#[kani::proof]
fn descriptor_resolver_reaches_the_link_map_and_exact_resolver_word() {
    let (address, header, got, push, jump): (u64, u64, u64, i32, i32) = kani::any();
    let mut stub = [0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x35, 0, 0, 0, 0, 0xff, 0x25, 0, 0, 0, 0];
    stub[6..10].copy_from_slice(&push.to_le_bytes());
    stub[12..].copy_from_slice(&jump.to_le_bytes());
    let valid = resolver_stub(&stub, address, header, got);
    let at = i128::from(address);
    let word = i128::from(header) + 8;
    assert_eq!(
        valid,
        at + 16 <= i128::from(u64::MAX)
            && word <= i128::from(u64::MAX)
            && at + 10 + i128::from(push) == word
            && at + 16 + i128::from(jump) == i128::from(got)
    );
    kani::cover!(valid && push < 0 && jump > 0, "backward push and forward resolver");
}

/// LLD may intersperse module pairs with ordinary GLOB_DAT slots.
/// Imported GD pairs use the same dynamic symbol for both writes.
/// Symbol zero uses the module's own ID and a literal second word,
/// zero for LD or a script-local GD offset checked during binding.
#[derive(Default)]
pub struct Modules {
    pub entries: BTreeMap<(usize, u64), u64>,
    pub words: BTreeSet<u64>,
    pub writes: usize,
}

pub fn module(row: &[u8; 24]) -> bool {
    matches!(long(&row[8..]) as u32, elf::R_X86_64_DTPMOD64 | elf::R_X86_64_DTPOFF64)
}

pub fn read(got: Section<'_>, rows: &[[u8; 24]], local_extent: u64) -> Result<Modules, ReadError> {
    let mut modules = Modules::default();
    let mut iter = rows.iter();
    while let Some(row) = iter.next() {
        if !module(row) {
            continue;
        }
        let slot = long(row);
        let info = long(&row[8..]);
        let sym = (info >> 32) as usize;
        let offset = slot.checked_sub(got.addr).ok_or("TLS pair below GOT")?;
        let offset = usize::try_from(offset).map_err(|_| "TLS pair offset overflow")?;
        let pair = got.data.get(offset..).and_then(|d| d.get(..16)).ok_or("TLS pair outside GOT")?;
        slot.checked_add(16).ok_or("TLS pair overflow")?;
        let dtpoff = long(&pair[8..]);
        if !slot.is_multiple_of(8)
            || long(pair) != 0
            || dtpoff != 0 && (sym != 0 || dtpoff >= local_extent)
            || info as u32 != elf::R_X86_64_DTPMOD64
            || long(&row[16..]) != 0
            || !modules.words.insert(slot)
            || !modules.words.insert(slot + 8)
            || modules.entries.insert((sym, dtpoff), slot).is_some()
        {
            return Err("invalid dynamic TLS module pair".into());
        }
        modules.writes += 1;
        if sym != 0 {
            let next = iter.next().ok_or("missing GD offset")?;
            if long(next) != slot + 8
                || long(&next[8..]) != (info & !u64::from(u32::MAX)) | u64::from(elf::R_X86_64_DTPOFF64)
                || long(&next[16..]) != 0
            {
                return Err("mismatched TLS module and offset".into());
            }
            modules.writes += 1;
        }
    }
    Ok(modules)
}

/// The unrelaxed descriptor address must feed the call through RAX.
/// The field pass checks all bytes except the displacement unchanged.
pub fn descriptor(code: &[u8], r: &bald_validate_elf::Rela) -> bool {
    let Some(prefix) = usize::try_from(r.offset).ok().and_then(|at| code.get(..at)) else {
        return false;
    };
    match r.kind {
        34 => prefix.ends_with(&[0x48, 0x8d, 5]),
        45 => prefix.ends_with(&[0xd5, 8, 0x8d, 5]),
        48 | 51 => prefix.len() >= if r.kind == 48 { 5 } else { 6 } && prefix.ends_with(&[0x8d, 5]),
        _ => false,
    }
}

/// Verify the loader tags and table shape for a single-word offset or
/// a two-word descriptor before binding individual symbol rows.
pub fn singles<'a>(
    view: &mut bald_validate_elf::dynamic::Tables<'a>,
    header: Section<'a>,
    got: Section<'a>,
    limit: u64,
    lld: bool,
) -> Result<(u32, Section<'a>, u64, u64), ReadError> {
    if header.data[24..].iter().any(|&b| b != 0) {
        return Err("nonzero initial TLS descriptor".into());
    }
    let descriptor = view.section(b".rela.plt").is_some();
    let (kind, reloc, start, stride) = if descriptor {
        let plt = view.section(b".plt").ok_or("missing TLSDESC resolver")?;
        let rel = view.section(b".rela.plt").unwrap();
        if view.section(b".rela.dyn").is_some()
            || got.size != 8
            || header.addr + 24 != limit
            || header.size != 24 + rel.size / 24 * 16
            || !resolver(plt, header.addr, got.addr)
        {
            return Err("invalid TLSDESC resolver or table".into());
        }
        view.tags.require(elf::DT_TLSDESC_PLT, plt.addr + 16)?;
        view.tags.require(elf::DT_TLSDESC_GOT, got.addr)?;
        view.tags.require(elf::DT_PLTGOT, header.addr)?;
        view.tags.require(elf::DT_JMPREL, rel.addr)?;
        view.tags.require(elf::DT_PLTRELSZ, rel.size)?;
        view.tags.require(elf::DT_PLTREL, u64::from(elf::DT_RELA))?;
        (elf::R_X86_64_TLSDESC, rel, header.addr + 24, 16)
    } else {
        let rel = view.section(b".rela.dyn").ok_or("missing TLS slot records")?;
        // LLD places descriptors directly in the protected GOT with
        // eager .rela.dyn writes and no lazy resolver or PLT tags.
        let eager = lld && rel.data.get(8..12) == Some(&elf::R_X86_64_TLSDESC.to_le_bytes());
        let stride = if eager { 16 } else { 8 };
        if view.section(b".plt").is_some() || header.size != 24 || got.size != rel.size / 24 * stride {
            return Err("invalid initial-exec TLS table".into());
        }
        if !eager {
            view.tags.require(elf::DT_FLAGS, u64::from(elf::DF_STATIC_TLS))?;
        }
        view.tags.require(elf::DT_RELA, rel.addr)?;
        view.tags.require(elf::DT_RELASZ, rel.size)?;
        view.tags.require(elf::DT_RELAENT, 24)?;
        (if eager { elf::R_X86_64_TLSDESC } else { elf::R_X86_64_TPOFF64 }, rel, got.addr, stride)
    };
    Ok((kind, reloc, start, stride))
}

#[cfg(test)]
mod tests {
    use super::{Section, read};
    fn row(site: u64, symbol: u32, kind: u32) -> [u8; 24] {
        let mut bytes = [0u8; 24];
        bytes[..8].copy_from_slice(&site.to_le_bytes());
        bytes[8..12].copy_from_slice(&kind.to_le_bytes());
        bytes[12..16].copy_from_slice(&symbol.to_le_bytes());
        bytes
    }

    #[test]
    fn interleaved_pairs_require_both_words_of_the_same_import() {
        let got = Section {
            name: b".got",
            kind: 1,
            addr: 0x1000,
            size: 48,
            flags: 3,
            offset: 0,
            link: 0,
            info: 0,
            align: 8,
            entsize: 0,
            data: &[0; 48],
        };
        let rows = [row(0x1000, 0, 16), row(0x1010, 1, 6), row(0x1018, 2, 16), row(0x1020, 2, 17), row(0x1028, 3, 6)];
        let modules = read(got, &rows, 0).unwrap();
        assert_eq!(modules.writes, 3);
        assert_eq!(modules.entries[&(0, 0)], 0x1000);
        assert_eq!(modules.entries[&(2, 0)], 0x1018);
        assert_eq!(modules.words, [0x1000, 0x1008, 0x1018, 0x1020].into());
        for (index, change) in [
            (2, row(0x1008, 2, 16)),
            (2, row(0x1028, 2, 16)),
            (3, row(0x1020, 3, 17)),
            (3, row(0x1028, 2, 17)),
            (1, row(0x1008, 0, 17)),
        ] {
            let mut damaged = rows;
            damaged[index] = change;
            assert!(read(got, &damaged, 0).is_err());
        }
        for place in [0, 8, 24, 32] {
            let mut changed = [0; 48];
            changed[place] = 1;
            assert!(read(Section { data: &changed, ..got }, &rows, 0).is_err());
        }
        let mut words = [0u8; 64];
        words[56] = 24;
        let mut mixed = rows.to_vec();
        mixed.insert(1, row(0x1030, 0, 16));
        let got = Section { size: 64, data: &words, ..got };
        let plan = read(got, &mixed, 32).unwrap();
        assert_eq!(plan.writes, 4);
        assert_eq!(plan.entries[&(0, 24)], 0x1030);
        assert!(read(got, &mixed, 24).is_err());
        for place in [8, 32, 48] {
            let mut duplicate = words;
            duplicate[place] = 24;
            assert!(read(Section { data: &duplicate, ..got }, &mixed, 32).is_err());
        }
    }
}
