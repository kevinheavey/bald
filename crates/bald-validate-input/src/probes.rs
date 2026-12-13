//! SystemTap probe descriptors in libstdc++.a contain two pointer
//! relocations apiece. The ordinary field check verifies their values
//! and all other bytes once the probe and base addresses are known.
use bald_validate_elf::Elf;

pub(super) fn check(obj: &Elf<'_>, index: usize) -> Result<(), &'static str> {
    let s = obj.sections[index];
    let mut fields: Vec<_> = obj.relas.iter().filter(|r| r.section == index).collect();
    fields.sort_by_key(|r| r.offset);
    let mut fields = fields.into_iter();
    let mut offset = 0;
    while offset < s.data.len() {
        let data = &s.data[offset..];
        if data.len() < 44
            || data[..4] != 8u32.to_le_bytes()
            || data[8..12] != 3u32.to_le_bytes()
            || &data[12..20] != b"stapsdt\0"
            || data[20..44] != [0; 24]
        {
            return Err("unrecognized SystemTap note header or semaphore");
        }
        let size = u32::from_le_bytes(data[4..8].try_into().unwrap()) as usize;
        let end = 20 + size;
        let next = end.next_multiple_of(4);
        let strings = data.get(44..end).and_then(|b| b.strip_suffix(&[0])).ok_or("short SystemTap descriptor")?;
        let mut parts = strings.split(|b| *b == 0);
        if parts.next().is_none_or(|p| p.is_empty())
            || parts.next().is_none_or(|p| p.is_empty())
            || parts.count() != 1
            || data.get(end..next).is_none_or(|pad| pad.iter().any(|b| *b != 0))
        {
            return Err("invalid SystemTap provider, name, arguments or padding");
        }
        let site = fields.next().ok_or("missing SystemTap site")?;
        let base = fields.next().ok_or("missing SystemTap base")?;
        let code = obj.symbols[site.symbol];
        let anchor = obj.symbols[base.symbol];
        if site.kind != 1
            || site.offset != (offset + 20) as u64
            || (code.kind, code.bind, code.value) != (3, 0, 0)
            || !obj
                .sections
                .get(code.section)
                .is_some_and(|s| s.flags & 6 == 6 && site.addend >= 0 && (site.addend as u64) < s.size)
            || base.kind != 1
            || base.offset != (offset + 28) as u64
            || base.addend != 0
            || anchor.name != b"_.stapsdt.base"
            || (anchor.value, anchor.bind, anchor.vis) != (0, 2, 2)
            || !obj
                .sections
                .get(anchor.section)
                .is_some_and(|s| s.name == b".stapsdt.base" && s.data == [0] && s.flags == 0x202)
        {
            return Err("unexpected SystemTap relocation");
        }
        offset += next;
    }
    if fields.next().is_some() {
        return Err("extra SystemTap relocation");
    }
    Ok(())
}
