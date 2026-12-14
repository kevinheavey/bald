//! A growing TLS template in a hosted GNU PIE or shared library can move
//! downwards from the end of the GOT reservation. Preserve only the now-inactive template
//! prefix and the successive tail allocations. Active words and references
//! are still checked against the current objects, not this history.
use crate::{Elf, Error, LOAD, Segment, Unsupported, end, required, unique};

const SPARE: u64 = 16384;
type PointerTable = (u64, Box<[u8]>);

pub struct Template {
    load: Segment,
    prefix: std::sync::Arc<[u8]>,
    got: u64,
    capacity: u64,
    protected: Option<(u64, u64)>,
    pointers: Option<PointerTable>,
    tail: Box<[u8]>,
    active: usize,
}

pub struct Transfer {
    pub retired: (u64, u64),
    pub spare: u64,
    pub tail: u64,
}

fn range(image: &[u8], offset: u64, limit: u64) -> Result<&[u8], Error> {
    let a = usize::try_from(offset).map_err(|_| "TLS file offset overflow")?;
    let b = usize::try_from(limit).map_err(|_| "TLS file offset overflow")?;
    image.get(a..b).ok_or("bad TLS storage range".into())
}

pub fn retain(elf: &Elf<'_>, image: &[u8]) -> Result<Option<Template>, Error> {
    let (Some(tls), Some(got), Some(init)) =
        (unique(elf, b".tdata")?, unique(elf, b".got")?, unique(elf, b".init_array")?)
    else {
        return Ok(None);
    };
    let Some(load) = elf.segments.iter().find(|p| p.kind == LOAD && p.vaddr == tls.addr) else {
        return Ok(None);
    };
    if load.offset != tls.offset
        || init.addr <= tls.addr
        || init.addr >= got.addr
        || end(got.offset, got.size)? > end(load.offset, load.filesz)?
        || got.size < SPARE
    {
        return Ok(None);
    }
    let prefix = range(image, load.offset, init.offset)?;
    if prefix.get(tls.data.len()..).is_none_or(|gap| gap.iter().any(|&b| b != 0)) {
        return Ok(None);
    }
    Ok(Some(Template {
        load: *load,
        prefix: prefix.into(),
        got: got.addr,
        capacity: got.size,
        protected: unique(elf, b".data.rel.ro")?.map(|s| (s.addr, s.size)),
        pointers: pointers(elf)?,
        tail: Box::default(),
        active: 0,
    }))
}

// Only a whole table that can fit in the reserve is eligible for transfer.
fn pointers(elf: &Elf<'_>) -> Result<Option<PointerTable>, Error> {
    Ok(unique(elf, b".data.rel.ro")?
        .filter(|s| s.size <= SPARE + (s.size / 4).next_multiple_of(16))
        .map(|s| (s.offset, s.data.into())))
}

impl Template {
    pub fn retired_pointers(&self, section: &crate::Section<'_>) -> bool {
        self.protected == Some((section.addr, section.size))
            && self
                .pointers
                .as_ref()
                .is_some_and(|(offset, bytes)| *offset == section.offset && bytes.as_ref() == section.data)
    }

    /// Keep the next candidate separate until all checks on this link succeed.
    pub fn next(&self, elf: &Elf<'_>, image: &[u8]) -> Result<Option<Self>, Error> {
        let Some(got) = unique(elf, b".got")? else { return Ok(None) };
        let Some(tls) = unique(elf, b".tdata")? else { return Ok(None) };
        if tls.addr < got.addr {
            return retain(elf, image);
        }
        if got.addr != self.got || got.size > self.capacity || self.capacity - got.size > SPARE {
            return Ok(None);
        }
        let tail = range(image, end(got.offset, got.size)?, end(got.offset, self.capacity)?)?;
        Ok(Some(Self {
            load: self.load,
            prefix: self.prefix.clone(),
            got: self.got,
            capacity: self.capacity,
            protected: self.protected,
            pointers: pointers(elf)?,
            tail: tail.into(),
            active: tls.data.len(),
        }))
    }
}

pub fn transfer(elf: &Elf<'_>, image: &[u8], old: Option<&Template>) -> Result<Option<Transfer>, Error> {
    let Some(tls) = unique(elf, b".tdata")? else { return Ok(None) };
    let Some(got) = unique(elf, b".got")? else { return Ok(None) };
    if tls.addr < got.addr {
        return Ok(None);
    }
    let old = old.ok_or_else(|| Unsupported("moved hosted TLS requires checked prior storage".into()))?;
    let p = old.load;
    let init = required(elf, b".init_array")?;
    if !elf.segments.iter().any(|s| {
        s.kind == LOAD
            && s.vaddr == p.vaddr
            && s.offset == p.offset
            && s.memsz == p.memsz
            && s.filesz == p.filesz
            && s.flags == p.flags
            && s.align == p.align
    }) || init.addr != end(p.vaddr, old.prefix.len() as u64)?
        || init.offset != end(p.offset, old.prefix.len() as u64)?
        || range(image, p.offset, init.offset)? != old.prefix.as_ref()
    {
        return Err("changed retired hosted TLS prefix".into());
    }
    let consumed = old.capacity.checked_sub(got.size).ok_or("GOT grew after TLS move")?;
    let spare = SPARE.checked_sub(consumed).ok_or("TLS overlaps active GOT words")?;
    if got.addr != old.got
        || end(got.addr, got.size)? != tls.addr
        || end(got.offset, got.size)? != tls.offset
        || unique(elf, b".data.rel.ro")?.map(|s| (s.addr, s.size)) != old.protected
        || tls.size != tls.data.len() as u64
        || tls.size == 0
        || tls.size > consumed
    {
        return Err("invalid hosted TLS transfer".into());
    }
    // Protected pointers keep their independently rounded quarter-sized
    // allowance. Only the ordinary 16 KiB reserve can fund this transfer.
    // The pointer contents are checked against current inputs on each link.
    let extra = old.protected.map_or(0, |(_, size)| (size / 4).next_multiple_of(16));
    let spare = end(spare, extra)?;
    let tail = range(image, tls.offset, end(got.offset, old.capacity)?)?;
    let old_start = tail.len().checked_sub(old.tail.len()).ok_or("TLS storage moved backwards")?;
    // A patch in the current slot can rewrite its active template. A
    // fresh allocation cannot overwrite any byte of the retired slots.
    let active = tls.data.len();
    let retained = old_start.max(active);
    if old_start == 0 && active > old.active
        || old_start != 0 && old_start < active
        || tail.get(active..retained).is_none_or(|gap| gap.iter().any(|&b| b != 0))
        || tail[retained..] != old.tail[retained - old_start..]
    {
        return Err("changed retired hosted TLS tail".into());
    }
    Ok(Some(Transfer { retired: (p.vaddr, old.prefix.len() as u64), spare, tail: consumed - tls.size }))
}

#[cfg(test)]
mod tests {
    use super::{Elf, Error, LOAD, SPARE, Segment, retain, transfer};
    use crate::Section;

    const GOT: usize = 32;
    const END: usize = GOT + 16 + SPARE as usize;

    // Only the part of the protected PT_LOAD consumed by transfer().
    // Current input bytes, alignment, and GOT contents are checked separately.
    fn template(image: &[u8], consumed: usize, size: usize) -> Elf<'_> {
        let section = |name: &'static [u8], offset: usize, len: usize| Section {
            name,
            offset: offset as u64,
            addr: offset as u64 + 0x4000,
            data: &image[offset..offset + len],
            size: len as u64,
            kind: 1,
            flags: 3,
            align: 8,
            entsize: 0,
            link: 0,
            info: 0,
        };
        Elf {
            kind: 3,
            entry: 0,
            phoff: 0,
            symbols: vec![],
            relas: vec![],
            segments: vec![Segment {
                kind: LOAD,
                offset: 0,
                vaddr: 0x4000,
                filesz: END as u64,
                memsz: END as u64,
                align: 4096,
                flags: 6,
            }],
            sections: vec![
                section(b".tdata", if consumed == 0 { 0 } else { END - consumed }, size),
                section(b".init_array", 16, 8),
                section(b".got", GOT, END - GOT - consumed),
            ],
        }
    }

    #[test]
    fn protected_pointers_keep_their_separate_spare() {
        let mut data = vec![0; END];
        data[24..32].fill(5);
        let protected = |consumed, size| {
            let mut elf = template(&data, consumed, size);
            let init = elf.sections[1];
            elf.sections.push(Section {
                name: b".data.rel.ro",
                addr: init.addr + 8,
                offset: init.offset + 8,
                data: &data[24..32],
                ..init
            });
            elf
        };
        let old = retain(&protected(0, 12), &data).unwrap().unwrap();
        let mut edit = protected(32, 28);
        let t = transfer(&edit, &data, Some(&old)).unwrap().unwrap();
        assert_eq!(t.spare, SPARE - 32 + 16);
        edit.sections.last_mut().unwrap().size = 0;
        assert!(matches!(transfer(&edit, &data, Some(&old)), Err(Error::Malformed(_))));
        assert!(transfer(&template(&data, 32, 28), &data, Some(&old)).is_err());
    }

    #[test]
    fn transfers_require_prior_bytes_and_do_not_consume_active_words() {
        let mut data = vec![0; END];
        data[..12].fill(1);
        let cold = retain(&template(&data, 0, 12), &data).unwrap().unwrap();
        data[END - 32..END - 4].fill(2);
        let grown = template(&data, 32, 28);
        assert!(matches!(transfer(&grown, &data, None), Err(Error::Unsupported(_))));
        let t = transfer(&grown, &data, Some(&cold)).unwrap().unwrap();
        assert_eq!((t.retired, t.spare), ((0x4000, 16), SPARE - 32));
        let prior = cold.next(&grown, &data).unwrap().unwrap();

        // Same-slot patch, then a disjoint transfer leaving both old
        // templates intact. Skipping the growth step loses its evidence.
        data[END - 32] = 3;
        let patch = template(&data, 32, 28);
        transfer(&patch, &data, Some(&prior)).unwrap().unwrap();
        let prior = prior.next(&patch, &data).unwrap().unwrap();
        data[END - 48..END - 36].fill(4);
        let check = |bytes: &[u8], spent, size| transfer(&template(bytes, spent, size), bytes, Some(&prior));
        let t = check(&data, 48, 12).unwrap().unwrap();
        assert_eq!((t.spare, t.tail), (SPARE - 48, 36));
        assert!(transfer(&template(&data, 48, 12), &data, Some(&cold)).is_err());
        assert!(check(&data, 48, 17).is_err()); // overlaps the old slot
        assert!(check(&data, 24, 12).is_err()); // reclaims a retired suffix
        assert!(check(&data, SPARE as usize + 8, 12).is_err()); // consumes GOT
        for at in [0, 15, END - 36, END - 32, END - 1] {
            data[at] ^= 1;
            assert!(matches!(check(&data, 48, 12), Err(Error::Malformed(_))), "{at}");
            data[at] ^= 1;
        }
    }
}
