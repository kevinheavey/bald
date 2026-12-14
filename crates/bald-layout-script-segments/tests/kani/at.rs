// A selected GNU LOAD with one file-backed member. Start at the
// evaluated AT expression and the file cursor past the header table.
// Headers are charged at physical placement, then mapped by rewinding
// over the first section in final PHDR construction.
#[kani::proof]
#[kani::unwind(3)]
fn at_load_preserves_header_distance_and_rejects_wrap() {
    use bald_elf_types::{Arch, PT_LOAD};
    use bald_layout_script_phdr::bases::{Physical, header_rewind};

    let (elf32, filehdr, phdrs): (bool, bool, bool) = kani::any();
    let (at, min, addr, request, size): (u64, u64, u64, u64, u64) = kani::any();
    let arch = if elf32 { Arch::X86 } else { Arch::X86_64 };
    let ehdr = if elf32 { 52 } else { 64 };
    kani::assume(min >= ehdr + if elf32 { 32 } else { 56 });
    kani::assume(size > 0 && size <= u64::MAX - addr);

    // The least congruent file position and its mapped header origin.
    let align = 1u64 << (kani::any::<u8>() & 63);
    let pad = addr.wrapping_sub(min) & (align - 1);
    kani::assume(pad <= u64::MAX - min);
    let nominal = min + pad;
    let origin = if filehdr {
        0
    } else if phdrs {
        ehdr
    } else {
        nominal
    };
    let prefix = nominal - origin;
    let exact = u128::from(at) + u128::from(prefix);

    let physical = Physical::evaluated(at, arch, filehdr, phdrs);
    let mut member = section(b"", SHF_ALLOC, SHT_PROGBITS, size, 1, addr);
    member.lma = Lma::new(request);
    let mut segment = super::Segment {
        flags: 0,
        first: 0,
        last: 0,
        vaddr: addr,
        paddr: request,
        offset: super::congruent(min, addr, align),
        filesz: 0,
        memsz: 0,
        align: 1,
    };
    // AT expressions are indexed by LOAD. A different LOAD can have
    // its own AT (with independent header flags), or no AT at all.
    let (pair, second, present): (bool, bool, bool) = kani::any();
    let other: u64 = kani::any();
    let neighbor = present.then_some(Physical::evaluated(other, arch, kani::any(), kani::any()));
    let (bases, index) = if pair && second { ([neighbor, Some(physical)], 1) } else { ([Some(physical), neighbor], 0) };
    let mut cursor = super::load_cursor(&mut segment, addr, false, &bases[..1 + usize::from(pair)], index);
    let initial = cursor;
    let file = declared_offset(&mut member, &mut cursor, segment.paddr, segment.offset).unwrap();

    // Placement uses modular addresses. Even a requested LMA above a
    // wrapped start cannot mask overflow: the file gap grows equally,
    // leaving insufficient physical space to rewind below the section.
    let start = (exact as u64).max(request);
    let off = u128::from(nominal) + u128::from(start - exact as u64);
    assert_eq!(member.lma.get(), start);
    assert_eq!(initial, u128::from(exact as u64));
    kani::cover!(index == 1 && present && other != at && phdrs && request < at, "second LOAD selects its own AT");
    kani::cover!(index == 1 && !present && filehdr && request > at, "second LOAD after an absent AT");
    assert_eq!(cursor, u128::from(start) + u128::from(size));
    assert_eq!(file, u64::try_from(off).ok());
    let Some(pos) = file.filter(|n| n.checked_add(size).is_some()) else {
        kani::cover!(off + u128::from(size) == 1 << 64, "one byte beyond the file");
        return;
    };
    if !filehdr && !phdrs {
        assert_eq!(member.lma.get(), at.max(request));
        kani::cover!(at < request && pos > nominal, "no mapped headers and retained LMA gap");
        return;
    }
    let map = header_rewind(pos, addr, member.lma.get(), arch, filehdr, PT_LOAD, false);
    let distance = pos - origin;
    let room = u64::try_from(exact).is_ok() && addr >= distance;
    assert_eq!(map.is_some(), room);
    if let Some((back, rewind)) = map {
        assert_eq!(back, origin);
        assert_eq!(rewind, distance);
        assert_eq!(member.lma.get() - rewind, at);
        assert_eq!(member.lma.get(), at + (pos - back));
    }
    kani::cover!(room && filehdr && phdrs && at == 0 && request < start && pad > 0, "AT zero with alignment gap");
    kani::cover!(room && filehdr && !phdrs && at > prefix && request < start, "high AT with FILEHDR alone");
    kani::cover!(room && !filehdr && elf32 && request > exact as u64, "ELF32 PHDRS with retained LMA gap");
    kani::cover!(room && !filehdr && !elf32 && at < prefix && request < start, "ELF64 low AT after ELF header");
    kani::cover!(!room && exact > u128::from(u64::MAX) && addr >= distance, "physical prefix wraps");
    kani::cover!(!room && exact <= u128::from(u64::MAX) && addr + 1 == distance, "one byte short in VMA");
}

// When the headers already occupy the start of the first LOAD, the
// file base is zero and its VMA is below the member. The initial cursor
// must include that distance once, including when it crosses u64::MAX.
#[kani::proof]
#[kani::unwind(3)]
fn lowered_filehdr_start_charges_the_virtual_gap_once() {
    use bald_elf_types::{Arch, PT_LOAD};
    use bald_layout_script_phdr::bases::{Physical, header_rewind};

    let (at, addr, gap, request, size): (u64, u64, u64, u64, u64) = kani::any();
    let arch = if kani::any() { Arch::X86 } else { Arch::X86_64 };
    kani::assume(gap >= 120 && gap <= addr && gap <= request);
    kani::assume(size != 0 && addr <= u64::MAX - size);
    let base = Physical::evaluated(at, arch, true, kani::any());
    let mut member = section(b"", SHF_ALLOC, SHT_PROGBITS, size, 1, addr);
    member.lma = Lma::new(request);
    let mut segment = super::Segment {
        flags: 0,
        first: 0,
        last: 0,
        vaddr: addr - gap,
        paddr: request - gap,
        offset: 0,
        filesz: 120,
        memsz: 0,
        align: 1,
    };
    // The lowered FILEHDR LOAD is always first. A subsequent AT
    // must not affect either the base or the virtual gap.
    let pair: bool = kani::any();
    let other: u64 = kani::any();
    let bases = [Some(base), Some(Physical::evaluated(other, arch, kani::any(), kani::any()))];
    let mut cursor = super::load_cursor(&mut segment, addr, false, &bases[..1 + usize::from(pair)], 0);
    let floor = u128::from(at) + u128::from(gap);
    assert_eq!(cursor, floor);
    assert_eq!(segment.paddr, at);
    kani::cover!(pair && other > at && floor < u128::from(request), "lowered LOAD ignores a later higher AT");
    let result = declared_offset(&mut member, &mut cursor, segment.paddr, segment.offset);
    if floor > u128::from(u64::MAX) {
        assert!(result.is_err());
        assert_eq!(member.lma.get(), request);
        kani::cover!(floor == 1 << 64, "header gap pushes the first address out of range");
        return;
    }
    let expected = request.saturating_sub(at).max(gap);
    let pos = result.unwrap().unwrap();
    assert_eq!(pos, expected);
    assert_eq!(member.lma.get(), at + expected);
    assert_eq!(cursor, u128::from(at) + u128::from(pos) + u128::from(size));
    if pos.checked_add(size).is_some() {
        let map = header_rewind(pos, addr, member.lma.get(), arch, true, PT_LOAD, false);
        assert_eq!(map, (pos <= addr).then_some((0, expected)));
        kani::cover!(map.is_some() && pos > gap, "a higher requested LMA extends the gap");
        kani::cover!(map.is_some() && floor == u128::from(u64::MAX), "last possible first address");
        kani::cover!(map.is_none() && pos > gap, "retained LMA leaves too little virtual space");
    }
}
