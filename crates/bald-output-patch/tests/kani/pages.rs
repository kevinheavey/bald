use super::{OutputSection, RelroSegment, Segment, empty_load_offset, relro_off_shared_page};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS};

// Determine which preceding sections need their last byte left writable
// or executable. TLS zero fill occupies no process bytes here.
fn predecessor(limit: u64, addr: u64, page: u64) -> (OutputSection, bool) {
    let (start, len, flags, kind): (u64, u64, u64, u32) = kani::any();
    kani::assume(start <= limit && len <= limit - start);
    let prior = OutputSection {
        name: Default::default(),
        flags,
        sh_type: kind,
        script_command: None,
        align: 1,
        size: len,
        entsize: 0,
        addr: start,
        lma: Default::default(),
        offset: Default::default(),
        rank: 0,
        mbind_node: 0,
        inputs: Default::default(),
        script_name_primary: false,
        backend_metadata: Default::default(),
        script_input_policy: Default::default(),
    };
    let process_bytes = flags & SHF_ALLOC != 0 && !(kind == SHT_NOBITS && flags & SHF_TLS != 0);
    // On a power-of-two page, only the offset bits may differ.
    let same = len != 0 && ((start + len - 1) ^ addr) < page;
    let preserve = same && process_bytes && flags & (SHF_WRITE | SHF_EXECINSTR) != 0;
    (prior, preserve)
}

#[kani::proof]
#[kani::unwind(3)]
fn shared_relro_does_not_revoke_neighbor_permissions() {
    let (addr, offset, size): (u64, u64, u64) = kani::any();
    kani::assume(size <= u64::MAX - addr && size <= u64::MAX - offset);
    let shift = kani::any::<u8>() & 63;
    let page = 1u64 << shift;
    let (near, second) = predecessor(addr, addr, page);
    let (far, first) = predecessor(near.addr, addr, page);
    let flags = near.flags;
    let tls = flags == SHF_ALLOC | SHF_WRITE | SHF_TLS
        && near.sh_type == SHT_NOBITS
        && near.size != 0
        && ((near.addr + near.size - 1) ^ addr) < page;
    let region = relro_off_shared_page(&[far, near], RelroSegment { addr, offset, size }, page);
    let preserve = first || second;
    let end = addr + size;
    // Step past the last byte in this page, even for the top page.
    let next = u128::from(addr | (page - 1)) + 1;
    let expected = if preserve { next.min(u128::from(end)) as u64 } else { addr };
    assert!(region.addr == expected);
    assert_eq!(region.addr + region.size, end);
    assert_eq!(region.offset + region.size, offset + size);
    if preserve && region.size != 0 {
        assert!(region.addr >> shift > addr >> shift);
    }
    kani::cover!(!first && second && flags & SHF_WRITE != 0 && region.size > 0, "keep data writable before RELRO");
    kani::cover!(second && flags & SHF_EXECINSTR != 0 && size > 0 && region.size == 0, "entire range shares code");
    kani::cover!(first && tls && size > 0, "TLS zero fill cannot hide an earlier neighbor");
    kani::cover!(!first && tls && size > 0, "TLS zero fill");
}

fn load(vaddr: u64, offset: u64, filesz: u64, memsz: u64) -> Segment {
    Segment { flags: super::PF_R, first: 0, last: 0, vaddr, paddr: vaddr, offset, filesz, memsz, align: 1 }
}

// When two preceding LOADs reach this page, the later mapping wins.
// Otherwise the earlier one remains visible through a fileless gap.
#[kani::proof]
#[kani::unwind(4)]
fn empty_load_keeps_the_previous_file_page() {
    const PAGE: u64 = 4096;
    let (start, file, len, addr): (u64, u64, u64, u64) = kani::any();
    kani::assume(start < addr && addr < u64::MAX && len <= addr - start);
    kani::assume(file % PAGE == start % PAGE && addr - start <= u64::MAX - file);
    let (early, origin, bytes): (u64, u64, u64) = kani::any();
    kani::assume(early <= start && bytes <= start - early);
    kani::assume(origin % PAGE == early % PAGE && addr - early <= u64::MAX - origin);
    let first = load(early, origin, bytes, bytes);
    let prior = load(start, file, len, len);
    let empty = load(addr, kani::any(), 0, 1);
    let segments = [first, prior, empty];
    let at = empty_load_offset(&segments, &segments[2], PAGE);
    assert_eq!(at % PAGE, addr % PAGE);
    let earlier = bytes > 0 && (early + bytes - 1) / PAGE == addr / PAGE;
    if len > 0 && (start + len - 1) / PAGE == addr / PAGE {
        let last = file + len - 1;
        assert!(at / PAGE == last / PAGE);
        assert_eq!(at / PAGE * PAGE + (start + len - 1) % PAGE, last);
        kani::cover!(last >= PAGE && addr == start + len, "adjacent bytes on a nonzero file page");
        kani::cover!(start / PAGE < addr / PAGE && addr > start + len, "cross-page neighbor with a gap");
        kani::cover!(earlier && (origin + bytes - 1) / PAGE != last / PAGE, "two different file pages compete");
    } else if earlier {
        assert!(at / PAGE == (origin + bytes - 1) / PAGE);
        kani::cover!(len == 0, "skip a fileless predecessor");
    } else {
        assert!(at < PAGE);
        kani::cover!(len > 0 && addr % PAGE == 0, "next LOAD starts on its own page");
    }
}
