use super::{OutputSection, RelroSegment, Segment, empty_load_offset, relro_off_shared_page};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS};

// A script puts one section below RELRO. Check which page the loader
// protects, using the last occupied byte of the preceding section.
#[kani::proof]
#[kani::unwind(2)]
fn shared_relro_does_not_revoke_neighbor_permissions() {
    let (addr, offset, size, start, len, flags): (u64, u64, u64, u64, u64, u64) = kani::any();
    kani::assume(start <= addr && len <= addr - start);
    kani::assume(size <= u64::MAX - addr && size <= u64::MAX - offset);
    let shift = kani::any::<u8>() & 63;
    let page = 1u64 << shift;
    let kind = kani::any::<u32>();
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
    let region = relro_off_shared_page(&[prior], RelroSegment { addr, offset, size }, page);

    let process_bytes = flags & SHF_ALLOC != 0 && !(kind == SHT_NOBITS && flags & SHF_TLS != 0);
    let same = len != 0 && (start + len - 1) >> shift == addr >> shift;
    let preserve = same && process_bytes && flags & (SHF_WRITE | SHF_EXECINSTR) != 0;
    let end = addr + size;
    let next = ((u128::from(addr) >> shift) + 1) << shift;
    let expected = if preserve { next.min(u128::from(end)) as u64 } else { addr };
    assert!(region.addr == expected);
    assert_eq!(region.addr + region.size, end);
    assert_eq!(region.offset + region.size, offset + size);
    if preserve && region.size != 0 {
        assert!(region.addr >> shift > (start + len - 1) >> shift);
    }
    kani::cover!(preserve && flags & SHF_WRITE != 0 && region.size > 0, "keep data writable before RELRO");
    kani::cover!(preserve && flags & SHF_EXECINSTR != 0 && size > 0 && region.size == 0, "entire range shares code");
    kani::cover!(same && flags == SHF_ALLOC | SHF_WRITE | SHF_TLS && kind == SHT_NOBITS && size > 0, "TLS zero fill");
}

fn load(vaddr: u64, offset: u64, filesz: u64, memsz: u64) -> Segment {
    Segment { flags: super::PF_R, first: 0, last: 0, vaddr, paddr: vaddr, offset, filesz, memsz, align: 1 }
}

// The loader must find the final byte of the preceding LOAD on the same
// file page after a second, fileless LOAD begins on its virtual page.
#[kani::proof]
#[kani::unwind(3)]
fn empty_load_keeps_the_previous_file_page() {
    const PAGE: u64 = 4096;
    let (start, file, len, addr): (u64, u64, u64, u64) = kani::any();
    kani::assume(start < addr && addr < u64::MAX && len <= addr - start);
    kani::assume(file % PAGE == start % PAGE && addr - start <= u64::MAX - file);
    let prior = load(start, file, len, len);
    let empty = load(addr, kani::any(), 0, 1);
    let segments = [prior, empty];
    let at = empty_load_offset(&segments, &segments[1], PAGE);
    assert_eq!(at % PAGE, addr % PAGE);
    if len > 0 && (start + len - 1) / PAGE == addr / PAGE {
        let last = file + len - 1;
        assert!(at / PAGE == last / PAGE);
        assert_eq!(at / PAGE * PAGE + (start + len - 1) % PAGE, last);
        kani::cover!(last >= PAGE && addr == start + len, "adjacent bytes on a nonzero file page");
        kani::cover!(start / PAGE < addr / PAGE && addr > start + len, "cross-page neighbor with a gap");
    } else {
        assert!(at < PAGE);
        kani::cover!(len > 0 && addr % PAGE == 0, "next LOAD starts on its own page");
    }
}
