use super::{FileOffset, Lma, SHF_TLS, declared_offset, lld};
use bald_elf_types::{SHF_ALLOC, SHT_NOBITS, SHT_PROGBITS};
use bald_test_support_output_section::section;

// One transition covers any prefix of a declared LOAD, including a
// previous section whose exclusive end exceeded the address width.
#[kani::proof]
#[kani::unwind(3)]
fn only_tls_nobits_preserves_the_load_cursor() {
    let (base, offset, request, size): (u64, u64, u64, u64) = kani::any();
    let flags: u64 = kani::any();
    let kind: u32 = kani::any();
    let mut member = section(b"", flags | SHF_ALLOC, kind, size, 1, kani::any());
    member.lma = Lma::new(request);
    let prior: u128 = kani::any();
    let mut cursor = prior;
    let result = declared_offset(&mut member, &mut cursor, base, offset);
    if prior > u128::from(u64::MAX) {
        assert!(result.is_err());
        assert_eq!(member.lma.get(), request);
        assert_eq!(cursor, prior);
        kani::cover!(prior == 1 << 64, "previous member fills the address space");
        return;
    }

    let start = if u128::from(request) < prior { prior } else { u128::from(request) };
    assert_eq!(u128::from(member.lma.get()), start);
    let tls_zero_fill = kind == SHT_NOBITS && flags & SHF_TLS != 0;
    let expected = if tls_zero_fill { prior } else { start + u128::from(size) };
    assert_eq!(cursor, expected);

    // The delta is modular; the sum with the segment offset must fit.
    let delta = (start + (1u128 << 64) - u128::from(base)) as u64;
    let pos = u128::from(delta) + u128::from(offset);
    let file = result.unwrap().map(u128::from);
    assert_eq!(file, (pos <= u128::from(u64::MAX)).then_some(pos));
    kani::cover!(tls_zero_fill && start > prior && size > 0 && file.is_some(), "TLS gap before zero-fill");
    kani::cover!(kind == SHT_NOBITS && !tls_zero_fill && start > prior && size > 0, "ordinary BSS advances");
    kani::cover!(pos == 1 << 64, "file offset overflows by one");
}

// The script and PHDR membership are supplied. Model a file-backed TLS
// member, an intervening TLS NOBITS member, and a file-backed successor.
// Compute the successor's expected file range from the first and last
// requests alone. The intermediate address may lie far beyond that range.
#[kani::proof]
#[kani::unwind(3)]
fn declared_load_and_lld_place_the_same_bytes_after_tls() {
    let (base, offset, requested, zero): (u64, u64, u64, u64) = kani::any();
    let (prefix, padding, len): (u64, u64, u64) = kani::any();
    kani::assume(prefix <= u64::MAX - base);
    let lower = base + prefix;
    let start = if requested >= lower { requested } else { lower };
    let delta = start - base;
    kani::assume(delta <= u64::MAX - offset);
    let expected = offset + delta;
    kani::assume(len <= u64::MAX - expected && len <= u64::MAX - start);
    let zero_delta = if zero > lower { zero - base } else { prefix };
    kani::assume(zero_delta <= u64::MAX - offset);
    kani::assume(padding <= u64::MAX - offset - zero_delta && padding <= u64::MAX - zero.max(lower));

    let mut first = section(b"", SHF_ALLOC | SHF_TLS, SHT_PROGBITS, prefix, 1, kani::any());
    first.lma = Lma::new(base);
    let mut cursor = u128::from(base);
    let file = declared_offset(&mut first, &mut cursor, base, offset).unwrap().unwrap();
    assert_eq!(file, offset);
    assert_eq!(cursor, u128::from(lower));
    first.offset = FileOffset::new(file);

    let mut tbss = section(b"", SHF_ALLOC | SHF_TLS, SHT_NOBITS, padding, 1, kani::any());
    tbss.lma = Lma::new(zero);
    let no_bytes = declared_offset(&mut tbss, &mut cursor, base, offset).unwrap().unwrap();
    assert_eq!(no_bytes, offset + zero_delta);
    assert_eq!(cursor, u128::from(lower));

    let mut last = section(b"", SHF_ALLOC, SHT_PROGBITS, len, 1, kani::any());
    last.lma = Lma::new(requested);
    let at = declared_offset(&mut last, &mut cursor, base, offset).unwrap().unwrap();
    let lld_at = lld::member_offset(&first, &last);
    assert_eq!(last.lma.get(), start);
    assert_eq!(at, expected);
    assert_eq!(lld_at, expected);
    assert_eq!(cursor, u128::from(start + len));
    assert_eq!(lld_at + len, expected + len);
    kani::cover!(zero > start && padding != 0 && len != 0 && prefix != 0, "aligned TLS hole beyond data");
    kani::cover!(first.addr == last.addr && requested > lower && len != 0, "overlay at a distinct load address");
    kani::cover!(requested < lower && len != 0 && expected + len == u64::MAX, "last representable file end");
}

include!("../tests/kani/at.rs");
include!("../tests/kani/pages.rs");

// GNU PR 26907. Both allocated sections begin at the same address
// strictly inside a page. Either one can appear first in script order.
// A retained empty NOBITS must precede the file range in the same LOAD.
#[kani::proof]
#[kani::unwind(5)]
fn retained_empty_bss_shares_the_file_load() {
    use super::{LoadTail, Paging, SHF_EXECINSTR, SHF_WRITE, SegmentRules};
    let base: u64 = kani::any();
    kani::assume(base % 4096 != 0);
    let size: u64 = kani::any();
    kani::assume(size > 0 && base <= u64::MAX - size);
    let flags = || SHF_ALLOC | (kani::any::<u64>() & (super::SHF_WRITE | super::SHF_EXECINSTR));
    let reverse: bool = kani::any();
    let members = [section(b"", flags(), SHT_NOBITS, 0, 1, base), section(b"", flags(), SHT_PROGBITS, size, 1, base)];
    let mut order = [(0, usize::from(reverse)), (1, usize::from(!reverse))];
    super::sort_for_loads(&mut order, &members);
    let first = &members[order[0].1];
    let next = &members[order[1].1];
    let rules = SegmentRules { paging: Paging::Demand, lld: None, separate_code: kani::any() };
    let pages = bald_arithmetic::Pow2Alignment::new(4096).unwrap();
    let tail = LoadTail {
        last: Some((first.lma.get(), first.addr, first.size, !first.is_nobits())),
        writable: first.flags & SHF_WRITE != 0,
        executable: first.flags & SHF_EXECINSTR != 0,
        lead_perm: first.perm_for(false),
    };
    let (split, shared) =
        super::load_boundary(tail, (next, !next.is_nobits()), pages, rules, false, false, || unreachable!());
    assert!(!split);
    assert!(shared && order == [(usize::from(reverse), 0), (usize::from(!reverse), 1)]);
    kani::cover!(reverse, "empty BSS moved before data");
    kani::cover!(!reverse && size > 4096, "data spans pages");
    kani::cover!(base % 4096 == 4095 && size == 1, "last byte on page");
    kani::cover!(members[0].flags != members[1].flags && rules.separate_code, "same page with differing permissions");
}
