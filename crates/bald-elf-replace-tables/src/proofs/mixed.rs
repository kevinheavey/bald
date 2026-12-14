//! Wire-level obligations shared by fresh and replacement images.
use super::super::Ordered;
use bald_elf_replace_elf::{RELA_SIZE, Rela};

fn arbitrary() -> Rela {
    Rela { kind: kani::any(), sym: kani::any(), offset: kani::any(), addend: kani::any() }
}

const N: usize = RELA_SIZE;

// Observe a loader field without calling the encoder's integer helpers.
fn fields(bytes: &[u8]) -> Rela {
    Rela {
        offset: u64::from_le_bytes(bytes[..8].try_into().unwrap()),
        kind: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
        sym: u32::from_le_bytes(bytes[12..16].try_into().unwrap()),
        addend: i64::from_le_bytes(bytes[16..24].try_into().unwrap()),
    }
}

// The replacement path encodes one row at a time. A loader can read the
// resulting table as a slice, even when the file offset is unaligned.
#[kani::proof]
#[kani::unwind(5)]
fn rela_slice_and_index_agree_across_a_record_boundary() {
    let a = arbitrary();
    let b = arbitrary();
    let mut out = [0u8; 2 * N + 1];
    out[1..1 + N].copy_from_slice(&a.encode());
    out[1 + N..].copy_from_slice(&b.encode());
    let i = usize::from(kani::any::<bool>());
    let expected = if i == 0 { a } else { b };
    let wire = fields(&out[1 + N * i..]);
    assert!(wire == expected);
    assert!(Rela::read(&out, 1 + N * i) == Some(expected));

    let size = kani::any_where(|n: &usize| *n <= 2 * N);
    let mut count = 0;
    let accepted = Rela::visit(&out[1..1 + size], |row| {
        if count == i {
            assert!(row == expected);
        }
        count += 1;
        Some(())
    });
    let complete = size % N == 0;
    assert!(accepted.is_some() == complete);
    assert!(count == if complete { size / N } else { 0 });
    kani::cover!(size == N - 1 && a.offset == u64::MAX, "no complete row");
    kani::cover!(size == N * 2 - 1 && i == 0, "an incomplete second row rejects the entire table");
    kani::cover!(count == 2 && i == 1 && b.addend == i64::MIN && b.sym == u32::MAX, "signed second row");
    kani::cover!(count == 1 && a.kind == u32::MAX && a.addend == -1, "all type bits retained");
}

// A caller resolves the symbol from the high half of r_info. In a
// contiguous visit, a missing binding stops the walk at that row.
#[kani::proof]
#[kani::unwind(5)]
fn residual_walk_stops_at_the_first_unbound_symbol() {
    let raw: [u8; 2 * N] = kani::any();
    let slots: [Option<u64>; 2] = kani::any();
    let mut visits = 0;
    let status = Rela::visit(&raw, |row| {
        let record = fields(&raw[visits * N..]);
        let binding = row.resolve(&slots);
        let owner = match record.sym {
            0 => slots[0],
            1 => slots[1],
            _ => None,
        };
        assert!(binding == owner.map(|value| ((record.kind, record.offset, record.addend), value)));
        visits += 1;
        binding.map(|_| ())
    });
    let bound = |row: Rela| slots.get(row.sym as usize).is_some_and(Option::is_some);
    let first = fields(&raw);
    let last = fields(&raw[N..]);
    assert!(status.is_some() == (bound(first) && bound(last)));
    assert!(visits == 1 + usize::from(bound(first)));
    kani::cover!(visits == 1 && first.sym == u32::MAX && bound(last), "out of range masks a bound second row");
    kani::cover!(visits == 2 && last.sym == 1 && slots[1].is_none(), "second slot was removed");
    kani::cover!(status.is_some() && first.sym != last.sym && slots[0] != slots[1], "distinct owners");
}

// Select any individual row in a partitioned table, without modeling
// libstd's multi-record sort. A singleton exercises the production
// predicate on that row. Use its class to reconstruct the relative
// count and the byte cutover for an arbitrarily large prefix.
#[kani::proof]
#[kani::unwind(5)]
fn residual_relative_count_preserves_every_partitioned_row() {
    let (len, split, i): (usize, usize, usize) = kani::any();
    kani::assume(len <= isize::MAX as usize / N && split <= len && i < len);
    let mut original = arbitrary();
    if i < split {
        original.kind = 8;
    } else {
        kani::assume(original.kind != 8);
    }
    let mut records = [original];
    let table = Ordered::new(&mut records, 8);
    let count = usize::from(i < split);
    let n = table.prefix().len();
    assert!(n == count);
    let header_count = split.min(i) + n + split.saturating_sub(i + 1);
    let slot = i * N;
    assert!(header_count == split);
    let recovered = fields(&table.records[0].encode());
    assert!(recovered == original);
    assert!((slot + N <= header_count * N) == (recovered.kind == 8));
    kani::cover!(i == split && split > 65535, "first nonrelative after a long run");
    kani::cover!(i + 1 == split && split < len, "final relative");
    kani::cover!(split == len && i + 1 == len && len == isize::MAX as usize / N, "maximal table");
    kani::cover!(split == 0 && i == 1 && recovered.sym == u32::MAX, "all nonrelative");
}

// Route real ELF64 records using the architecture discovered from
// e_machine. The fast prefix key is kind alone, but packing additionally
// requires a zero symbol and an even address.
#[kani::proof]
#[kani::unwind(5)]
fn architecture_selects_the_packed_route_and_the_residual_prefix() {
    let (machine, expected) = match kani::any::<u8>() % 3 {
        0 => (62, 8),
        1 => (183, 1027),
        _ => (243, 3),
    };
    let code = bald_elf_replace_arch::Machine::of(machine).unwrap().kinds().relative;
    let record = arbitrary();
    let bytes = record.encode();
    let raw = Rela::read(&bytes, 0).unwrap();
    let packed = bald_elf_replace_relr::observation::add(&raw, code, Some(16)).unwrap();
    let relative = record.kind == expected;
    let eligible = relative && record.sym == 0 && record.offset % 2 == 0;
    assert!(packed.is_some() == eligible);
    if let Some((site, value)) = packed {
        assert!(site == record.offset && i64::from_le_bytes(value) == record.addend);
    } else {
        let mut rows = [raw];
        let table = Ordered::new(&mut rows, code);
        assert!(table.prefix().len() == usize::from(relative));
        assert!(fields(&table.records[0].encode()) == record);
    }
    kani::cover!(machine == 62 && eligible && record.offset % 8 == 2, "unaligned x86-64 RELR");
    kani::cover!(machine == 183 && eligible && record.addend == -1, "AArch64 negative packed addend");
    kani::cover!(machine == 243 && relative && record.offset % 2 == 1, "RISC-V odd RELA");
    kani::cover!(relative && record.sym == 1 && record.offset == 0, "a symbol prevents packing");
}

// The two words are byte-disjoint. A literal in RELR reads the newly
// staged word while an odd relative RELA replaces the old value. Query
// any byte, including outside either slot, and vary the loader bias.
#[kani::proof]
#[kani::unwind(6)]
fn mixed_tables_apply_the_bias_once_and_preserve_every_other_byte() {
    let (a, b, query, bias): (u64, u64, u64, u64) = kani::any();
    kani::assume(a <= u64::MAX - 8 && a.is_multiple_of(2));
    kani::assume(b <= u64::MAX - 8 && !b.is_multiple_of(2));
    kani::assume(a + 8 <= b || b + 8 <= a);
    let first = Rela { offset: a, sym: 0, kind: 8, addend: kani::any() };
    let second = Rela { offset: b, sym: 0, kind: 8, addend: kani::any() };
    let packed = bald_elf_replace_relr::observation::add(&first, 8, Some(16)).unwrap();
    let explicit = bald_elf_replace_relr::observation::add(&second, 8, None);
    assert!(packed.is_some() && matches!(explicit, Ok(None)));
    let (site, bytes) = packed.unwrap();
    let (base, _, _, visit) = bald_elf_replace_relr::observation::read(None, site.to_le_bytes(), a).unwrap();
    let mut rows = [second];
    let table = Ordered::new(&mut rows, 8);
    let residual = fields(&table.prefix()[0].encode());
    let prior: u8 = kani::any();
    let mut loaded = prior;
    let mut writes = 0;
    if visit && query.wrapping_sub(base) < 8 {
        loaded = u64::from_le_bytes(bytes).wrapping_add(bias).to_le_bytes()[(query - base) as usize];
        writes += 1;
    }
    if residual.kind == 8 && residual.sym == 0 && query.wrapping_sub(residual.offset) < 8 {
        loaded = bias.wrapping_add_signed(residual.addend).to_le_bytes()[(query - residual.offset) as usize];
        writes += 1;
    }
    let intended = if a <= query && query < a + 8 {
        Some(first)
    } else if b <= query && query < b + 8 {
        Some(second)
    } else {
        None
    };
    assert!(writes == usize::from(intended.is_some()));
    let value = intended.map_or(prior, |r| {
        let full = i128::from(bias) + i128::from(r.addend);
        (full >> ((query - r.offset) * 8)) as u8
    });
    assert!(loaded == value);
    kani::cover!(query == a + 7 && bias == u64::MAX && first.addend > 0, "implicit wraparound");
    kani::cover!(query == b && bias == 0 && second.addend == i64::MIN, "negative explicit addend");
    kani::cover!(query == a + 8 && query < b, "gap after RELR");
    kani::cover!(query == b + 7 && b < a && prior != loaded, "RELA before RELR");
}
