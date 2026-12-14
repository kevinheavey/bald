// Input after ELF decoding. One unchanged object owns section 1,
// whose address is saved. Section 2 becomes live or stays dead.
// The output contains one or two 64-byte DWARF32 .debug_aranges records.
use self as bald_elf_replace_plan;
use super::{Resolved, STB_LOCAL, empty_ranges};
const NAME: &[u8] = b".debug_aranges";
const LEN: usize = 64;

// The only candidate is .debug_aranges. Check a symbolic byte against
// the corresponding production entry before accepting that name. This
// avoids expanding every rewrite loop to the length of memcmp.
struct RangeNames;
const RECORDED: RangeNames = RangeNames;
impl RangeNames {
    fn contains(&self, name: &&[u8]) -> bool {
        let i = usize::from(kani::any::<u8>()) % NAME.len();
        let known = super::RECORDED[1];
        assert!(name.len() == known.len() && name[i] == known[i]);
        true
    }
}

struct Object<'a> {
    symbols: &'a [Symbol],
}
struct Symbol {
    shndx: u16,
    value: u64,
}
impl Symbol {
    fn in_section(&self) -> bool {
        true
    }
    fn binding(&self) -> u8 {
        STB_LOCAL
    }
}
struct Present(u64);
impl Present {
    fn get(&self, i: &usize) -> Option<&u64> {
        (*i == 1).then_some(&self.0)
    }
}
struct Old {
    present: Option<Present>,
    debug: super::Contributions,
}
#[derive(Clone, Copy)]
struct Target {
    weak_undefined: bool,
    address: u64,
}
struct Laid {
    live: [bool; 3],
    verify: [usize; 0],
    address: [Option<u64>; 3],
    targets: [Option<Target>; 0],
}

include!("object.rs");

#[kani::proof]
#[kani::unwind(4)]
fn revived_section_replaces_the_old_range_set() {
    let revived: bool = kani::any();
    let unchanged: bool = kani::any();
    let retained: u64 = kani::any();
    let placed: u64 = kani::any();
    let replacement: u64 = kani::any();
    let (u, v): (u64, u64) = kani::any();
    kani::assume(u <= u64::MAX - retained && u <= u64::MAX - replacement && v <= u64::MAX - placed);
    let pair: bool = kani::any();
    let bytes_used = if pair { 2 * LEN } else { LEN };
    let mut previous = [0u8; 2 * LEN];
    previous[0] = 60;
    previous[4] = 2;
    previous[10] = 8;
    previous[16..24].copy_from_slice(&retained.to_le_bytes());
    previous[24] = 1;
    previous[LEN] = 60;
    previous[LEN + 4] = 2;
    previous[LEN + 6] = 1;
    previous[LEN + 10] = 8;
    previous[LEN + 16..LEN + 24].copy_from_slice(&placed.to_le_bytes());
    previous[LEN + 24] = 1;

    let object = Object { symbols: &[Symbol { shndx: 1, value: u }, Symbol { shndx: 2, value: v }] };
    let old =
        Old { present: unchanged.then_some(Present(retained)), debug: vec![(NAME.to_vec(), 0, bytes_used as u64)] };
    let laid = Laid {
        live: [false, !unchanged, revived || !unchanged],
        address: [None, (!unchanged).then_some(replacement), Some(placed)],
        verify: [],
        targets: [],
    };
    let afresh = described(&old, &laid);
    let mut retired = gone(&old, afresh);
    let record = retired.next();
    assert!(record.is_some() == (!unchanged || revived));
    assert!(retired.next().is_none());
    let Some((name, at, len)) = record else {
        kani::cover!(unchanged && !revived, "object needs no rewrite");
        return;
    };
    assert!(name.as_ptr() == old.debug[0].0.as_ptr() && *at == 0 && *len == bytes_used as u64);
    let mut bytes = previous;
    empty_ranges(&mut bytes[..bytes_used]).unwrap();
    let probe = usize::from(kani::any::<u8>() % 128);
    let cleared = probe < bytes_used && probe % LEN >= 16;
    assert!(bytes[probe] == if cleared { 0 } else { previous[probe] });
    kani::cover!(pair && probe == LEN + 24 && unchanged, "second tuple length retired");

    // Each new tuple names a local code symbol. Check the two addresses
    // sent to the field encoder independently of the stale range set.
    let address = |s| {
        let resolved = resolve_symbol(&object, &old, &laid, &[0], &[(0, bytes_used as u64)], s).unwrap();
        let Resolved::Address(addr) = resolved else { unreachable!() };
        addr
    };
    assert!(address(0) == (if unchanged { retained } else { replacement }) + u);
    assert!(address(1) == placed + v);
    kani::cover!(unchanged && retained != replacement && probe == 16, "retire the stale tuple");
    kani::cover!(unchanged && placed > 0 && v > 0 && placed != retained, "revived symbol at a new address");
    kani::cover!(!unchanged && !revived, "changed object");
}
