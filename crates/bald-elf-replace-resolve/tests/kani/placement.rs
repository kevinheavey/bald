use super::{SHF_ALLOC, SHF_TLS, SHF_WRITE, SHT_NOBITS};

// Supply decoded sections and the result of matching dynamic relocations
// against exported bounds. The old image has one original storage range
// and no earlier .bald.data extension.
struct Section {
    addr: u64,
    size: u64,
    flags: u64,
    kind: u32,
}
struct Elf {
    sections: [Section; 1],
}
impl Elf {
    fn find(&self, _: &[u8]) -> Option<usize> {
        None
    }
}
pub(super) struct Image<'a> {
    elf: &'a Elf,
}
pub(super) struct Old;
pub(super) struct Object<'a> {
    elf: &'a Elf,
    name: &'a [u8],
}
impl Object<'_> {
    fn section_name(&self, _: usize) -> &[u8] {
        self.name
    }
}
struct Laid {
    live: [bool; 1],
    address: [Option<u64>; 1],
}
pub(super) struct Plan {
    objects: [Laid; 1],
}
include!("../../src/bounds/placement.rs");

#[kani::proof]
#[kani::unwind(5)]
fn library_bounds_decline_only_escaping_writable_placements() {
    let (base, len, at, size): (u64, u64, u64, u64) = kani::any();
    kani::assume(base.checked_add(len).is_some());
    let (live, placed, tls, write, old_bss, bss, named): (bool, bool, bool, bool, bool, bool, bool) = kani::any();
    let observed: Option<&[u8]> = if kani::any() { Some(if old_bss { b"_end" } else { b"_edata" }) } else { None };
    let old = Elf { sections: [Section { addr: base, size: len, flags: 3, kind: if old_bss { 8 } else { 1 } }] };
    let flags = 2 + u64::from(write) + if tls { 0x400 } else { 0 };
    let new = Elf { sections: [Section { addr: 0, size, flags, kind: if bss { 8 } else { 1 } }] };
    let image = Image { elf: &old };
    let object = Object { elf: &new, name: if named { b".bss.x" } else { b".data" } };
    let plan = Plan { objects: [Laid { live: [live], address: [placed.then_some(at)] }] };
    let cache = std::cell::OnceCell::new();
    let refusal = library_escape(observed, &cache, &image, &[(&object, &Old)], &plan);
    let fits = at >= base && u128::from(at) + u128::from(size) <= u128::from(base) + u128::from(len);
    let relevant = live && placed && write && !tls && size != 0;
    let outside = relevant && (!fits || old_bss != (bss || named));
    assert!(refusal.is_some() == (observed.is_some() && outside));
    assert!(cache.get().copied() == observed.map(|_| outside));
    kani::cover!(refusal.is_some() && !old_bss && !bss && !named && at >= base + len, "appended initialized data");
    kani::cover!(refusal.is_some() && old_bss && bss && at < base, "BSS moved below the observed interval");
    kani::cover!(refusal.is_some() && fits && old_bss && !bss && !named, "different storage class");
    kani::cover!(
        refusal.is_none() && observed.is_some() && relevant && at.checked_add(size) == Some(base + len),
        "exact fit"
    );
    kani::cover!(observed.is_none() && outside, "unobserved bound");
    kani::cover!(tls && !fits && observed.is_some() && live && placed && write && size > 0, "TLS ignored");
}
