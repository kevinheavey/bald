//! Compose the stream relation with layout retries and incremental edits.
//! The reference tracks the last eligible addend in input order. Only the
//! physical side observes encoded words, byte order and checked reads.
use super::ranks::{MAX_SITES, Ranks};
use super::{Stream, invariant};
use bald_elf_replace_elf::Rela;
use bald_elf_replace_relr::observation;
use bald_elf_replace_spans::cursor::Area;
use bald_elf_types::Arch;
use bald_layout_records::relr::{EntrySize, settle_observed};

#[derive(kani::Arbitrary, Clone, Copy, PartialEq, Eq)]
struct Physical {
    visits: u8,
    value: u64,
    rejected: u8,
}

#[derive(kani::Arbitrary, Clone, Copy)]
struct Reference {
    live: bool,
    value: u64,
}

#[derive(kani::Arbitrary, Clone, Copy)]
struct Published {
    image: Physical,
    model: Reference,
}

impl Published {
    fn agrees(self, query: u64) -> bool {
        self.image.visits == u8::from(self.model.live)
            && self.image.value == self.model.value
            && self.image.rejected <= 1
            && (!self.model.live || query & 1 == 0)
    }

    fn observe<const W: u64>(self, bias: u64) {
        let mask = if W == 4 { u64::from(u32::MAX) } else { u64::MAX };
        let actual = self.image.value.wrapping_add(bias.wrapping_mul(u64::from(self.image.visits)));
        let expected = u128::from(self.model.value) + if self.model.live { u128::from(bias) } else { 0 };
        assert!(actual & mask == expected as u64 & mask);
        assert!(self.image.visits == u8::from(self.model.live));
    }
}

#[derive(kani::Arbitrary)]
struct Attempt {
    full: bool,
    inputs: Ranks,
    reserved: usize,
    addend: u64,
    failed: bool,
    expected: Reference,
    blocked: bool,
    wire: Stream,
}

impl Attempt {
    fn begin<const W: u64>(old: Published, query: u64, big: bool) -> Self {
        // Re-placement supplies a fresh observation, even for a same-size
        // retry. Only little-endian ELF64 uses the incremental reader.
        let full = W == 4 || big || kani::any();
        let mut inputs = Ranks::default();
        let (addend, expected) = if full {
            let value = kani::any();
            (value, Reference { live: false, value })
        } else {
            let removed: bool = kani::any();
            if old.image.visits == 1 && observation::keep(query, removed) {
                inputs.push(query, query);
            }
            let expected = Reference { live: old.model.live && !removed, value: old.model.value };
            (old.image.value, expected)
        };
        let failed = !full && old.image.rejected == 1;
        // Choose the reservation before any sites or output words.
        let reserved = if full { kani::any() } else { 0 };
        kani::assume(reserved <= isize::MAX as usize / W as usize);
        Self { full, inputs, reserved, addend, failed, expected, blocked: failed, wire: Stream::default() }
    }

    fn agrees<const W: u64>(&self, old: Published, query: u64, big: bool) -> bool {
        self.inputs.agrees(&self.wire, query, self.expected.live)
            && self.reserved <= isize::MAX as usize / W as usize
            && (self.full || self.reserved == 0)
            && (self.wire.padding == 0 || self.wire.words <= self.reserved)
            && self.addend == self.expected.value
            && (!self.expected.live || query & 1 == 0)
            && self.failed == self.blocked
            && (self.full || old.image.rejected == 0 || self.failed)
            && (self.full || (W == 8 && !big && self.wire.padding == 0))
            && invariant::<W>(&self.wire, query, big)
    }

    fn append<const W: u64>(&mut self, query: u64, kind: u32) {
        // A full placement supplies its sites in any order. A patch has
        // already handled the watched old site once at entry. All other
        // retained sites can affect the emitted length and reservation.
        if self.full || kani::any() {
            let site: u64 = kani::any();
            kani::assume(site & 1 == 0 && (W == 8 || site <= u64::from(u32::MAX)));
            if self.full {
                self.expected.live |= site == query;
            } else {
                kani::assume(site != query);
                if !observation::keep(site, kani::any()) {
                    return;
                }
            }
            self.inputs.push(site, query);
            return;
        }

        let r = Rela { offset: kani::any(), kind: kani::any(), sym: kani::any(), addend: kani::any() };
        let location: Option<u64> = kani::any();
        let _ = self.patch(query, kind, r, location);
    }

    fn patch(&mut self, query: u64, kind: u32, r: Rela, location: Option<u64>) -> Result<Option<(u64, [u8; 8])>, ()> {
        let mapped = location.is_some();
        let routed = observation::add(&r, kind, location);
        match routed {
            Err(()) => self.failed = true,
            Ok(Some((site, bytes))) => {
                self.inputs.push(site, query);
                if site == query {
                    self.addend = u64::from_le_bytes(bytes);
                }
            }
            Ok(None) => {}
        }
        if r.sym == 0 && r.kind == kind && r.offset.is_multiple_of(2) {
            self.blocked |= !mapped;
            if r.offset == query && mapped {
                self.expected = Reference { live: true, value: r.addend as u64 };
            }
        }
        routed
    }

    fn select_patch<const W: u64>(&self, candidate: Physical, capacity: u64) -> (Option<Physical>, bool) {
        let area = Area::new(0, 0, 0, capacity).unwrap();
        let fits = area.with_used(self.wire.words as u64 * W).is_some();
        ((!self.failed && fits).then_some(candidate), !self.blocked && self.wire.words as u64 <= capacity / W)
    }

    fn publish<const W: u64>(&self, old: Published, hint: &mut u64) -> Published {
        let s = &self.wire;
        assert!(s.consumed == self.inputs.len);
        assert!(s.seen == u8::from(self.expected.live));
        assert!(s.visits == s.seen);
        let candidate = Physical { visits: s.visits, value: self.addend, rejected: s.rejected };
        let (selected, accept) = if self.full {
            let count = s.words - s.padding;
            let slots = self.reserved as u64;
            let available = slots * W;
            assert!(s.words == self.reserved.max(count));
            let other_fit: bool = kani::any();
            let size = EntrySize::of(if W == 4 { Arch::X86 } else { Arch::X86_64 });
            let ready = settle_observed(hint, available, count, candidate, size, other_fit);
            assert!(*hint == s.words as u64 * W);
            (ready, other_fit && count as u64 <= slots)
        } else {
            self.select_patch::<W>(candidate, kani::any())
        };
        assert!(selected.is_some() == accept);
        let image = selected.unwrap_or(old.image);
        if accept {
            assert!(image == candidate);
        } else {
            assert!(image == old.image);
        }
        kani::cover!(self.full && !accept && candidate.visits != old.image.visits, "discard moved placement");
        kani::cover!(self.full && accept && s.padding > 0 && image.visits == 1, "publish padded image");
        // ELF32 has only layout attempts. On ELF64 also require real
        // patch witnesses, including an earlier mapping or read failure.
        let update = self.full == (W == 4);
        kani::cover!(
            update && !accept && (W == 4 || self.failed) && self.addend != old.image.value,
            "reject changed addend"
        );
        kani::cover!(update && accept && image.visits == 1 && image.value != old.image.value, "updated addend");
        Published { image, model: if accept { self.expected } else { old.model } }
    }
}

// An arbitrary prefix ends before a record, site, byte emission or
// publication. The next publication starts another independent attempt.
fn history<const W: u64>() {
    let (query, bias, big, kind): (u64, u64, bool, u32) = kani::any();
    kani::assume(W == 8 || query <= u64::from(u32::MAX));
    let value: u64 = kani::any();
    let empty =
        Published { image: Physical { visits: 0, value, rejected: 0 }, model: Reference { live: false, value } };
    assert!(empty.agrees(query));
    assert!(Attempt::begin::<W>(empty, query, big).agrees::<W>(empty, query, big));
    let mut old: Published = kani::any();
    kani::assume(old.agrees(query));
    old.observe::<W>(bias);
    let mut hint: u64 = kani::any();
    let mut attempt: Attempt = kani::any();
    kani::assume(attempt.agrees::<W>(old, query, big));
    if attempt.wire.sealed == 1 && attempt.wire.words >= attempt.reserved {
        old = attempt.publish::<W>(old, &mut hint);
        assert!(old.agrees(query));
        old.observe::<W>(bias);
        attempt = Attempt::begin::<W>(old, query, big);
    } else if attempt.wire.sealed == 0 && attempt.wire.words == 0 && attempt.inputs.len < MAX_SITES && kani::any() {
        attempt.append::<W>(query, kind);
    } else {
        let s = &mut attempt.wire;
        let next = if s.retry == 1 { Some(s.held) } else { attempt.inputs.next(s.consumed, query) };
        s.step::<W>(query, big, next);
    }
    assert!(attempt.agrees::<W>(old, query, big));
}

// Isolate a single append from allocator growth, checking the reserved
// capacity at every push just as in the two-edit rewrite proof.
#[allow(dead_code, reason = "called through kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(values: &mut Vec<T, A>, value: T) {
    assert!(values.push_within_capacity(value).is_ok());
}

#[kani::proof]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(10)]
fn elf64_history_loads_the_last_published_value() {
    history::<8>();
}

#[kani::proof]
#[kani::unwind(10)]
fn elf32_history_loads_the_last_published_value() {
    history::<4>();
}

mod records;
