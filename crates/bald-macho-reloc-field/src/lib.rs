//! What a Mach-O relocation refers to and what it writes, without
//! diagnostics or allocation, so that Lean can prove it
//! (`verification/aeneas/MachoReloc*.lean`). `bald-macho-reloc` looks symbols
//! up and turns a [`Failure`] into its message.
#![no_std]
#![forbid(unsafe_code)]

pub mod arm64;
pub mod descriptor;
pub mod difference;
pub mod section;
pub mod x86_64;

/// What the link decided about the symbol or section that a relocation
/// names. Each answer may need a lookup, so none is asked for in vain.
pub trait Names {
    /// Why there is no answer.
    type Error;
    /// The symbol is undefined here and dyld finds it in a dylib.
    fn imported(&self) -> bool;
    /// The stub of an imported function.
    fn import_stub(&self) -> u64;
    /// The GOT slot of an imported symbol.
    fn import_slot(&self) -> u64;
    /// The stub of a definition here that dyld may replace.
    fn weak_stub(&self) -> Option<u64>;
    /// The stub that sends an Objective-C selector.
    fn selector_stub(&self) -> Option<u64>;
    /// The GOT slot of a symbol defined here.
    fn slot(&self) -> Option<u64>;
    /// The slot in `__thread_ptrs`.
    fn thread_slot(&self) -> Option<u64>;
    /// Refuse a symbol that is no thread-local variable of this image.
    fn thread_local(&self) -> Result<(), Self::Error>;
    /// The output address of the symbol, or of the section's start.
    fn address(&self) -> Result<u64, Self::Error>;
    /// Where the symbol plus `addend` went, if not `addend` past the symbol.
    fn apart(&self, addend: i64) -> Option<u64>;
    /// The address in the object file of the section, if it names one.
    fn section(&self) -> Option<u64>;
    /// Refuse an address in the object file that a reference to the section
    /// may not reach.
    fn reachable(&self, input: i128) -> Result<(), Self::Error>;
}

/// One relocation, with the ADDEND before it if there is one.
#[derive(Clone, Copy)]
pub struct Fixup {
    pub kind: u8,
    /// In bytes.
    pub width: usize,
    /// Where the field is in the section.
    pub at: usize,
    /// What an ARM64_RELOC_ADDEND states.
    pub addend: i64,
    /// The output address of the field.
    pub place: u64,
    /// Its address in the object file.
    pub input: u64,
}

/// Why a relocation was refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Failure<E> {
    /// This many bytes at the field do not lie in the section.
    Outside(usize),
    /// The value does not fit its field.
    Overflow(i128),
    /// The target is not a multiple of this many bytes from the start of its
    /// page, or from the branch.
    Misaligned(u32),
    /// A field of this many bytes cannot hold an address.
    Width(usize),
    /// Only a load of a slot can get the address without it.
    NotLoad,
    /// The relocation asks for the address of a slot that does not exist.
    NoSlot,
    Unsupported,
    /// What the relocation names has no answer.
    Name(E),
}

/// What a relocation refers to, before its addend.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Aim {
    /// dyld writes the field.
    Bound,
    /// A stub or a slot.
    Cell(u64),
    /// A place in the image, or an absolute value. `direct` says that the
    /// instruction was to load it from a slot, and must compute it instead.
    Place { address: u64, direct: bool },
}

/// The field of `N` bytes at `offset`, which comes from the object file.
#[inline(always)]
pub(crate) fn field<const N: usize, E>(out: &mut [u8], offset: usize) -> Result<&mut [u8; N], Failure<E>> {
    let Some(tail) = out.get_mut(offset..) else { return Err(Failure::Outside(N)) };
    match tail.first_chunk_mut::<N>() {
        Some(field) => Ok(field),
        None => Err(Failure::Outside(N)),
    }
}

/// Ask for the address of what the relocation names.
#[inline(always)]
pub(crate) fn place<N: Names>(names: &N, direct: bool) -> Result<Aim, Failure<N::Error>> {
    match names.address() {
        Ok(address) => Ok(Aim::Place { address, direct }),
        Err(error) => Err(Failure::Name(error)),
    }
}

/// `a - b` exactly. The operands are output addresses and targets derived
/// from the input, so a malformed object can make an `i64` difference wrap
/// into a value the range checks would accept.
#[inline(always)]
pub(crate) fn distance(a: u64, b: u64) -> i128 {
    i128::from(a) - i128::from(b)
}

/// A distance in a signed 32-bit field.
#[inline(always)]
pub(crate) fn signed32<E>(value: i128) -> Result<u32, Failure<E>> {
    if !(-(1i128 << 31)..1i128 << 31).contains(&value) {
        return Err(Failure::Overflow(value));
    }
    Ok(value as u32)
}

/// dyld's binds are for 8 bytes, and the tables of a link refuse 4. A smaller
/// field has no meaning at all.
#[inline]
pub(crate) fn pointer_width<E>(width: usize) -> Result<(), Failure<E>> {
    if width == 4 || width == 8 { Ok(()) } else { Err(Failure::Width(width)) }
}

/// Store a pointer: `address` plus the field and the stated addend. A field for a
/// section holds the target's address in the object file, so the section's
/// address comes off. A 4-byte field is signed, as lld reads it.
#[inline]
pub(crate) fn pointer<N: Names>(
    out: &mut [u8],
    Fixup { at, width, addend: explicit, .. }: Fixup,
    address: u64,
    names: &N,
) -> Result<(), Failure<N::Error>> {
    if width == 8 {
        let output = field::<8, _>(out, at)?;
        let value = pointer_value(i64::from_le_bytes(*output), address, explicit, names)?;
        *output = value.to_le_bytes();
        return Ok(());
    }
    if width != 4 {
        return Err(Failure::Width(width));
    }
    let output = field::<4, _>(out, at)?;
    let value = pointer_value(i64::from(i32::from_le_bytes(*output)), address, explicit, names)?;
    // The field takes an unsigned address or a signed 32-bit constant, such
    // as a negative absolute symbol (as in ld64).
    let signed = value.cast_signed();
    if !(-(1i64 << 31)..1i64 << 32).contains(&signed) {
        return Err(Failure::Overflow(i128::from(value)));
    }
    *output = (value as u32).to_le_bytes();
    Ok(())
}

/// The address that a pointer with `stored` in its field refers to.
#[inline]
pub(crate) fn pointer_value<N: Names>(
    stored: i64,
    address: u64,
    explicit: i64,
    names: &N,
) -> Result<u64, Failure<N::Error>> {
    let base = match names.section() {
        Some(base) => {
            if let Err(error) = names.reachable(i128::from(stored) + i128::from(explicit)) {
                return Err(Failure::Name(error));
            }
            base
        }
        None => 0,
    };
    let addend = stored.wrapping_add(explicit).wrapping_sub(base.cast_signed());
    Ok(offset(address, addend, names))
}

/// `addend` past the symbol or section at `address`.
#[inline]
pub(crate) fn offset<N: Names>(address: u64, addend: i64, names: &N) -> u64 {
    if addend == 0 {
        return address;
    }
    match names.apart(addend) {
        Some(target) => target,
        None => address.wrapping_add_signed(addend),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_macho_types::{ARM64_RELOC_POINTER_TO_GOT, RelocationInfo, X86_64_RELOC_GOT, X86_64_RELOC_SIGNED};

    /// A symbol of this image, or a section at `section` in the object file.
    #[derive(Default)]
    struct Local {
        imported: bool,
        address: u64,
        section: Option<u64>,
        apart: Option<(i64, u64)>,
    }

    impl Names for Local {
        type Error = ();
        fn imported(&self) -> bool {
            self.imported
        }
        fn import_stub(&self) -> u64 {
            unreachable!()
        }
        fn import_slot(&self) -> u64 {
            unreachable!()
        }
        fn weak_stub(&self) -> Option<u64> {
            None
        }
        fn selector_stub(&self) -> Option<u64> {
            None
        }
        fn slot(&self) -> Option<u64> {
            None
        }
        fn thread_slot(&self) -> Option<u64> {
            None
        }
        fn thread_local(&self) -> Result<(), ()> {
            Ok(())
        }
        fn address(&self) -> Result<u64, ()> {
            Ok(self.address)
        }
        fn apart(&self, addend: i64) -> Option<u64> {
            self.apart.filter(|&(at, _)| at == addend).map(|(_, target)| target)
        }
        fn section(&self) -> Option<u64> {
            self.section
        }
        fn reachable(&self, _: i128) -> Result<(), ()> {
            Ok(())
        }
    }

    fn at(at: usize, width: usize, addend: i64) -> Fixup {
        Fixup { kind: 0, width, at, addend, place: 0x8000, input: 0x10 }
    }

    #[test]
    fn distances_do_not_wrap_into_range() {
        assert_eq!(distance(0x2000, 0x1000), 0x1000);
        assert_eq!(distance(0, u64::MAX), -i128::from(u64::MAX));
        // An i64 subtraction would wrap this to 2: inside every range check.
        assert_eq!(distance(1, (1 << 63) + 1), -(1i128 << 63));
    }

    #[test]
    fn narrow_fields_are_refused() {
        let names = Local::default();
        for width in [1, 2] {
            assert_eq!(pointer(&mut [0; 8], at(0, width, 0), 0, &names), Err(Failure::Width(width)));
        }
        assert_eq!(pointer(&mut [0; 8], at(5, 4, 0), 0, &names), Err(Failure::Outside(4)));
    }

    #[test]
    fn a_four_byte_pointer_is_an_address_or_a_negative_constant() {
        let store = |address| {
            let mut out = [0; 4];
            pointer(&mut out, at(0, 4, 0), address, &Local::default()).map(|()| out)
        };
        assert_eq!(store(0xffff_ffff), Ok([0xff; 4]));
        assert_eq!(store(-5i64 as u64), Ok((-5i32).to_le_bytes()));
        assert_eq!(store(1 << 32), Err(Failure::Overflow(1 << 32)));
    }

    /// Both addends count before the target is looked up.
    #[test]
    fn a_pointer_adds_the_stated_addend_to_the_stored_one() {
        let names = Local { address: 0x1000, apart: Some((8, 0x5000)), ..Local::default() };
        let mut out = 4u64.to_le_bytes();
        pointer(&mut out, at(0, 8, 4), 0x1000, &names).unwrap();
        assert_eq!(u64::from_le_bytes(out), 0x5000);
    }

    /// Every branch reaches its target.
    impl section::Sites<Local, ()> for () {
        fn site(&mut self, _: RelocationInfo) -> Local {
            unreachable!()
        }
        fn route(&mut self, _: usize, _: u64, target: u64) -> Result<u64, ()> {
            Ok(target)
        }
    }

    #[test]
    fn a_bound_pointer_has_four_or_eight_bytes() {
        let names = Local { imported: true, ..Local::default() };
        for (width, result) in [(1, Err(Failure::Width(1))), (2, Err(Failure::Width(2))), (4, Ok(())), (8, Ok(()))] {
            assert_eq!(arm64::apply(&mut [0; 8], at(0, width, 0), &names, 0, &mut ()), result);
            assert_eq!(x86_64::apply(&mut [0; 8], at(0, width, 0), &names), result);
        }
    }

    /// The symbol of a difference plus the first number went to the second.
    #[derive(Clone, Copy)]
    struct Moved(i64, i128);

    impl section::Link<Local, ()> for Moved {
        fn check(self, _: RelocationInfo) -> Result<(), ()> {
            unreachable!()
        }
        fn ends(self, _: RelocationInfo, _: RelocationInfo) -> Result<difference::Ends, ()> {
            unreachable!()
        }
        fn apart(self, _: RelocationInfo, _: RelocationInfo, addend: i64) -> Option<i128> {
            (addend == self.0).then_some(self.1)
        }
        fn second(self, _: RelocationInfo) -> Local {
            unreachable!()
        }
        fn unpaired(self) {}
        fn refuse(self, _: &mut [u8], _: RelocationInfo, _: Option<u64>, _: Failure<()>) -> Result<(), ()> {
            unreachable!()
        }
    }

    /// An entry for a field of 2 to the power of `length` bytes.
    fn half(length: u32) -> RelocationInfo {
        RelocationInfo { r_address: 0, r_info: length << 25 }
    }

    #[test]
    fn differences_must_fit_their_field() {
        let store = |width: u32, to, from| {
            let mut out = (-8i64).to_le_bytes();
            let ends = difference::Ends { to, from, from_input: 0 };
            let entry = half(width.ilog2());
            difference::store(&mut out, Moved(0, 0), entry, entry, ends, 0, &Local::default()).map(|()| out)
        };
        assert_eq!(store(4, 0x120, 0x100).unwrap()[..4], 0x18u32.to_le_bytes());
        assert_eq!(store(4, 1 << 40, 0), Err(Failure::Overflow((1 << 40) - 8)));
        // Eight-byte fields hold the difference modulo 2^64.
        assert_eq!(store(8, 7, 0), Ok([0xff; 8]));
    }

    /// A subtrahend that a section names has its address in the object file
    /// folded into the field. Without it, the addend would seem to reach
    /// another place.
    #[test]
    fn the_addend_of_a_difference_starts_at_the_section() {
        let ends = difference::Ends { to: 0x1000, from: 0x800, from_input: 0x30 };
        for (moved, distance) in [(Moved(-0x30, 0x5000), 0x800), (Moved(4, 0x5000), 0x4800)] {
            let mut out = (-0x30i64 + if distance == 0x800 { 0 } else { 4 }).to_le_bytes();
            difference::store(&mut out, moved, half(3), half(3), ends, 0, &Local::default()).unwrap();
            assert_eq!(u64::from_le_bytes(out), distance);
        }
    }

    /// The field states the slot's address, so the symbol's cannot replace it.
    #[test]
    fn a_reference_to_a_slot_needs_one() {
        let names = Local::default();
        let got = Fixup { kind: ARM64_RELOC_POINTER_TO_GOT, ..at(0, 4, 0) };
        assert_eq!(arm64::apply(&mut [0; 4], got, &names, 0, &mut ()), Err(Failure::NoSlot));
        let got = Fixup { kind: X86_64_RELOC_GOT, ..got };
        assert_eq!(x86_64::apply(&mut [0; 4], got, &names), Err(Failure::NoSlot));
    }

    #[test]
    fn a_section_keeps_its_place_in_the_object_file() {
        let names = Local { address: 0x9000, section: Some(0x40), ..Local::default() };
        // At 0x10 in the object file, for 0x48: 0x48 - 0x14.
        let mut out = 0x34u32.to_le_bytes();
        let signed = Fixup { kind: X86_64_RELOC_SIGNED, ..at(0, 4, 0) };
        x86_64::apply(&mut out, signed, &names).unwrap();
        assert_eq!(u32::from_le_bytes(out), 0x1004);
    }
}
