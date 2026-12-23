//! AArch64's references to a function: what a link leaves of each.
use super::{Found, Known, Move, Section, distance};
use bald_elf_replace_elf::Rela;
use bald_elf_types::{
    R_AARCH64_ABS64, R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_GOT_PAGE, R_AARCH64_ADR_PREL_LO21,
    R_AARCH64_ADR_PREL_PG_HI21, R_AARCH64_ADR_PREL_PG_HI21_NC, R_AARCH64_LD64_GOT_LO12_NC, R_AARCH64_NONE,
    R_AARCH64_PLT32, R_AARCH64_PREL32, R_AARCH64_PREL64,
};

const NOP: u32 = 0xd503_201f;
const PAGES: [u32; 3] = [R_AARCH64_ADR_PREL_PG_HI21, R_AARCH64_ADR_PREL_PG_HI21_NC, R_AARCH64_ADR_GOT_PAGE];

/// The parts of the slots a section's code loads a function's address
/// from: the pages and the places in them, by the move. The code reads one
/// slot for each function, so they agree.
#[derive(Default)]
pub(super) struct Slots(Vec<(usize, Option<u64>, Option<u64>)>);

impl Slots {
    pub(super) fn settle(self, moves: &[Move<'_>], found: &mut Found) -> Result<(), usize> {
        for &(index, ..) in &self.0 {
            let mut pages = self.0.iter().filter(|part| part.0 == index).filter_map(|part| part.1);
            let mut places = self.0.iter().filter(|part| part.0 == index).filter_map(|part| part.2);
            let (page, place) = pages.next().zip(places.next()).ok_or(index)?;
            if pages.any(|other| other != page) || places.any(|other| other != place) {
                return Err(index);
            }
            found.words.push((page + place, moves[index].was, moves[index].now, index));
        }
        Ok(())
    }
}

const fn page(address: u64) -> u64 {
    address & !0xfff
}

/// What an `adr` at `place` makes, or an `adrp` at the page of it, `shift`
/// bits up.
fn formed(word: u32, place: u64, shift: u32) -> u64 {
    let field = u64::from(word >> 5 & 0x7_ffff) << 2 | u64::from(word >> 29 & 3);
    place.wrapping_add_signed((field << 43).cast_signed() >> 43 << shift)
}

fn form(word: u32, distance: i64) -> Option<u32> {
    (-(1 << 20)..1 << 20).contains(&distance).then_some(())?;
    let field = distance as u32;
    Some(word & 0x9f00_001f | (field & 3) << 29 | (field >> 2 & 0x7_ffff) << 5)
}

pub(super) fn field(
    section: &Section<'_>,
    n: usize,
    (rela, at): (Rela, usize),
    (to, index): (&Move<'_>, usize),
    slots: &mut Slots,
    found: &mut Found,
) -> Known {
    let placed = section.placed;
    let place = placed.address_of(at);
    let (was, now) = to.values(rela.addend);
    let adrp = |word: u32, at: usize, found: &mut Found| -> Known {
        let place = page(placed.address_of(at));
        (word & 0x9f00_0000 == 0x9000_0000 && formed(word, place, 12) == page(was)).then_some(())?;
        let word = form(word, page(now).wrapping_sub(place).cast_signed() >> 12)?;
        placed.put(found, at, &word.to_le_bytes());
        Some(())
    };
    match rela.kind {
        R_AARCH64_NONE => Some(()),
        R_AARCH64_ABS64 => {
            found.words.push((place, was, now, index));
            Some(())
        }
        R_AARCH64_PREL32 | R_AARCH64_PLT32 => distance(placed, at, (was, now), found),
        R_AARCH64_PREL64 => {
            (place.wrapping_add(u64::from_le_bytes(placed.word(at)?)) == was).then_some(())?;
            placed.put(found, at, &now.wrapping_sub(place).to_le_bytes());
            Some(())
        }
        R_AARCH64_ADR_PREL_LO21 => {
            let word = placed.instruction(at)?;
            (word & 0x9f00_0000 == 0x1000_0000 && formed(word, place, 0) == was).then_some(())?;
            placed.put(found, at, &form(word, now.wrapping_sub(place).cast_signed())?.to_le_bytes());
            Some(())
        }
        R_AARCH64_ADR_PREL_PG_HI21 | R_AARCH64_ADR_PREL_PG_HI21_NC | R_AARCH64_ADR_GOT_PAGE => {
            let word = placed.instruction(at)?;
            let slot = rela.kind == R_AARCH64_ADR_GOT_PAGE;
            let low = if slot { R_AARCH64_LD64_GOT_LO12_NC } else { R_AARCH64_ADD_ABS_LO12_NC };
            let paired = section.beside(n, rela.offset + 4, &[low]);
            // `nop; adr`, which the other half's relocation changes.
            if word == NOP {
                return paired.then_some(());
            }
            let loads = || !paired || placed.instruction(at + 4).is_none_or(|word| word & 0xffc0_0000 == 0xf940_0000);
            if slot && loads() {
                (word & 0x9f00_0000 == 0x9000_0000).then_some(())?;
                slots.0.push((index, Some(formed(word, page(place), 12)), None));
                return Some(());
            }
            adrp(word, at, found)
        }
        R_AARCH64_ADD_ABS_LO12_NC | R_AARCH64_LD64_GOT_LO12_NC => {
            let word = placed.instruction(at)?;
            match word >> 22 {
                // add xD, xN, #:lo12:f
                0x244 => {
                    (u64::from(word >> 10 & 0xfff) == was & 0xfff).then_some(())?;
                    let word = word & !(0xfff << 10) | (now as u32 & 0xfff) << 10;
                    placed.put(found, at, &word.to_le_bytes());
                }
                // ldr xD, [xN, #:got_lo12:f]
                0x3e5 if rela.kind == R_AARCH64_LD64_GOT_LO12_NC => {
                    slots.0.push((index, None, Some(u64::from(word >> 10 & 0xfff) * 8)));
                }
                // `nop; adr xD, f`, made of the pair: it is one again, as
                // the function may be too far now.
                _ if word & 0x9f00_0000 == 0x1000_0000 => {
                    let first = at.checked_sub(4)?;
                    let whole = placed.instruction(first)? == NOP
                        && section.beside(n, rela.offset.checked_sub(4)?, &PAGES)
                        && formed(word, place, 0) == was;
                    whole.then_some(())?;
                    let register = word & 31;
                    let from = page(placed.address_of(first));
                    let high = form(0x9000_0000 | register, page(now).wrapping_sub(from).cast_signed() >> 12)?;
                    let low = 0x9100_0000 | (now as u32 & 0xfff) << 10 | register << 5 | register;
                    placed.put(found, first, &high.to_le_bytes());
                    placed.put(found, at, &low.to_le_bytes());
                }
                _ => return None,
            }
            Some(())
        }
        _ => None,
    }
}

#[test]
fn an_adr_holds_a_distance_within_a_megabyte() {
    for distance in [-(1 << 20), -5, 0, 3, (1 << 20) - 1] {
        let word = form(0x1000_0007, distance).unwrap();
        assert_eq!(word & 0x9f00_001f, 0x1000_0007);
        assert_eq!(formed(word, 0x4000_0000, 0), 0x4000_0000_u64.wrapping_add_signed(distance));
        let word = form(0x9000_0007, distance).unwrap();
        assert_eq!(formed(word, 0x4_0000_0000, 12), 0x4_0000_0000_u64.wrapping_add_signed(distance << 12));
    }
    assert!(form(0x1000_0007, 1 << 20).is_none() && form(0x1000_0007, -(1 << 20) - 1).is_none());
}
