//! RISC-V's references to a function: what a link leaves of each.
use super::{Found, Move, Section, distance, require};
use bald_elf_replace_elf::Rela;
use bald_elf_types::{
    R_RISCV_32, R_RISCV_32_PCREL, R_RISCV_64, R_RISCV_GOT_HI20, R_RISCV_HI20, R_RISCV_LO12_I, R_RISCV_LO12_S,
    R_RISCV_NONE, R_RISCV_PCREL_HI20, R_RISCV_PCREL_LO12_I, R_RISCV_PCREL_LO12_S, R_RISCV_PLT32,
};
use bald_failure::Done;
use bald_failure::Failure::{self, DoesNotFit, Unproven};

/// Whether the low parts of a reference name this one's label, a local
/// symbol of the object.
pub(super) fn paired(kind: u32) -> bool {
    matches!(kind, R_RISCV_PCREL_HI20 | R_RISCV_GOT_HI20)
}

/// The low part `word` adds, in the form of a store if `stores`.
fn low(word: u32, stores: bool) -> i64 {
    let field = if stores { word >> 25 << 5 | word >> 7 & 31 } else { word >> 20 };
    i64::from((field << 20).cast_signed() >> 20)
}

fn with_low(word: u32, stores: bool, value: i64) -> u32 {
    let field = value as u32 & 0xfff;
    if stores { word & 0x01ff_f07f | field >> 5 << 25 | (field & 31) << 7 } else { word & 0xf_ffff | field << 20 }
}

fn high(word: u32) -> i64 {
    i64::from((word & 0xffff_f000).cast_signed())
}

fn with_high(word: u32, value: i64) -> Result<u32, Failure> {
    let high = i32::try_from(value.wrapping_add(0x800)).map_err(|_| DoesNotFit)?;
    Ok(word & 0xfff | high.cast_unsigned() & 0xffff_f000)
}

/// Whether `word` is an instruction with such a low part: one the link
/// made shorter is not.
fn whole(word: u32, stores: bool) -> bool {
    match word & 0x7f {
        // A store; a load, an addition of an immediate and `jalr`.
        0x23 => stores,
        0x03 | 0x13 | 0x1b | 0x67 => !stores,
        _ => false,
    }
}

pub(super) fn field(
    section: &Section<'_>,
    (rela, at): (Rela, usize),
    (to, index): (&Move<'_>, usize),
    found: &mut Found,
) -> Done {
    let placed = section.placed;
    let (was, now) = to.values(rela.addend);
    let word = || placed.instruction(at);
    match rela.kind {
        R_RISCV_NONE => Ok(()),
        R_RISCV_64 => {
            found.words.push((placed.address_of(at), was, now, index));
            Ok(())
        }
        R_RISCV_32 if !section.pie => {
            require(u64::from(word()?) == was)?;
            placed.put(found, at, &u32::try_from(now).map_err(|_| DoesNotFit)?.to_le_bytes());
            Ok(())
        }
        R_RISCV_32_PCREL | R_RISCV_PLT32 => distance(placed, at, (was, now), found),
        R_RISCV_HI20 if !section.pie => {
            // lui
            let value = |address: u64| with_high(0, address.cast_signed());
            require(word()? & 0x7f == 0x37 && high(word()?) as u32 == value(was)?)?;
            placed.put(found, at, &with_high(word()?, now.cast_signed())?.to_le_bytes());
            Ok(())
        }
        R_RISCV_LO12_I | R_RISCV_LO12_S if !section.pie => {
            let stores = rela.kind == R_RISCV_LO12_S;
            // (Relaxed, it adds to a register that never changes.)
            let relaxed = matches!(word()? >> 15 & 31, 0 | 3);
            let holds = low(word()?, stores) & 0xfff == was.cast_signed() & 0xfff;
            require(whole(word()?, stores) && !relaxed && holds)?;
            placed.put(found, at, &with_low(word()?, stores, now.cast_signed()).to_le_bytes());
            Ok(())
        }
        R_RISCV_PCREL_HI20 | R_RISCV_GOT_HI20 => {
            // auipc, and what adds to it.
            let word = word()?;
            require(word & 0x7f == 0x17)?;
            let (label, place) = (section.label.ok_or(Unproven)?, placed.address_of(at));
            let base = place.wrapping_add_signed(high(word));
            let mut parts = Vec::new();
            for n in 0..section.count {
                let part = (section.rows)(n);
                let stores = part.kind == R_RISCV_PCREL_LO12_S;
                if (stores || part.kind == R_RISCV_PCREL_LO12_I) && label(part.sym) == Some(rela.offset) {
                    let at = placed.at(part.offset).ok_or(Unproven)?;
                    let word = placed.instruction(at)?;
                    require(whole(word, stores))?;
                    parts.push((at, word, stores, base.wrapping_add_signed(low(word, stores))));
                }
            }
            let &(_, first, _, target) = parts.first().ok_or(Unproven)?;
            require(parts.iter().all(|part| part.3 == target))?;
            // ld, of the slot.
            if rela.kind == R_RISCV_GOT_HI20 && first & 0x707f == 0x3003 {
                require(parts.iter().all(|part| part.1 & 0x707f == 0x3003))?;
                found.words.push((target, to.was, to.now, index));
                return Ok(());
            }
            require(target == was)?;
            let distance = now.wrapping_sub(place).cast_signed();
            placed.put(found, at, &with_high(word, distance)?.to_le_bytes());
            for (at, word, stores, _) in parts {
                placed.put(found, at, &with_low(word, stores, distance).to_le_bytes());
            }
            Ok(())
        }
        _ => Err(Unproven),
    }
}

#[test]
fn both_parts_of_a_distance_make_it_again() {
    // auipc a0, 0; addi a0, a0, 0; sd a1, 0(a0)
    let (auipc, addi, store) = (0x0000_0517, 0x0005_0513, 0x00b5_3023);
    for distance in [0, 1, 0x7ff, 0x800, 0xfff, 0x12_3800, -1, -0x800, -0x801, -0x12_3456] {
        let first = with_high(auipc, distance).unwrap();
        assert_eq!(first & 0xfff, auipc);
        for (word, stores) in [(addi, false), (store, true)] {
            assert!(whole(word, stores) && !whole(word, !stores));
            let second = with_low(word, stores, distance);
            assert_eq!(with_low(second, stores, 0), word);
            assert_eq!(high(first) + low(second, stores), distance);
        }
    }
    assert!(with_high(auipc, i64::from(i32::MAX)).is_err());
}
