//! x86-64's references to a function: what a link leaves of each.
use super::{Found, Move, Section, distance, require};
use bald_elf_replace_elf::Rela;
use bald_elf_types::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_NONE, R_X86_64_PC32,
    R_X86_64_PC64, R_X86_64_PLT32, R_X86_64_REX_GOTPCRELX, R_X86_64_SIZE32, R_X86_64_SIZE64,
};
use bald_failure::Done;
use bald_failure::Failure::{DoesNotFit, Unproven};

pub(super) fn field(
    section: &Section<'_>,
    (rela, at, calls): (Rela, usize, bool),
    (to, index): (&Move<'_>, usize),
    found: &mut Found,
) -> Done {
    let placed = section.placed;
    let (was, now) = to.values(rela.addend);
    match rela.kind {
        R_X86_64_NONE | R_X86_64_SIZE32 | R_X86_64_SIZE64 => Ok(()),
        R_X86_64_64 => {
            found.words.push((placed.address_of(at), was, now, index));
            Ok(())
        }
        R_X86_64_32 | R_X86_64_32S if !section.pie => immediate(section, at, (was, now), found),
        R_X86_64_PC32 | R_X86_64_PLT32 if calls => Ok(()),
        R_X86_64_PC32 | R_X86_64_PLT32 => distance(placed, at, (was, now), found),
        R_X86_64_PC64 => {
            let place = placed.address_of(at);
            require(place.wrapping_add(u64::from_le_bytes(placed.word(at)?)) == was)?;
            placed.put(found, at, &now.wrapping_sub(place).to_le_bytes());
            Ok(())
        }
        R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX if rela.addend == -4 => {
            match placed.word(at.checked_sub(2).ok_or(Unproven)?)? {
                // `call f` and `jmp f`.
                [0x67, 0xe8] | [0xe9, _] if calls => Ok(()),
                // `lea f(%rip), %reg`.
                [0x8d, modrm] if modrm & 0xc7 == 5 => distance(placed, at, (was, now), found),
                // An instruction with a slot.
                [_, modrm] if modrm & 0xc7 == 5 => {
                    let next = placed.address_of(at).wrapping_add(4);
                    let slot = next.wrapping_add_signed(i32::from_le_bytes(placed.word(at)?).into());
                    found.words.push((slot, to.was, to.now, index));
                    Ok(())
                }
                // `mov $f, %reg`, `test $f, %reg` and the other operations.
                [0xc7 | 0xf7 | 0x81, modrm] if modrm & 0xc0 == 0xc0 && !section.pie => {
                    immediate(section, at, (to.was, to.now), found)
                }
                _ => Err(Unproven),
            }
        }
        _ => Err(Unproven),
    }
}

/// An address in 32 bits, which is one whether or not it is extended by
/// its sign.
fn immediate(section: &Section<'_>, at: usize, (was, now): (u64, u64), found: &mut Found) -> Done {
    let narrow = |address: u64| i32::try_from(address).map_err(|_| DoesNotFit);
    require(i32::from_le_bytes(section.placed.word(at)?) == narrow(was)?)?;
    section.placed.put(found, at, &narrow(now)?.to_le_bytes());
    Ok(())
}
