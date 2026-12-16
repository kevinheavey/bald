use super::locate;
use bald_elf_replace_elf::Symbol;
use bald_elf_types::{STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC};

/// Check one published ELF row for every combination of liveness, placement
/// and current owner, including a live losing weak definition.
#[kani::proof]
#[kani::unwind(10)]
fn live_owners_publish_the_winning_body_and_pin() {
    let (base, displacement, pin, split, size): (u64, u64, u64, u64, u64) = kani::any();
    let (in_section, placed, live, winner, local, weak): (bool, bool, bool, bool, bool, bool) = kani::any();
    let spelling: u8 = kani::any();
    kani::assume(spelling.is_ascii_lowercase());
    let name = [spelling];
    let binding = if local {
        STB_LOCAL
    } else if weak {
        STB_WEAK
    } else {
        STB_GLOBAL
    };
    let mut input = [0u8; 24];
    input[4] = (binding << 4) | STT_FUNC;
    input[6] = u8::from(in_section);
    input[8..16].copy_from_slice(&displacement.to_le_bytes());
    input[16..].copy_from_slice(&size.to_le_bytes());
    let symbol = Symbol::read(&input, 0).unwrap();
    let defined = locate(
        symbol,
        &[None, placed.then_some(base)],
        &[false, live],
        || &name,
        |asked| {
            assert!(asked == name);
            winner.then_some(pin)
        },
    );
    if !(in_section && placed && live && (local || winner)) {
        assert!(defined.unwrap().is_none());
        return;
    }
    let body = base.checked_add(displacement);
    if local && body.is_none() {
        assert!(defined.is_err());
        return;
    }
    let def = defined.unwrap().unwrap();
    assert!(def.name == name);
    let offset: u32 = kani::any();
    let output_section = |value| if value < split { 7 } else { 8 };
    let thunk_size: u64 = kani::any();
    let rows = def.rows(offset, super::JumpSize(thunk_size), output_section, |_| unreachable!());
    let Some(body) = body else {
        assert!(rows.is_err());
        return;
    };
    let (ordinary, exported) = rows.unwrap();
    // Decode each ELF field independently at its wire offset.
    let address = if local { body } else { pin };
    let extent = if address == body { size } else { thunk_size };
    for (encoded, address, bytes) in [(ordinary.encode(), body, size), (exported.encode(), address, extent)] {
        assert!(encoded[..4] == offset.to_le_bytes());
        assert!(encoded[4] == input[4] && encoded[5] == 0);
        assert!(u16::from_le_bytes([encoded[6], encoded[7]]) == if address < split { 7 } else { 8 });
        assert!(encoded[8..16] == address.to_le_bytes());
        assert!(encoded[16..] == bytes.to_le_bytes());
    }
    kani::cover!(!local && pin < split && body >= split, "a pinned global moves to another output section");
}
