//! The object that holds a merged tree. The proof of what it says to a
//! linker is in `verification/aeneas/ResourceObject.lean`.
#![expect(clippy::needless_range_loop, reason = "the Lean proof reads the loop by index")]

fn half(out: &mut Vec<u8>, value: u16) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn word(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

/// A static symbol.
fn symbol(out: &mut Vec<u8>, name: &[u8; 8], value: u32, section: u16) {
    out.extend_from_slice(name);
    word(out, value);
    half(out, section);
    half(out, 0);
    // The storage class, and no auxiliary records.
    half(out, 3);
}

/// Wraps a `.rsrc` payload in a one-section COFF object with ADDR32NB
/// relocations at `relocations` against the section symbol `$R000000`.
/// i386's also has cvtres's `@feat.00` of 0x11, SafeSEH-compatible.
pub fn wrap(resource: &[u8], relocations: &[usize], machine: u16, timestamp: u32) -> Option<Vec<u8>> {
    let i386 = machine == 0x14c;
    let reloc_table = 60usize.checked_add(resource.len())?;
    let symbols = reloc_table.checked_add(relocations.len() * 10)?;
    let mut out = Vec::with_capacity(symbols.checked_add(40)?);
    half(&mut out, machine);
    half(&mut out, 1);
    word(&mut out, timestamp);
    word(&mut out, u32::try_from(symbols).ok()?);
    word(&mut out, if i386 { 2 } else { 1 });
    word(&mut out, 0);
    out.extend_from_slice(b".rsrc\0\0\0");
    word(&mut out, 0);
    word(&mut out, 0);
    word(&mut out, u32::try_from(resource.len()).ok()?);
    word(&mut out, 60);
    word(&mut out, u32::try_from(reloc_table).ok()?);
    word(&mut out, 0);
    half(&mut out, u16::try_from(relocations.len()).ok()?);
    half(&mut out, 0);
    word(&mut out, 0x4040_0040); // read-only initialized data, eight-byte alignment
    out.extend_from_slice(resource);
    // ADDR32NB: ARM64's 2, AMD64's 3, i386's 7 (DIR32NB).
    let kind = match machine {
        0xaa64 => 2,
        0x14c => 7,
        _ => 3,
    };
    for index in 0..relocations.len() {
        word(&mut out, u32::try_from(relocations[index]).ok()?);
        word(&mut out, 0);
        half(&mut out, kind);
    }
    symbol(&mut out, b"$R000000", 0, 1);
    if i386 {
        symbol(&mut out, b"@feat.00", 0x11, 0xffff); // absolute
    }
    // An empty string table.
    word(&mut out, 4);
    Some(out)
}
