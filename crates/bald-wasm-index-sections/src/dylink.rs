//! The parts of a `dylink.0` section, which the loader reads.

use bald_wasm_binary::binary::{name, section, uint};

/// Base two logarithms give alignments. The table needs none.
pub fn sizes(out: &mut Vec<u8>, memory: u32, alignment: u32, table: u32) {
    let mut p = Vec::new();
    uint(&mut p, memory);
    uint(&mut p, alignment);
    uint(&mut p, table);
    uint(&mut p, 0);
    section(out, 1, &p);
}

/// Needed libraries have `id` 2, and library paths 5.
pub fn names<'a>(out: &mut Vec<u8>, id: u8, count: u32, rows: impl Iterator<Item = &'a str>) {
    let mut p = Vec::new();
    uint(&mut p, count);
    for row in rows {
        name(&mut p, row);
    }
    section(out, id, &p);
}

/// Exported symbols and their flags.
pub fn exports<'a>(out: &mut Vec<u8>, count: u32, rows: impl Iterator<Item = (&'a str, u32)>) {
    let mut p = Vec::new();
    uint(&mut p, count);
    for (label, flags) in rows {
        name(&mut p, label);
        uint(&mut p, flags);
    }
    section(out, 3, &p);
}

/// The module, name and flags of imported symbols.
pub fn imports<'a>(out: &mut Vec<u8>, count: u32, rows: impl Iterator<Item = (&'a str, &'a str, u32)>) {
    let mut p = Vec::new();
    uint(&mut p, count);
    for (module, label, flags) in rows {
        name(&mut p, module);
        name(&mut p, label);
        uint(&mut p, flags);
    }
    section(out, 4, &p);
}
