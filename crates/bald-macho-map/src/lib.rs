use bald_macho_core::{Arch, MachoPlacements, OutSec};
use bald_macho_dylib::MachoDylib;
use bald_macho_ids::{AtomId, OutputSectionId};
use bald_macho_input::MachoObject;
use bald_macho_link_synthetics::common::Symbol as CommonSymbol;
use bald_macho_names::{NameId, NameTable};
use rayon::prelude::*;
use std::collections::HashMap;
use std::path::Path;

/// A symbol's address, size, file and name.
type Row = (u64, u64, usize, String);

pub struct MapInputs<'a> {
    pub output: &'a Path,
    pub arch: Arch,
    pub objects: &'a [MachoObject<'a>],
    pub dylibs: &'a [MachoDylib],
    pub out_secs: &'a [OutSec],
    pub sec_order: &'a [OutputSectionId],
    pub placements: &'a MachoPlacements,
    pub names: &'a NameTable<'a>,
    pub dead_strip: bool,
    pub stub_names: &'a [NameId],
    pub got_names: &'a [NameId],
    pub local_got_names: &'a [NameId],
    pub tlvp_names: &'a [NameId],
    pub common_syms: &'a [CommonSymbol],
}

/// Render a link map in ld64's format (`0x%08llX` numbers, as ld64 and
/// ld64.lld print them): which inputs took part, where each
/// output section landed, and the address and size of every symbol.
///
/// Sizes come from the gap to the next symbol in the same output section,
/// which is what an atom occupies — there is no size field in a Mach-O symbol
/// table to read one from.
pub fn render_map(par: &bald_par::Par, inputs: &MapInputs<'_>) -> String {
    let &MapInputs {
        output,
        arch,
        objects,
        dylibs,
        out_secs,
        sec_order,
        placements,
        names,
        common_syms,
        dead_strip,
        stub_names,
        got_names,
        local_got_names,
        tlvp_names,
    } = inputs;
    use std::fmt::Write;
    let mut m = String::new();
    let _ = writeln!(m, "# Path: {}", bald_input_file_name::of_path(output));
    let _ = writeln!(
        m,
        "# Arch: {}",
        match arch {
            Arch::Arm64 => "arm64",
            Arch::X86_64 => "x86_64",
            Arch::Arm => "armv7",
        }
    );
    // File 0 is everything the linker made up: stubs, the GOT, unwind tables.
    let _ = writeln!(m, "# Object files:");
    let _ = writeln!(m, "[  0] linker synthesized");
    for (i, o) in objects.iter().enumerate() {
        let _ = writeln!(m, "[{:3}] {}", i + 1, o.name);
    }
    for (i, d) in dylibs.iter().enumerate() {
        let _ = writeln!(m, "[{:3}] {}", objects.len() + i + 1, d.install_name);
    }

    let _ = writeln!(m, "# Sections:");
    let _ = writeln!(m, "# Address\tSize    \tSegment\tSection");
    for &si in sec_order {
        let s = &out_secs[si.index()];
        if s.extent.visible() == 0 {
            continue;
        }
        let _ = writeln!(m, "0x{:08X}\t0x{:08X}\t{}\t{}", s.addr, s.extent.visible(), s.segname, s.sectname);
    }

    // Map records carry explicit extents: a linker-created slot and a literal
    // have boundaries even though neither has an nlist symbol.
    let rows = |(oi, obj): (usize, &MachoObject<'_>)| {
        let mut syms: Vec<Row> = Vec::new();
        let mut dead: Vec<(u64, usize, String)> = Vec::new();
        let mut bounds = vec![Vec::new(); obj.sections.len()];
        for (index, symbol) in obj.symbols.iter().enumerate() {
            if symbol.is_defined_sect() {
                bounds[obj.sym_sect[index].index()].push(symbol.n_value);
            }
        }
        for values in &mut bounds {
            values.sort_unstable();
        }
        for (syi, sym) in obj.symbols.iter().enumerate() {
            if sym.is_stab() || !sym.is_defined_sect() {
                continue;
            }
            let name = obj.sym_name(sym);
            if name.is_empty() || name.starts_with(b"l") || name.starts_with(b"L") {
                continue;
            }
            let isect = obj.sym_sect[syi].index();
            // Pruning moves `__eh_frame`'s records from under their labels.
            let Some(sec) =
                obj.sections.get(isect).filter(|sec| !sec.is_section(bald_macho_types::SectionKind::EhFrame))
            else {
                continue;
            };
            let values = &bounds[isect];
            let end = values
                .get(values.partition_point(|&value| value <= sym.n_value))
                .copied()
                .unwrap_or(sec.addr + sec.size);
            let size = end.saturating_sub(sym.n_value);
            let name = String::from_utf8_lossy(name).into_owned();
            match placements.get(AtomId::from_indices_unchecked(oi, isect)) {
                Some(pl) => syms.push((
                    out_secs[pl.out_sec.index()].addr + pl.offset + sym.n_value.wrapping_sub(sec.addr),
                    size,
                    oi + 1,
                    name,
                )),
                None => dead.push((size, oi + 1, name)),
            }
        }
        for (index, sec) in obj.sections.iter().enumerate() {
            let kind = sec.sect_type();
            if !matches!(kind, 2..=5 | 0xe) {
                continue;
            }
            let place = placements.get(AtomId::from_indices_unchecked(oi, index));
            let bytes = obj.section_bytes(sec);
            let mut at = 0;
            while at < bytes.len() {
                let size = if kind == 2 {
                    bytes[at..].iter().position(|&byte| byte == 0).map_or(bytes.len() - at, |n| n + 1)
                } else {
                    match kind {
                        3 => 4,
                        4 => 8,
                        5 => 4,
                        _ => 16,
                    }
                    .min(bytes.len() - at)
                };
                let label = if kind == 2 {
                    format!(
                        "literal string: {}",
                        String::from_utf8_lossy(&bytes[at..at + size.saturating_sub(1)]).escape_debug()
                    )
                } else {
                    format!(
                        "literal {}: {}",
                        size,
                        bytes[at..at + size].iter().map(|b| format!("{b:02x}")).collect::<String>()
                    )
                };
                match place {
                    Some(pl) => syms.push((
                        out_secs[pl.out_sec.index()].addr + pl.offset + at as u64,
                        size as u64,
                        oi + 1,
                        label,
                    )),
                    None => dead.push((size as u64, oi + 1, label)),
                }
                at += size;
            }
        }
        (syms, dead)
    };
    let (mut syms, dead): (Vec<_>, Vec<_>) =
        par.iter(objects).enumerate().map(rows).collect::<Vec<_>>().into_iter().unzip();
    let mut others: Vec<Row> = Vec::new();
    let common_end = out_secs.iter().find(|s| s.sectname == "__common").map_or(0, |s| s.addr + s.extent.visible());
    let mut common_order: Vec<_> = common_syms.iter().collect();
    common_order.sort_unstable_by_key(|symbol| symbol.address);
    for (index, symbol) in common_order.iter().enumerate() {
        let end = common_order.get(index + 1).map_or(common_end, |next| next.address);
        // File indices start at 1 for objects; 0 is the linker itself.
        others.push((
            symbol.address,
            end.saturating_sub(symbol.address),
            symbol.object + 1,
            String::from_utf8_lossy(&names[symbol.name]).into_owned(),
        ));
    }
    // The first dylib that exports each imported name.
    let mut owners: HashMap<&[u8], Option<usize>> = [stub_names, got_names, local_got_names, tlvp_names]
        .into_iter()
        .flatten()
        .map(|&name| (&names[name], None))
        .collect();
    for (index, dylib) in dylibs.iter().enumerate() {
        for symbol in &dylib.exports {
            if let Some(owner) = owners.get_mut(symbol.as_slice()) {
                owner.get_or_insert(objects.len() + index + 1);
            }
        }
    }
    let owner = |name: NameId| owners.get(&names[name]).copied().flatten().unwrap_or(0);
    for section in out_secs {
        let (slots, prefix, width): (Vec<NameId>, &str, u64) =
            match bald_macho_types::SectionKind::of(&section.sectname) {
                bald_macho_types::SectionKind::Stubs => (stub_names.to_vec(), "", u64::from(section.reserved2).max(1)),
                bald_macho_types::SectionKind::Got => {
                    (got_names.iter().chain(local_got_names).copied().collect(), "non-lazy-pointer-to-local: ", 8)
                }
                bald_macho_types::SectionKind::ThreadPtrs => (tlvp_names.to_vec(), "thread-local-pointer: ", 8),
                bald_macho_types::SectionKind::UnwindInfo if section.extent.visible() != 0 => {
                    others.push((section.addr, section.extent.visible(), 0, "compact unwind info".into()));
                    continue;
                }
                bald_macho_types::SectionKind::StubHelper if section.extent.visible() != 0 => {
                    others.push((section.addr, section.extent.visible(), 0, "stub helper".into()));
                    continue;
                }
                bald_macho_types::SectionKind::CompactUnwind
                | bald_macho_types::SectionKind::EhFrame
                | bald_macho_types::SectionKind::ObjcImageInfo
                | bald_macho_types::SectionKind::ModInitFunc
                | bald_macho_types::SectionKind::ModTermFunc
                | bald_macho_types::SectionKind::InitOffsets
                | bald_macho_types::SectionKind::CgProfile
                | bald_macho_types::SectionKind::StubHelper
                | bald_macho_types::SectionKind::ObjcStubs
                | bald_macho_types::SectionKind::UnwindInfo
                | bald_macho_types::SectionKind::Other => continue,
            };
        for (index, name) in slots.into_iter().enumerate() {
            others.push((
                section.addr + index as u64 * width,
                width,
                owner(name),
                format!("{prefix}{}", String::from_utf8_lossy(&names[name])),
            ));
        }
    }
    syms.push(others);
    let mut syms = bald_parallel_write::par_flatten(par, syms);
    par.sort_unstable(&mut syms);
    syms.dedup();
    let _ = writeln!(m, "# Symbols:\n# Address\tSize    \tFile  Name");
    let text = |rows: &[Row]| {
        let mut text = String::new();
        for (address, size, file, name) in rows {
            let _ = writeln!(text, "0x{address:08X}\t0x{size:08X}\t[{file:3}] {name}");
        }
        text.into_bytes()
    };
    let mut parts: Vec<Vec<u8>> = par.chunks(&syms, 4096).map(text).collect();
    // Freeing a name for each of millions of rows takes as long as a phase.
    par.into_iter(syms).with_min_len(4096).for_each(drop);
    parts.insert(0, m.into_bytes());
    if dead_strip {
        let mut m = String::from("# Dead Stripped Symbols:\n#         Size    \tFile  Name\n");
        for (size, file, name) in dead.into_iter().flatten() {
            let _ = writeln!(m, "<<dead>> \t0x{size:08X}\t[{file:3}] {name}");
        }
        parts.push(m.into_bytes());
    }
    String::from_utf8(bald_parallel_write::par_flatten(par, parts)).expect("parts of a map in UTF-8")
}

/// Restore explicitly named dylib inputs in the map's object-file table.
/// Install names describe load commands, while map ownership names input files.
pub fn input_library_names(map: &mut String, libraries: &[(String, String)]) {
    // The table is at the start, before sections and symbols.
    let end = map.find("\n# Sections:\n").map_or(map.len(), |at| at + 1);
    let mut result = String::with_capacity(end);
    for line in map[..end].lines() {
        if line.starts_with('[')
            && let Some((number, name)) = line.split_once("] ")
            && let Some((_, path)) = libraries.iter().find(|(install, _)| install == name)
        {
            result.push_str(number);
            result.push_str("] ");
            result.push_str(path);
        } else {
            result.push_str(line);
        }
        result.push('\n');
    }
    map.replace_range(..end, &result);
}
