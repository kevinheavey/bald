//! Direct Rust name discovery is deliberately outside retained index reuse.
//! Every fallback rebuild reads its current string sections and serializes
//! while its synthetic contributions are alive. Existing GNU-only plans keep
//! their dependency keys and zero-copy path.
use anyhow::{Context, Result};
use bald_binary_read::endian::Endian;
use bald_dwarf_read::Reader;
use bald_input_storage::LinkStorage;
use bald_output_gdb_index::Index;
use bald_output_gdb_inputs::{InputPubs, PubUnit};
use bald_output_gdb_units::{DebugSections, Unit};

pub(super) enum Supplement<'a> {
    Complete(Box<Index<'a>>),
    Declined(String),
}

fn output_units(section: &[u8], endian: Endian) -> Result<Vec<PubUnit<'_>>> {
    bald_output_gdb_index::read_pubs(section, endian)?
        .into_iter()
        .map(|(bytes, _)| {
            let mut reader = Reader::at(bytes, 0)?.with_endian(endian);
            let width = if reader.u32()? == u32::MAX {
                reader.u64()?;
                8
            } else {
                4
            };
            reader.u16()?;
            Ok(PubUnit { bytes, unit_offset: reader.offset(width)? })
        })
        .collect()
}

/// The index's GNU pubnames/pubtypes units, from the inputs or the output.
pub(super) fn pubs<'a>(sections: &DebugSections<'a>, input: Option<&InputPubs<'a>>) -> Result<InputPubs<'a>> {
    Ok(match input {
        Some(input) => InputPubs { names: input.names.clone(), types: input.types.clone() },
        None => InputPubs {
            names: output_units(sections.pubnames, sections.endian)?,
            types: output_units(sections.pubtypes, sections.endian)?,
        },
    })
}

pub(super) fn supplement<'a>(
    par: &bald_par::Par,
    sections: &DebugSections<'a>,
    missing: &[Unit],
    image: super::DebugImage<'_>,
    input: Option<&InputPubs<'a>>,
    hint: &(dyn Fn(usize) + Sync),
    storage: &'a LinkStorage,
) -> Result<Supplement<'a>> {
    let source = super::DiscoverySections::read(par, image)?;
    let discovered = bald_output_gdb_rust::discover(
        par,
        sections,
        &bald_output_gdb_rust::Strings {
            strings: &source.strings,
            offsets: &source.offsets,
            line_strings: &source.line_strings,
            lines: &source.lines,
        },
        missing,
    )?;
    let extra = match discovered {
        bald_output_gdb_rust::Discovery::Complete(extra) => extra,
        bald_output_gdb_rust::Discovery::Unsupported(reason) => {
            return Ok(Supplement::Declined(reason));
        }
    };
    let main = extra.iter().find_map(|unit| unit.main.as_deref()).map(<[u8]>::to_vec);
    // The link owner keeps these names alive through direct serialization to
    // the output mapping. No self-reference or leaked allocation is needed.
    let extra = storage.retain(extra);
    let mut pubs = pubs(sections, input)?;
    for unit in extra {
        pubs.names.push(PubUnit { bytes: &unit.names, unit_offset: unit.unit_offset });
        pubs.types.push(PubUnit { bytes: &unit.types, unit_offset: unit.unit_offset });
    }
    if let Some(nested) = super::nested(par, sections, source, storage)? {
        super::push_nested(&mut pubs, nested);
    }
    // No retained plan can omit these additional string-section dependencies.
    let mut index = bald_output_gdb_index::prepare(par, sections, Some(&pubs), hint)?
        .context("Rust supplement has no compilation units")?;
    if let Some(main) = main {
        index = index.with_rust_main(&main)?;
    }
    Ok(Supplement::Complete(Box::new(index)))
}
