//! `-r` (relocatable) Mach-O output merges sections, symbols and relocations
//! into one `MH_OBJECT`. Weak definitions are deduplicated; relocations remain
//! available for the final link.
//!
//! Relocation fields differ depending on whether they name a symbol or section:
//!
//!   * `r_extern == 1` — the field is an ADDEND, independent of where anything
//!     lands. Only `r_symbolnum` needs remapping to the merged symbol table.
//!   * `r_extern == 0` — `r_symbolnum` is a 1-based SECTION index and the
//!     field holds the target's address in the input object's own address
//!     space. Concatenation moves that target, so the stored bytes have to
//!     move with it.
//!
//! For the second case the correction is uniform across every field shape that
//! stores a plain integer: `field += delta_target`, less `delta_self` when the
//! relocation is pc-relative (the pc moved too, and whatever bias the encoding
//! adds — x86-64's `SIGNED_1`/`_2`/`_4` differ here — cancels in the
//! subtraction). A `SUBTRACTOR` contributes with the opposite sign, so a pair
//! whose halves land in differently-shifted sections still nets out correctly.
//!
//! Field shapes that are not a plain integer — arm64's `PAGE21`/`PAGEOFF12`/
//! `BRANCH26`, where the value lives in instruction immediate bits — are
//! rejected because this path does not implement those section-based encodings.
//!
//! Linker optimization hints, data-in-code and DWARF metadata are preserved.
//!
//! Identical C string literals are coalesced, which `S_CSTRING_LITERALS`
//! permits by definition. What is not coalesced is ordinary `__const` data:
//! ld64 folds some of it, but that needs proof nothing depends on two
//! constants having distinct addresses, and a partial object is exactly the
//! input a later link might take such a difference from.
use bald_error::implementation::integer_context as int_context;
use bald_symbol_pattern::bytes::BytePattern;
mod layout;
use anyhow::{Context, Result};
use bald_macho_core::validate_architecture;
use bald_macho_input::MachoObject;
use bald_macho_rel_rewrite::reachability;
use bald_macho_rel_support::{OutSect, OutputSpec, build_output};
use bald_macho_rel_symbols::{SymbolInputs, SymbolPlan, build as build_symbols, merge as merge_globals};

/// `-exported_symbol(s_list)` and `-unexported_symbol(s_list)` with `-r`:
/// a global definition the lists leave out becomes a private extern, which
/// `-r` then makes static (bar `-keep_private_externs`), as ld64 -r does.
pub fn hide_unexported(
    objects: &mut [MachoObject],
    exported: Option<&[BytePattern]>,
    unexported: Option<&[BytePattern]>,
) -> Result<()> {
    if exported.is_none() && unexported.is_none() {
        return Ok(());
    }
    if let Some(patterns) = exported {
        let defined: bald_name_table::KeyedSet<&[u8]> = objects
            .iter()
            .flat_map(|object| {
                object
                    .symbols
                    .iter()
                    .filter(|symbol| symbol.is_ext() && !symbol.is_stab() && is_definition(symbol))
                    .map(|symbol| object.sym_name(symbol))
            })
            .collect();
        for name in patterns.iter().filter(|name| !name.bytes().any(|byte| b"*?[".contains(&byte))) {
            if !(defined.contains(name.as_bytes())) {
                return Err(bald_error::resolution(format!(
                    "undefined symbol {name}, referenced from -exported_symbol(s_list)"
                )));
            }
        }
    }
    let exported = exported.map(bald_symbol_pattern::bytes::PatternSet::new);
    let unexported = unexported.map(bald_symbol_pattern::bytes::PatternSet::new);
    for object in objects {
        let hidden: Vec<usize> = (object.symbols.iter().enumerate())
            .filter(|(_, symbol)| symbol.is_ext() && !symbol.is_stab() && is_definition(symbol))
            .filter(|(_, symbol)| {
                let name = object.sym_name(symbol);
                !(exported.as_ref().is_none_or(|p| p.matches(name))
                    && unexported.as_ref().is_none_or(|p| !p.matches(name)))
            })
            .map(|(index, _)| index)
            .collect();
        for index in hidden {
            object.symbols[index].n_type |= bald_macho_types::N_PEXT;
        }
    }
    Ok(())
}

fn is_definition(symbol: &bald_macho_types::Nlist64) -> bool {
    symbol.is_defined_sect()
        || symbol.is_absolute()
        || symbol.is_common()
        || symbol.n_type_field() == bald_macho_types::N_INDR
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn build_reusing(
    par: &bald_par::Par,
    objects: &mut [MachoObject],
    platform_version: (u32, u32, u32),
    (demangle, error_limit): (bool, usize),
    discard_locals: bool,
    keep_private_externs: bool,
    common_options: (bool, u8),
    oso_prefix: Option<&str>,
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<Vec<u8>> {
    validate_id_capacities(objects)?;
    let arch = validate_architecture(objects.iter().map(|object| (object.name.as_str(), object.cputype)))?;
    if common_options.0 {
        bald_macho_rel_symbols::commons::allocate(objects, (demangle, error_limit), common_options.1)?;
    }
    bald_macho_atoms::split_atoms(par, objects);
    bald_macho_eh_prune::implicit::try_explicit_frame_pointers(par, objects)?;
    let merged_globals = merge_globals(objects, (demangle, error_limit), common_options.1)?;
    let debug_aliases = merged_globals.debug_aliases(objects);
    let live = reachability::plan(par, objects, arch, merged_globals.demoted(), debug_aliases);
    let mut layout = layout::plan(par, objects, &live)?;
    let SymbolPlan { mut strtab, mut syms, sym_map, kept_losers } = build_symbols(SymbolInputs {
        objects,
        merged: &merged_globals,
        place: &layout.place,
        out: &layout.out,
        out_number: &layout.out_number,
        carve: &live.carved_records,
        carve_record: live.record,
        discard_locals,
        keep_private_externs,
        oso_prefix,
    })?;
    bald_macho_rel_rewrite::rewrite(
        objects,
        arch,
        &live,
        &layout.place,
        &layout.folded,
        &mut layout.out,
        &layout.out_number,
        (&sym_map, &kept_losers, &syms),
        reuse,
    )?;
    bald_macho_rel_debug::rebase(objects, &layout.place, &mut layout.out)?;
    pad_eh_frame_gaps(objects, &layout.place, &mut layout.out);
    let atom_starts = |out: &[bald_macho_rel_support::OutSect]| {
        let atoms = objects.iter().enumerate().flat_map(|(oi, object)| {
            (0..object.sections.len()).map(move |si| bald_macho_ids::AtomId::from_indices_unchecked(oi, si))
        });
        atoms
            .filter_map(|atom| layout.place.get(atom))
            .map(|place| (layout.out_number[place.out_sec.index()], out[place.out_sec.index()].addr + place.offset))
            .collect()
    };
    bald_macho_rel_support::eh_frame::extern_eh_frame_pairs(
        arch,
        &atom_starts,
        &mut layout.out,
        &layout.out_number,
        &mut syms,
        &mut strtab,
    )?;
    build_output(OutputSpec {
        objects,
        arch,
        platform_version,
        placements: &layout.place,
        out: &mut layout.out,
        order: &layout.order,
        max_align: layout.max_align,
        filesize: layout.filesize,
        vmsize: layout.vmsize,
        syms: &syms,
        strtab: &strtab,
    })
}

/// Fill what an input's terminator or alignment leaves between `__eh_frame`
/// contributions, as a final link does: zeros there read as the end of the
/// section, hiding every later object's frames from a reader that walks it.
fn pad_eh_frame_gaps(objects: &[MachoObject], place: &bald_macho_core::MachoPlacements, out: &mut [OutSect]) {
    let Some(eh) = out.iter().position(OutSect::is_eh_frame) else {
        return;
    };
    let mut starts: Vec<usize> = (objects.iter().enumerate())
        .flat_map(|(oi, object)| {
            (object.sections.iter().enumerate())
                .filter(|(_, section)| section.is_section(bald_macho_types::SectionKind::EhFrame))
                .filter_map(move |(si, _)| place.get(bald_macho_ids::AtomId::from_indices_unchecked(oi, si)))
        })
        .filter(|placement| placement.out_sec.index() == eh)
        .map(|placement| placement.offset as usize)
        .collect();
    starts.sort_unstable();
    starts.dedup();
    bald_macho_unwind::pad_contribution_gaps(&mut out[eh].bytes, &starts);
}

fn validate_id_capacities(objects: &[MachoObject<'_>]) -> Result<()> {
    u32::try_from(objects.len()).map_err(|e| int_context(e, "Mach-O object count exceeds u32"))?;
    let (sections, symbols) = objects.iter().try_fold((0usize, 0usize), |(section_total, symbol_total), object| {
        let split_section_bound = object
            .sections
            .len()
            .checked_add(object.symbols.len())
            .context("Mach-O -r split-section bound overflows usize")?;
        u32::try_from(split_section_bound)
            .map_err(|error| int_context(error, "Mach-O -r object section count exceeds u32"))?;
        Ok::<_, anyhow::Error>((
            section_total
                .checked_add(split_section_bound)
                .context("aggregate Mach-O -r section count overflows usize")?,
            symbol_total
                .checked_add(object.symbols.len())
                .context("aggregate Mach-O -r symbol count overflows usize")?,
        ))
    })?;
    u32::try_from(sections).map_err(|e| int_context(e, "aggregate Mach-O -r section count exceeds u32"))?;
    u32::try_from(symbols).map_err(|e| int_context(e, "aggregate Mach-O -r symbol count exceeds u32"))?;
    Ok(())
}
