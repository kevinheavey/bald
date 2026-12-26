use anyhow::{Context as _, Result};
use bald_coff::CoffObject;
use bald_coff_types::{Reloc, Symbol};
use bald_pe_local_rvas::{LocalRvas, Locals};
use bald_pe_names::names::NameMap;
use bald_pe_output_field::Failure;
use bald_pe_placements::Placements;
use bald_pe_reloc_field::{RelocInput, debug};
use bald_pe_write_plan::{Def, NO_RVA, OutSec, RelocTarget};
use bald_pe_write_types::OutputSectionId;

pub type Fallback<'a> = dyn Fn(usize, Reloc) -> Option<RelocTarget> + Sync + 'a;

#[cold]
fn refused(failure: Failure, kind: debug::Kind, object: &str) -> anyhow::Error {
    let name = match kind {
        debug::Kind::Offset => "SECREL",
        debug::Kind::Number => "SECTION",
        debug::Kind::Rva => "ADDR32NB",
    };
    if let Failure::Outside(_) = failure {
        return anyhow::anyhow!("{object}: debug {name} field is out of bounds");
    }
    anyhow::anyhow!("{object}: debug {name} relocation value exceeds 32 bits")
}

pub struct Context<'a, 'data> {
    pub placements: &'a [Placements],
    pub definitions: &'a NameMap<'data, Def>,
    pub local_rvas: &'a LocalRvas,
    pub output_sections: &'a [OutSec],
    /// `section_starts(output_sections)`.
    pub section_starts: &'a [u64],
    pub image_base: u64,
    pub fallback: &'a Fallback<'a>,
}

/// Where each header number's section starts, indexed by number. A merged
/// source section keeps its own RVA (its destination's plus the merge
/// offset) under its destination's number, so the destination is the
/// lowest RVA that number names. Section-relative offsets (SECREL, PDB
/// publics) count from there, as image relocations do from the canonical
/// section.
pub fn section_starts(output_sections: &[OutSec]) -> Vec<u64> {
    let count = output_sections.iter().map(OutSec::number).max().map_or(0, usize::from);
    let mut starts = vec![u64::MAX; count + 1];
    for section in output_sections {
        let start = &mut starts[usize::from(section.number())];
        *start = (*start).min(section.rva);
    }
    starts
}

impl<'a> Context<'a, '_> {
    /// `output`'s RVA, or for a merged source its destination's: where
    /// offsets in the header section it is numbered as count from.
    pub fn section_start(&self, output: &OutSec) -> u64 {
        match output.number() {
            0 => output.rva,
            number => self.section_starts.get(usize::from(number)).copied().unwrap_or(output.rva).min(output.rva),
        }
    }

    /// One object's local symbol RVAs and section placements; `state` names
    /// the consumer in the error for a missing object.
    pub fn object(
        &self,
        object: &'a CoffObject<'_>,
        object_index: usize,
        state: &str,
    ) -> Result<(Locals<'a>, &'a Placements)> {
        let placements = self
            .placements
            .get(object_index)
            .with_context(|| format!("{}: {state} placement state is missing object {object_index}", object.name))?;
        let rvas = self
            .local_rvas
            .object(object_index, object, placements)
            .with_context(|| format!("{}: {state} symbol state is missing object {object_index}", object.name))?;
        Ok((rvas, placements))
    }
}

/// Whether a debug relocation of `symbol` describes code or data that is
/// gone. An external defined in a losing COMDAT copy names the kept copy,
/// which lld-link's records describe.
fn describes_gone(symbol: &Symbol, placements: &Placements) -> Result<bool> {
    if symbol.section_number <= 0 {
        return Ok(false);
    }
    let placement =
        placements.get(symbol.section_number as usize - 1).context("debug symbol names a missing input section")?;
    let external = symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
    Ok(placement.dropped() && !(external && placement.discarded()))
}

/// Apply a debug section's relocations to `debug`, its contents, and note in
/// `gone`, if given, where those are that describe what the image leaves out.
pub fn relocate(
    object: &CoffObject,
    section_index: usize,
    debug: &mut [u8],
    object_index: usize,
    context: &Context<'_, '_>,
    mut gone: Option<&mut Vec<usize>>,
) -> Result<()> {
    let (local_rvas, placements) = context.object(object, object_index, "debug")?;
    // CodeView emits SECREL/SECTION relocation pairs for the same record and
    // symbol. Keep the immediately preceding resolution so the second half of
    // each pair need not repeat symbol, placement, and definition lookups.
    let mut cached_target = None;
    let mut absolute_number = None;
    // An ARM64EC object's debug relocations are ARM64's.
    let machine = bald_coff_types::section_machine(object.header.machine, 0);
    for reloc in object.relocs(section_index) {
        let target = if let Some((symbol, target, is_gone)) = cached_target
            && symbol == reloc.symbol
        {
            if is_gone && let Some(gone) = &mut gone {
                gone.push(reloc.virtual_address as usize);
            }
            target
        } else {
            let sym = object.symbols.get(reloc.symbol.index()).with_context(|| {
                format!(
                    "{}: debug relocation names symbol {} but the table has {}",
                    object.name,
                    reloc.symbol.get(),
                    object.symbols.len()
                )
            })?;
            let is_gone = gone.is_some() && describes_gone(&sym, placements)?;
            if is_gone && let Some(gone) = &mut gone {
                gone.push(reloc.virtual_address as usize);
            }
            let local_rva = local_rvas.get(reloc.symbol.index()).with_context(|| {
                format!("{}: debug symbol state is missing symbol {}", object.name, reloc.symbol.get())
            })?;
            let target = if local_rva != NO_RVA {
                let input = sym
                    .section_number
                    .checked_sub(1)
                    .and_then(|section| usize::try_from(section).ok())
                    .with_context(|| format!("{}: local debug target has no section", object.name))?;
                let out = placements
                    .get(input)
                    .with_context(|| {
                        format!("{}: local debug target names missing section {}", object.name, sym.section_number)
                    })?
                    .out;
                Some(RelocTarget::image(local_rva, Some(out)))
            } else {
                context
                    .definitions
                    .get(object.symbol_name(&sym))
                    .map(|d| RelocTarget::image(d.rva, Some(d.out)))
                    .or_else(|| (context.fallback)(object_index, reloc))
            };
            cached_target = Some((reloc.symbol, target, is_gone));
            target
        };
        let Some(target) = target else {
            continue;
        };
        let out = target.out().or_else(|| {
            (!target.absolute())
                .then(|| bald_pe_write_plan::section_at_rva(context.output_sections, target.rva))
                .flatten()
        });
        let output = out.map(|id| &context.output_sections[id.index()]);
        let section_offset = output
            .map(|section| {
                target
                    .rva
                    .checked_sub(context.section_start(section))
                    .context("debug relocation target precedes its PE section")
            })
            .transpose()?;
        let Some(kind) = debug::kind(machine, reloc.rtype) else {
            continue;
        };
        // Absolute and header symbols use the same sentinel throughout
        // this debug section. Find it once, only if a SECTION needs it.
        let section_number = (kind == debug::Kind::Number).then(|| match output {
            Some(section) => section.number(),
            None => *absolute_number.get_or_insert_with(|| {
                context.output_sections.iter().map(OutSec::number).max().unwrap_or(0).wrapping_add(1)
            }),
        });
        let input = RelocInput {
            target_absolute: target.absolute(),
            machine,
            field: reloc.virtual_address as usize,
            rtype: reloc.rtype,
            target_rva: target.rva,
            target_section_offset: section_offset,
            target_section_number: section_number,
            site_rva: 0,
            image_base: context.image_base,
        };
        debug::apply(debug, kind, &input).map_err(|failure| refused(failure, kind, &object.name))?;
    }
    Ok(())
}

// Retained debug bindings use two impossible output indices for absolute
// values and header addresses. Ordinary definitions keep their compact wire shape.
pub const ABSOLUTE_OUT: u32 = u32::MAX - 1;
pub const HEADER_OUT: u32 = u32::MAX - 2;

pub fn retained(rva: u64, out: OutputSectionId) -> RelocTarget {
    if out.get() == ABSOLUTE_OUT {
        RelocTarget::absolute_value(rva)
    } else {
        RelocTarget::image(rva, (out.get() < HEADER_OUT).then_some(out))
    }
}

pub fn record_missing(
    object: &CoffObject<'_>,
    context: &bald_pe_resolve_target::RelocTargetContext<'_, '_>,
    outputs: &[OutSec],
    definitions: &mut [Option<(u64, OutputSectionId)>],
) -> Option<()> {
    for (si, _) in object.sections.iter().enumerate() {
        if !matches!(object.section_name_at(si), b".debug$S" | b".debug$F") {
            continue;
        }
        for relocation in object.relocs(si) {
            let index = relocation.symbol.index();
            let definition = definitions.get_mut(index)?;
            if context.local_rvas.get(index)? != NO_RVA || definition.is_some() {
                continue;
            }
            let target = bald_pe_resolve_target::resolve_target(
                object,
                &object.symbols.get(index)?,
                relocation.symbol,
                context,
                bald_pe_resolve_target::DiscardedLocal::Winner,
            )
            .ok()?;
            let out = target
                .out()
                .or_else(|| {
                    (!target.absolute()).then(|| bald_pe_write_plan::section_at_rva(outputs, target.rva)).flatten()
                })
                .unwrap_or_else(|| {
                    OutputSectionId::from_u32(if target.absolute() { ABSOLUTE_OUT } else { HEADER_OUT })
                });
            *definition = Some((target.rva, out));
        }
    }
    Some(())
}
