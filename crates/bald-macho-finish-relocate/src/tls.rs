use anyhow::{Result, bail};
use bald_macho_core::{Arch, Def, Placement, is_tlvp_reloc};
use bald_macho_ids::{InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_name_map::NameSet;
use bald_macho_reloc::RelocContext;
use bald_macho_types::S_THREAD_LOCAL_VARIABLES;

struct Scan {
    arch: Arch,
    tlv_imports: bool,
    /// The globals defined in a thread-local descriptor section: a handful,
    /// where `globals` holds every name of the link.
    tlv_globals: NameSet,
}

/// Reject non-TLV relocations that reach a thread-local descriptor, import or
/// definition. Every relocation of the link is visited, so the jobs run in
/// parallel, and an external symbol consults the few thread-local globals
/// rather than every global. The error reported is the earliest job's, as a
/// serial walk finds.
pub fn check(
    par: &bald_par::Par,
    context: &RelocContext<'_>,
    jobs: &[(ObjectId, InputSectionId, Placement)],
    arch: Arch,
) -> Result<()> {
    use rayon::prelude::*;
    let tlv_imports = !context.imports.tlv.is_empty();
    if !tlv_imports
        && !context.out_secs.iter().any(|s| s.flags & bald_macho_types::SECTION_TYPE == S_THREAD_LOCAL_VARIABLES)
    {
        return Ok(());
    }
    let tlv_globals = context
        .globals
        .iter()
        .filter(|&(_, &definition)| is_tlv(context, Some(definition)))
        .map(|(&name, _)| name)
        .collect();
    let scan = Scan { arch, tlv_imports, tlv_globals };
    // Few objects have a thread-local variable of their own or name one, and
    // their symbols say so sooner than all their relocations.
    let concerned: Vec<bool> = (par.iter(context.objects).enumerate())
        .map(|(index, object)| {
            object.sections.iter().any(|section| section.sect_type() == S_THREAD_LOCAL_VARIABLES)
                || (tlv_imports || !scan.tlv_globals.is_empty())
                    && (0..object.symbols.len()).any(|symbol| {
                        let name = context.object_names.get(InputSymbolId::from_indices_unchecked(index, symbol));
                        scan.tlv_globals.contains(&name) || tlv_imports && context.imports.tlv.contains_key(&name)
                    })
        })
        .collect();
    match par
        .iter(jobs)
        .filter(|(object_id, ..)| concerned[object_id.index()])
        .find_map_first(|&(object_id, section_id, _)| check_section(context, &scan, object_id, section_id).err())
    {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn is_tlv(context: &RelocContext<'_>, definition: Option<Def>) -> bool {
    match definition {
        Some(Def::Section { obj, sect, .. }) => {
            context.objects[obj.index()].sections[sect.index()].sect_type() == S_THREAD_LOCAL_VARIABLES
        }
        // What a patch knows of a definition in an unchanged object.
        Some(Def::Common { addr }) => context.out_secs.iter().any(|section| {
            section.flags & bald_macho_types::SECTION_TYPE == S_THREAD_LOCAL_VARIABLES
                && addr.checked_sub(section.addr).is_some_and(|offset| offset < section.extent.allocated())
        }),
        _ => false,
    }
}

/// Whether a name is for where a section or segment starts or ends.
fn is_bound(name: &[u8]) -> bool {
    name.starts_with(b"section$") || name.starts_with(b"segment$")
}

fn check_section(
    context: &RelocContext<'_>,
    scan: &Scan,
    object_id: ObjectId,
    section_id: InputSectionId,
) -> Result<()> {
    let Scan { arch, tlv_imports, ref tlv_globals } = *scan;
    let object = &context.objects[object_id.index()];
    let section = &object.sections[section_id.index()];
    // A 32-bit `__thread_ptr` slot holds the descriptor's address.
    if section.sect_type() == bald_macho_types::S_THREAD_LOCAL_VARIABLE_POINTERS {
        return Ok(());
    }
    for relocation in &section.relocs {
        if is_tlvp_reloc(arch, relocation.r_type())
            || (arch == Arch::Arm64 && relocation.r_type() == bald_macho_types::ARM64_RELOC_ADDEND)
        {
            continue;
        }
        if !relocation.is_extern() {
            if let Some(section) = relocation.symbolnum().checked_sub(1).and_then(|i| object.sections.get(i as usize))
                && section.sect_type() == S_THREAD_LOCAL_VARIABLES
            {
                bail!("{}: non-TLV relocation cannot address a thread-local descriptor", object.name);
            }
            continue;
        }
        let symbol_id = SymbolId::from_raw(relocation.symbolnum());
        let symbol = &object.symbols[symbol_id.index()];
        let own = symbol.is_defined_sect().then_some(Def::Section {
            obj: object_id,
            sect: object.sym_sect[symbol_id.index()],
            value: symbol.n_value,
        });
        let own_tlv = is_tlv(context, own);
        let external = symbol.is_ext();
        let name = (tlv_imports || (external && (own_tlv || !tlv_globals.is_empty())))
            .then(|| context.object_names.get(InputSymbolId::new(object_id, symbol_id)));
        if let Some(name) = name
            && tlv_imports
            && context.imports.tlv.contains_key(&name)
            && context.imports.names.contains(&name)
        {
            bail!("{}: non-TLV relocation cannot address a thread-local import", object.name);
        }
        // An external symbol resolves to its global definition, else its own.
        let thread_local = match name {
            Some(name) if external && own_tlv => is_tlv(context, context.globals.get(&name).copied().or(own)),
            // A bound of a section is a place, not a variable that may be there.
            Some(name) if external => tlv_globals.contains(&name) && !is_bound(object.sym_name(symbol)),
            _ => !external && own_tlv,
        };
        if thread_local {
            // A GOT load of a local definition takes no slot, so this
            // is where it meets the variable: worded as lld's GOT_LOAD.
            use bald_macho_types::{ARM64_RELOC_GOT_LOAD_PAGE21, ARM64_RELOC_GOT_LOAD_PAGEOFF12};
            let got = arch == Arch::Arm64
                && matches!(relocation.r_type(), ARM64_RELOC_GOT_LOAD_PAGE21 | ARM64_RELOC_GOT_LOAD_PAGEOFF12);
            bail!(
                "{}: {} relocation requires that symbol {} not be thread-local",
                object.name,
                if got { "GOT" } else { "non-TLV" },
                String::from_utf8_lossy(object.sym_name(symbol))
            );
        }
    }
    Ok(())
}
