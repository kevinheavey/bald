use anyhow::{Context, Result};
use bald_coff::CoffObject;
use bald_pe_comdat::Comdat;
use bald_pe_msvc_ltcg::Sources;

/// The object with the code of all /GL modules, and for each of its sections
/// the PDB module (an index in `pdb_objects`) that has its symbols, if one
/// has. A debugger looks for the lines of an address in the module that the
/// section is a contribution of. `comdats` are those of every object.
pub fn owners(
    objects: &[CoffObject<'_>],
    pdb_objects: &[usize],
    comdats: &[Vec<Option<Comdat<'_>>>],
) -> Result<Option<(usize, Vec<Option<usize>>)>> {
    let sources = Sources::new(objects);
    let mut found = None;
    let mut streams = Vec::new();
    for (module, &index) in pdb_objects.iter().enumerate() {
        if let Some((owner, sections)) = sources.source(&objects[index])? {
            found = Some(owner);
            streams.extend(sections.into_iter().map(|section| (module, section)));
        }
    }
    let Some(owner) = found else { return Ok(None) };
    let object = &objects[owner];
    let mut modules = vec![None; object.sections.len()];
    // A function's own stream starts with a relocation to it, but its later
    // ones can name data of the functions inlined into it, and a module's
    // first stream names whatever is in no COMDAT.
    for count in [1, usize::MAX] {
        for &(module, section) in &streams {
            for reloc in object.relocs(section).take(count) {
                let symbol = object.symbols.get(reloc.symbol.index());
                let target = symbol.and_then(|symbol| usize::try_from(symbol.section_number).ok()?.checked_sub(1));
                if let Some(slot) = target.and_then(|target| modules.get_mut(target)) {
                    slot.get_or_insert(module);
                }
            }
        }
    }
    let comdats = comdats.get(owner).context("missing COMDATs of the LTCG object")?;
    for (section, comdat) in comdats.iter().enumerate() {
        if let Some(Comdat::Associative { parent }) = comdat
            && modules[section].is_none()
        {
            modules[section] = modules[parent.index()];
        }
    }
    Ok(Some((owner, modules)))
}
