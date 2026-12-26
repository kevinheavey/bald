use bald_args_pe::PeArgs;
use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use std::collections::BTreeSet;
/// Diagnostics lld-link, or GNU ld, emits even when the output otherwise links.
pub fn collect(objects: &[CoffObject<'_>], pe: &PeArgs, ld_lld: bool, warnings: &mut Vec<bald_pe_warning::Warning>) {
    if !pe.lld_link && !ld_lld {
        if pe.header.file_alignment > pe.header.section_alignment {
            warnings.push("file alignment > section alignment".into());
        }
        return;
    }
    if let Some(map) = &pe.map
        && pe.map == pe.lld_map
    {
        warnings.push(format!("/lldmap and /map have the same output file '{}'", map.display()).into());
    }
    if pe.pdb.is_some()
        && let Some(path) = &pe.pdb_alt_path
    {
        let mut rest = path.as_str();
        while let Some(start) = rest.find('%') {
            rest = &rest[start + 1..];
            let Some(end) = rest.find('%') else {
                break;
            };
            let name = &rest[..end];
            // lld-link compares the variable names case-insensitively.
            if !name.eq_ignore_ascii_case("_PDB") && !name.eq_ignore_ascii_case("_EXT") {
                warnings.push(
                    format!("only %_PDB% and %_EXT% supported in /pdbaltpath:, keeping %{name}% as literal").into(),
                );
            }
            rest = &rest[end + 1..];
        }
    }
    if pe.section_alignment_given() && !pe.driver {
        warnings.push("/align specified without /driver; image may not run".into());
    }
    if pe.warn_incremental_ref() {
        warnings.push("ignoring '/incremental' because REF is enabled".into());
    }
    if let Some(warning) = pe.incremental_ignored {
        warnings.push(warning.into());
    }
    if !pe.call_graph_order.is_empty() && !pe.ignore_missing_order() {
        missing_call_graph_symbols(objects, pe, warnings);
    }
    let aligned = |value| bald_coff_directive_option::common_alignment(value).map(|(name, _)| name);
    let command_line = pe.directives.iter().filter_map(|directive| directive.strip_prefix("/aligncomm:"));
    let mut names: BTreeSet<&[u8]> = command_line.filter_map(|value| aligned(value.as_bytes())).collect();
    // Compilers align an object's own commons, so its symbols answer first.
    for object in objects {
        let mut wanted: Vec<&[u8]> = object.directive_values(DirectiveOption::AlignComm).filter_map(aligned).collect();
        if wanted.is_empty() {
            continue;
        }
        let own: BTreeSet<&[u8]> = object.symbols.iter().map(|symbol| object.symbol_name(&symbol)).collect();
        wanted.retain(|name| !own.contains(name));
        names.extend(wanted);
    }
    for object in objects {
        if names.is_empty() {
            return;
        }
        for symbol in object.symbols.iter().filter(|symbol| symbol.section_number != 0 || symbol.value != 0) {
            names.remove(object.symbol_name(&symbol));
        }
    }
    for name in names {
        warnings.push(format!("/aligncomm symbol {} not found", String::from_utf8_lossy(name)).into());
    }
}

/// lld-link's warning when neither `/MACHINE` nor an input chose the image's
/// machine, as in a DLL of `.res` files alone.
pub const NO_MACHINE: &str = "/machine is not specified. x64 is assumed";

/// Whether [`NO_MACHINE`] holds: no object but the linker's own names a
/// machine, and no import library's member was loaded.
pub fn no_machine(objects: &[CoffObject<'_>], imports: bool, pe: &PeArgs) -> bool {
    let named = |object: &CoffObject<'_>| {
        object.header.machine != 0 && bald_coff_types::SyntheticObject::of(&object.name).is_none()
    };
    pe.lld_link && pe.machine.is_none() && !imports && !objects.iter().any(named)
}

/// `/CALL-GRAPH-ORDERING-FILE` names that no object's external symbol or
/// section definition has. lld-link looks no further along such a line.
#[cold]
fn missing_call_graph_symbols(objects: &[CoffObject<'_>], pe: &PeArgs, warnings: &mut Vec<bald_pe_warning::Warning>) {
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
    let known: BTreeSet<&[u8]> = objects
        .iter()
        .flat_map(|object| object.symbols.iter().map(move |symbol| (object, symbol)))
        .filter(|(_, symbol)| {
            matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL)
                || symbol.aux_count > 0
        })
        .map(|(object, symbol)| object.symbol_name(&symbol))
        .collect();
    let missing = |name: &&[u8]| !known.contains(name);
    let names: BTreeSet<&[u8]> = (pe.call_graph_order.iter())
        .filter_map(|edge| [edge.caller.as_bytes(), edge.callee.as_bytes()].into_iter().find(missing))
        .collect();
    for name in names {
        let name = String::from_utf8_lossy(name);
        warnings.push(format!("/call-graph-ordering-file: no such symbol: {name}").into());
    }
}
