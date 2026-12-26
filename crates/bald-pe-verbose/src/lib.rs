//! lld-link's `/VERBOSE` reports of what a PE link decides, in Bald's words.
//! Each caller checks the switch first, so a link without it does no more
//! than that check.

use bald_coff::CoffObject;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::folds::Folds;
use bald_pe_write_types::InputSectionRef;
use std::collections::BTreeMap;
use std::io::Write as _;

/// Each input object's linker directives, as its `.drectve` sections spell
/// them (not the command line's, which Bald carries in an object too).
#[cold]
pub fn directives(objects: &[CoffObject<'_>]) {
    let mut out = std::io::stderr().lock();
    for object in objects.iter().filter(|object| object.name != "<command line>") {
        for text in object.raw_directives() {
            let text = trim(text);
            if !text.is_empty() {
                let _ = writeln!(out, "bald: directives in {}: {}", object.name, bstr::BStr::new(text));
            }
        }
    }
}

/// The entry point, when the link chose it from the program's `main`.
#[cold]
pub fn entry(name: &str, inferred: bool) {
    if inferred {
        let _ = writeln!(std::io::stderr(), "bald: inferred entry point {name}");
    }
}

/// Each name auto-import binds to a DLL's import, though no reference asked
/// for one (`__imp_`), with the DLL that provides it.
#[cold]
pub fn auto_imports(names: &[Vec<u8>], imports: &[bald_coff_archive::ShortImport]) {
    let mut out = std::io::stderr().lock();
    let mut firsts = BTreeMap::<&[u8], usize>::new();
    for (at, import) in imports.iter().enumerate() {
        firsts.entry(&import.name).or_insert(at);
    }
    for name in names {
        // The first import of the name itself or without its underscore.
        let bare = name.strip_prefix(b"_").and_then(|bare| firsts.get(bare));
        let provider = firsts.get(name.as_slice()).into_iter().chain(bare).min().map(|&at| &imports[at]);
        let name = bstr::BStr::new(name);
        let _ = match provider {
            Some(import) => writeln!(out, "bald: automatically importing {name} from {}", import.dll),
            None => writeln!(out, "bald: automatically importing {name}"),
        };
    }
}

/// What folding and collection removed: each group of identical sections
/// under the one kept for it, then each section no root reaches. Sections
/// that follow another's fate (associative COMDATs) go unnamed, as they do
/// in lld-link's reports.
#[cold]
pub fn sections(
    objects: &[CoffObject<'_>],
    roles: &[Vec<Option<Comdat>>],
    (selected, kept): (Option<&[Vec<bool>]>, &[Vec<bool>]),
    folds: &Folds,
) {
    let named = |section: InputSectionRef| {
        !matches!(
            roles[section.object().index()].get(section.section().index()),
            Some(Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. }))
        )
    };
    let mut groups: BTreeMap<InputSectionRef, Vec<InputSectionRef>> = BTreeMap::new();
    for &(removed, representative) in folds.rows() {
        if named(removed) {
            groups.entry(representative).or_default().push(removed);
        }
    }
    let mut out = std::io::stderr().lock();
    for (representative, mut removed) in groups {
        let _ = writeln!(out, "bald: selected section {}", label(objects, roles, representative));
        removed.sort_unstable();
        for section in removed {
            let _ = writeln!(out, "bald:   removing identical section {}", label(objects, roles, section));
        }
    }
    let Some(selected) = selected else { return };
    for (object, (before, after)) in selected.iter().zip(kept).enumerate() {
        for (section, _) in before.iter().zip(after).enumerate().filter(|&(_, (&before, &after))| before && !after) {
            let section = InputSectionRef::from_indices_unchecked(object, section);
            if named(section) {
                let _ = writeln!(out, "bald: removing unused section {}", label(objects, roles, section));
            }
        }
    }
}

/// `file:(section)`, as ld names an input section, and the symbol that names
/// it: its COMDAT leader, or else the first external symbol it defines.
fn label(objects: &[CoffObject<'_>], roles: &[Vec<Option<Comdat>>], section: InputSectionRef) -> String {
    let (index, object) = (section.section().index(), &objects[section.object().index()]);
    let header = bstr::BStr::new(object.section_name_at(index));
    let mut here = object.symbols.iter().filter(|symbol| usize::try_from(symbol.section_number) == Ok(index + 1));
    let comdat = object.sections[index].characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0;
    let symbol = match roles[section.object().index()].get(index) {
        Some(Some(Comdat::Leader { key, .. })) => Some(key.name(object)),
        // Another COMDAT's leader, perhaps local: the first symbol after the
        // section's definition.
        _ if comdat => here.find(|symbol| symbol.aux_count == 0).map(|symbol| object.symbol_name(&symbol)),
        _ => here.find(|symbol| symbol.storage_class == 2).map(|symbol| object.symbol_name(&symbol)),
    };
    match symbol {
        Some(symbol) => format!("{}:({header}) defining {}", object.name, bstr::BStr::new(symbol)),
        None => format!("{}:({header})", object.name),
    }
}

/// A `.drectve` section's text without the padding around it.
fn trim(text: &[u8]) -> &[u8] {
    let padding = |byte: &u8| byte.is_ascii_whitespace() || *byte == 0;
    let start = text.iter().position(|byte| !padding(byte)).unwrap_or(text.len());
    let end = text.iter().rposition(|byte| !padding(byte)).map_or(start, |end| end + 1);
    &text[start..end]
}
