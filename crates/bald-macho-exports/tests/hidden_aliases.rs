use bald_macho_core::{Def, MachoPlacements, OutSec, OutputMode, Placement};
use bald_macho_exports::{ExportInputs, collect};
use bald_macho_ids::{AtomId, ObjectId, OutputSectionId};
use bald_macho_names::{NameTable, ObjectNamesBuilder};
use rustc_hash::FxHashSet;
use std::fmt::Write as _;
use std::process::Command;

/// Each alias looks for its target in an object of 120,000 symbols.
#[test]
fn aliases_of_many_hidden_definitions() {
    const MANY: usize = 60_000;
    let source = std::env::temp_dir().join(format!("bald-hidden-aliases-{}.s", std::process::id()));
    let object = source.with_extension("o");
    let mut text = String::new();
    for i in 0..MANY {
        // A visible name shares each address.
        let _ = write!(text, ".private_extern _a{i}\n.globl _b{i}\n_a{i}:\n_b{i}:\nnop\n");
    }
    std::fs::write(&source, text).unwrap();
    let mut clang = Command::new("clang");
    clang.args(["-target", "arm64-apple-macos13", "-c"]).arg(&source).arg("-o").arg(&object);
    assert!(clang.status().unwrap().success());
    let bytes = std::fs::read(&object).unwrap();
    let _ = (std::fs::remove_file(source), std::fs::remove_file(object));
    let objects = [bald_macho_input::parse_bytes("input.o".into(), &bytes).unwrap()];
    let object = &objects[0];
    let mut names = NameTable::default();
    let mut object_names = ObjectNamesBuilder::default();
    let mut globals = bald_macho_name_map::NameMap::default();
    let mut row = object_names.start_object();
    for (index, symbol) in object.symbols.iter().enumerate() {
        let name = names.intern_unchecked(object.sym_name(symbol));
        row.push(name);
        if symbol.is_ext() && symbol.is_defined_sect() {
            let (obj, sect) = (ObjectId::from_usize_unchecked(0), object.sym_sect[index]);
            globals.insert(name, Def::Section { obj, sect, value: symbol.n_value });
        }
    }
    let object_names = object_names.finish();
    let mut placements = MachoPlacements::new([object.sections.len()]);
    let sections: Vec<_> = (object.sections.iter().enumerate())
        .map(|(index, section)| {
            let out_sec = OutputSectionId::from_usize_unchecked(index);
            placements.set(AtomId::from_indices_unchecked(0, index), Some(Placement { out_sec, offset: 0 }));
            OutSec {
                segname: section.segname.to_string(),
                sectname: section.sectname.to_string(),
                flags: section.flags,
                align_pow2: section.align_pow2,
                extent: section.size.into(),
                addr: section.addr,
                offset: 0,
                zerofill: false,
                reserved1: 0,
                reserved2: 0,
                parts: Vec::new(),
            }
        })
        .collect();
    let mut aliases: Vec<_> = (0..MANY).rev().map(|i| (format!("_a{i}"), format!("_alias{i}"))).collect();
    aliases.push(("_absent".into(), "_none".into()));
    let (hidden_weak, dylib_weak_exports) = (bald_macho_name_map::NameSet::default(), FxHashSet::default());
    let result = bald_test_support_par::par(|par| {
        collect(
            par,
            &ExportInputs {
                objects: &objects,
                placements: &placements,
                sections: &sections,
                globals: &globals,
                hidden_weak: &hidden_weak,
                object_names: &object_names,
                common_symbols: &[],
                names: &names,
                aliases: &aliases,
                exported: None,
                unexported: None,
                dylib_weak_exports: &dylib_weak_exports,
                mode: OutputMode::Dylib,
                export_dynamic: false,
                base: 0,
            },
        )
    });
    // The visible definitions in the symbol table's order, then the aliases in theirs.
    assert_eq!(result.exports.len(), 2 * MANY);
    for (export, i) in result.exports[MANY..].iter().zip((0..MANY).rev()) {
        assert_eq!((export.name, export.addr), (format!("_alias{i}").as_bytes(), 4 * i as u64));
    }
}
