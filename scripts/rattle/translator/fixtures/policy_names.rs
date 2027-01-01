//! Follow the bytes through the quoted version policy, DEF merging,
//! export assignment, and import-library name and ordinal selection.
use bald_pe_definition_types::{DefImport, DefSection, DefinitionSize, ImportLookup, ModuleDefinition};
use bald_pe_export_request::{ExportNumbering, ExportRequest};
use bald_pe_write_types::{ExportRenames, ExportTarget};
use bald_version_script_quoted::node_name_bytes;
use std::num::NonZeroU16;

fn check(raw: &[u8], flags: u8) {
    let quoted = node_name_bytes(raw);
    assert_eq!(quoted.len(), raw.len() + 2);
    assert_eq!(quoted[0], b'"');
    assert_eq!(quoted[quoted.len() - 1], b'"');
    assert_eq!(&quoted[1..quoted.len() - 1], raw);

    let other = flags & 1 != 0;
    let ordinal = flags & 2 != 0;
    let forward = flags & 4 != 0;
    let number = if ordinal { NonZeroU16::new(65535) } else { None };
    let lookup = if ordinal {
        ImportLookup::Ordinal { internal: quoted.clone(), ordinal: 65535 }
    } else {
        ImportLookup::Name { internal: other.then(|| quoted.clone()), name: raw.into() }
    };
    let import = DefImport { module: raw.into(), lookup, its_name: forward.then(|| quoted.clone()) };
    let name: &[u8] = import.symbol().as_ref();
    assert_eq!(name, if ordinal || other { quoted.as_slice() } else { raw });
    assert_eq!(import.ordinal(), number.map(NonZeroU16::get));
    assert_eq!(import.name().map(|s| s.as_slice()), (!ordinal).then_some(raw));

    let target = if forward { ExportTarget::Forwarder(quoted.clone()) } else { ExportTarget::Local(quoted.clone()) };
    let buf = raw.to_vec();
    let address = buf.as_ptr();
    let mut export = ExportRequest::new(buf.into(), target, ExportNumbering::gnu(number, other));
    assert_eq!(export.name.as_ptr(), address);
    if flags != 0 {
        export.renames = Some(Box::new(ExportRenames {
            killed: forward,
            export_as: other.then(|| quoted.clone()),
            import_name: ordinal.then(|| raw.into()),
            mangled_from: forward.then(|| quoted.clone()),
            unprefixed: other,
        }));
    }
    assert_eq!(export.export_as().is_some(), other);
    assert_eq!(export.import_name().is_some(), ordinal);
    let table: &[u8] = export.table_name().as_ref();
    assert_eq!(table, if other { quoted.as_slice() } else { raw });
    let table_storage = table.as_ptr();
    let symbol_storage = name.as_ptr();
    let mut first = ModuleDefinition {
        stack: DefinitionSize::WithCommit(8192, 4096),
        name: Some("discard".into()),
        ..Default::default()
    };
    let next = ModuleDefinition {
        name: Some(raw.into()),
        library: other,
        stack: DefinitionSize::Reserve(0),
        description: Some(quoted.clone()),
        sections: vec![DefSection { name: raw.into(), class: ordinal.then(|| quoted.clone()), flags: "RW".into() }],
        exports: vec![export],
        imports: vec![import],
        ..Default::default()
    };
    first.merge(next);
    assert_eq!(first.imports[0].symbol().as_ptr(), symbol_storage);
    assert_eq!(first.stack.declared(), Some((0, None)));
    assert_eq!(first.stack.image(), Some((0, Some(4096))));
    let assigned = first.exports.pop().unwrap().assign(number.map_or(7, NonZeroU16::get));
    assert_eq!(assigned.table_name().as_ptr(), table_storage);
    let written = assigned.into_symbol();
    assert_eq!(written.name.as_ptr(), address);
    assert_eq!(written.explicit_ordinal, ordinal);
    assert_eq!(written.noname, other);
    assert_eq!(written.forwarder().is_some(), forward);
    assert_eq!(written.local_symbol().is_some(), !forward);
    assert_eq!(written.mangled_from().is_some(), forward);
    assert_eq!(written.unprefixed(), other);
    if let Some(name) = written.export_as() {
        assert_eq!(name.as_ptr(), table_storage);
    } else {
        assert_eq!(table_storage, address);
    }
    let output = first.output_name();
    let gnu = first.image_name(true, forward);
    let llvm = first.image_name(false, forward);
    let header = first.gnu_output_def_header();
    println!("{flags} {quoted:?} {output:?} {gnu:?} {llvm:?} {:?} {:?}", written.import_name(), header);
}

fn main() {
    for flags in 0..8 {
        for raw in [&b""[..], b".", b"dir/path", br"dir\path", b"a/b\\c.dll", b"v.1/x", b"bad\"\0\xff", b"//"] {
            check(raw, flags);
        }
        for byte in 0u8..=255 {
            check(&[b'p', b'/', b'x', byte, b'y', b'\\', byte], flags);
        }
    }
}
