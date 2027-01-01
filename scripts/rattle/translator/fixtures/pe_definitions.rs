//! Parse both DEF dialects, then drive the real name decoration, export
//! numbering and import archive writers with the parsed owners.
use bald_pe_definition::{invalid_export_ordinal, parse_module_definition, simple_gnu_export};
use bald_pe_dll_import::definition_imports;
use bald_pe_implib as archive;
use bald_pe_implib_names::{import_symbol, lld_link_import_symbol};
use std::collections::HashSet;

fn read(index: usize, input: &[u8], gnu: bool) -> bool {
    match parse_module_definition("input.def", input, gnu) {
        Ok(def) => {
            let symbols: Vec<_> = def.imports.iter().map(|imp| (imp.symbol(), imp.name(), imp.ordinal())).collect();
            let names: Vec<_> = def
                .exports
                .iter()
                .map(|e| (e.table_name(), e.export_as(), e.import_name(), e.local_target()))
                .collect();
            println!(
                "{index} {gnu} ok {def:?} {symbols:?} {names:?} {:?} {:?} {:?}",
                def.output_name(),
                def.image_name(gnu, true),
                def.gnu_output_def_header()
            );
            true
        }
        Err(err) => {
            println!("{index} {gnu} err {} {:?}", invalid_export_ordinal(&err), format!("{err:#}"));
            false
        }
    }
}

fn names() {
    let file = b"LIBRARY core\nEXPORTS\n add @1\n mul@8 @2 DATA\n @fast@8 @3\n alias=internal @4\n fwd=other.f @8\n hidden @10 PRIVATE\n";
    let parsed = parse_module_definition("names.def", file, true).unwrap();
    let exports: Vec<_> = parsed
        .exports
        .into_iter()
        .map(|entry| {
            let ordinal = entry.ordinal().unwrap();
            let value = entry.assign(ordinal);
            println!("assigned {:?} {ordinal} {:?} {}", value.table_name(), value.target_name(), value.is_forwarder());
            value.into_symbol()
        })
        .collect();
    assert_eq!(exports.len(), 6);
    let dll = b"core\xff.dll";
    for internal in [None, Some(false), Some(true)] {
        println!("output {internal:?} {:?}", archive::definition_file(Some(dll), &exports, internal));
    }
    let all: HashSet<&[u8]> = exports.iter().map(|e| e.name.as_slice()).collect();
    for machine in [0x14c, 0x8664, 0xaa64, 0xa641, 0] {
        for e in &exports {
            println!(
                "decorated {machine} {:?} {:?} {:?}",
                import_symbol(machine, e, &all),
                lld_link_import_symbol(machine, e, false),
                lld_link_import_symbol(machine, e, true)
            );
        }
        for result in [
            archive::import_library(machine, dll, &exports),
            archive::lld_link_import_library(machine, dll, &exports, false),
            archive::lld_link_import_library(machine, dll, &exports, true),
        ] {
            match result {
                Ok(bytes) => {
                    assert!(bytes.starts_with(b"!<arch>\n"));
                    println!("archive {machine} {bytes:?}");
                }
                Err(e) => println!("archive {machine} error {:?}", e.to_string()),
            }
        }
    }
}

fn imports() {
    let file = b"IMPORTS\n local=lib.f\n other=lib.7\n local=alt.g\n extra=core.api.test == fresh\n @fast@8=lib.func\n";
    let d = parse_module_definition("imports.def", file, true).unwrap();
    assert_eq!(d.imports.len(), 5);
    for machine in [0x14c, 0x8664, 0xaa64, 0] {
        match definition_imports(machine, &d.imports) {
            Ok(pairs) => {
                assert_eq!(pairs.len(), 3);
                println!("imports {machine} {pairs:?}");
            }
            Err(e) => println!("imports {machine} error {:?}", e.to_string()),
        }
    }
}

fn main() {
    let cases: &[&[u8]] = &[
        b"",
        b"\xef\xbb\xbfLIBRARY foo\r\nEXPORTS\nbar\r\n",
        b"NAME dir\\lib\nSTACKSIZE 8192,4096\nHEAPSIZE 16384",
        b"LIBRARY foo.dll BASE=0x140000000 VERSION 1.2 EXPORTS bar",
        b"EXPORTS \"STACKSIZE\" \"VERSION\"",
        b"EXPORTS foo @0",
        b"EXPORTS f @65535 NONAME",
        b"EXPORTS f @65536 DATA",
        b"EXPORTS f @0xffff",
        b"EXPORTS f @010",
        b"EXPORTS f NONAME",
        b"EXPORTS @foo@8 @4",
        b"EXPORTS foo==x DATA",
        b"EXPORTS alias=mod.#42",
        b"EXPORTS \"a\nb\"=real\n",
        b"EXPORTS \"never closes",
        b"EXPORTS \"a;b\" ;ignored\n next\n",
        b"IMPORTS bad",
        b"IMPORTS bad=.name",
        b"IMPORTS mod.7",
        b"IMPORTS v=mod.65536",
        b"IMPORTS renamed=\"my lib\".fn",
        b"IMPORTS x=a.b.c.d",
        b"LIBRARY \"foo\xff\"\nEXPORTS\n \"x\xc2\" @9 PRIVATE",
        b"LIBRARY a\0b",
        b"; only a comment\n",
        b"VERSION 1.65536",
        b"STACKSIZE ; comment\n invalid",
        b"SECTIONS .alpha READ WRITE EXECUTE",
        b"DESCRIPTION 'abc'\nNAME test",
        b"EXPORTS foo\nDATA\nEXPORTS bar",
    ];
    let mut good = [0, 0];
    for (n, &gnu) in [false, true].iter().enumerate() {
        for (i, text) in cases.iter().enumerate() {
            good[n] += usize::from(read(i, text, gnu));
        }
        for b in 0u8..=255 {
            let mut text = b"EXPORTS\n \"pre".to_vec();
            text.push(b);
            text.extend_from_slice(b"post\"=target @27\n");
            good[n] += usize::from(read(cases.len() + usize::from(b), &text, gnu));
        }
    }
    assert_eq!(good, [275, 271]);
    println!("accepted {good:?}");
    for value in [b"first".as_slice(), b"one=two", b"_", b"data", b"\xff", b"foo@8", b"a=b=c", b"=target", b"VALUE"] {
        println!(
            "simple {value:?} {:?}",
            simple_gnu_export("test", value).map(|result| result.map_err(|e| e.to_string()))
        );
    }
    names();
    imports();
}
