//! A link with more objects than PDB stream indices writes its PDB, as
//! lld-link does: objects without symbols or lines take no module stream.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_pe::pe::pdb_stream;
use std::process::Command;

/// An x64 object with one four-byte `.data` section holding `value`, no
/// symbols and no debug information.
fn bare_object(value: u32) -> Vec<u8> {
    let mut object = Vec::with_capacity(64 + 4 + 4);
    object.extend_from_slice(&0x8664_u16.to_le_bytes());
    object.extend_from_slice(&1_u16.to_le_bytes());
    object.extend_from_slice(&[0; 4]);
    object.extend_from_slice(&64_u32.to_le_bytes()); // symbols follow the data
    object.extend_from_slice(&[0; 8]); // no symbols, no optional header, no flags
    object.extend_from_slice(b".data\0\0\0");
    object.extend_from_slice(&[0; 8]);
    object.extend_from_slice(&4_u32.to_le_bytes());
    object.extend_from_slice(&60_u32.to_le_bytes());
    object.extend_from_slice(&[0; 12]);
    object.extend_from_slice(&0xc030_0040_u32.to_le_bytes());
    object.extend_from_slice(&value.to_le_bytes());
    object.extend_from_slice(&4_u32.to_le_bytes()); // empty string table
    object
}

/// Each DBI module's stream index and module name.
fn modules(pdb: &[u8]) -> Vec<(u16, String)> {
    let dbi = pdb_stream(pdb, 3);
    let size = u32::from_le_bytes(dbi[24..28].try_into().unwrap()) as usize;
    let mut records = &dbi[64..64 + size];
    let mut found = Vec::new();
    while !records.is_empty() {
        let stream = u16::from_le_bytes([records[34], records[35]]);
        let name_end = 64 + records[64..].iter().position(|&byte| byte == 0).unwrap();
        let object_end = name_end + 1 + records[name_end + 1..].iter().position(|&byte| byte == 0).unwrap();
        found.push((stream, String::from_utf8_lossy(&records[64..name_end]).into_owned()));
        records = &records[(object_end + 1).next_multiple_of(4)..];
    }
    found
}

#[test]
fn objects_without_debug_info_past_the_stream_limit_take_no_module_stream() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let main = t.obj_for(
        "main",
        "x86_64-windows-msvc",
        &[],
        ".text\n.globl main\nmain: ret\n\
         .section .debug$S,\"dr\"\n.long 4\n.long 0xf1\n.long finish-symbols\nsymbols:\n\
         constant:\n.short end_constant-constant-2\n.short 0x1107\n\
         .long 0x11\n.short 0x8001\n.short 42\n.asciz \"answer\"\n.p2align 2\nend_constant:\nfinish:\n",
    );
    let count = 65_530_u32;
    std::fs::create_dir(t.path("bare")).unwrap();
    let mut response = format!("{main}\n");
    for i in 0..count {
        let name = format!("bare/{i}.obj");
        std::fs::write(t.path(&name), bare_object(i)).unwrap();
        response.push_str(&name);
        response.push('\n');
    }
    t.write("objects.rsp", &response);
    let output = Command::new(t.bald("bald"))
        .args(["-flavor", "link", "--no-fork"])
        .args(["/entry:main", "/subsystem:console", "/nodefaultlib", "/debug", "/opt:noref"])
        .args(["/pdb:many.pdb", "/out:many.exe", "@objects.rsp"])
        .current_dir(t.path(""))
        .env("BALD_CACHE", "0")
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));

    let found = modules(&std::fs::read(t.path("many.pdb")).unwrap());
    assert_eq!(found.len(), count as usize + 2, "the objects and the linker module");
    let streamed = |name: &str| found.iter().find(|(_, module)| module.ends_with(name)).unwrap().0 != 0xffff;
    assert!(streamed("main.o"), "the object with symbols keeps its stream");
    assert!(streamed("* Linker *"), "the linker module keeps its stream");
    assert!(found.iter().filter(|(_, module)| module.contains("bare")).all(|&(stream, _)| stream == 0xffff));
    if bald_test_support_host_tools::have(&["llvm-pdbutil"]) {
        let dump = t.tool("llvm-pdbutil", &["dump", "--modules", "--globals", "many.pdb"]);
        assert!(dump.contains("answer"), "{}", &dump[..dump.len().min(2000)]);
    }
}
