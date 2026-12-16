//! DWARF that `/merge` moves into a loaded section is ordinary data there:
//! its absolute addresses take base relocations, as in lld-link, so a
//! rebased DLL reads them right. Unmerged DWARF stays unrelocated.

use bald_test_support_pe::pe::{P, bald_msvc, lld_link, readobj, run};

fn relocations(image: &std::path::Path) -> Vec<String> {
    readobj(&["--coff-basereloc"], image)
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with("Type:") || line.starts_with("Address:"))
        .map(str::to_owned)
        .collect()
}

#[test]
fn merged_dwarf_keeps_its_base_relocations() {
    let Some(p) = P::with_tools() else { return };
    for (triple, prefix, word) in [("x86_64-windows-msvc", "", ".quad"), ("i686-windows-msvc", "_", ".long")] {
        let object = p.assemble(
            &format!("dwarf-{prefix}"),
            triple,
            &format!(
                ".text\n.globl {prefix}start\n{prefix}start: ret\n{prefix}target: .long 7\n\
                 .section .debug_info,\"dr\"\n{word} {prefix}target\n.long 3\n\
                 .section .debug_abbrev,\"dr\"\n.byte 1\n"
            ),
        );
        for merge in [None, Some(".data"), Some(".rdata")] {
            let images =
                [("bald", bald_msvc("start", &p.path("bald.dll"))), ("lld", lld_link("start", &p.path("lld.dll")))]
                    .map(|(name, mut command)| {
                        command
                            .args(["/dll", "/noentry", "/debug:dwarf", "/incremental:no", "/safeseh:no"])
                            .arg(&object);
                        if let Some(merge) = merge {
                            command.arg(format!("/merge:.debug_info={merge}"));
                        }
                        run(command.env("BALD_CACHE", "0"));
                        relocations(&p.path(&format!("{name}.dll")))
                    });
            assert_eq!(images[0], images[1], "{triple} {merge:?}");
            assert_eq!(images[0].is_empty(), merge.is_none(), "{triple} {merge:?}: {:?}", images[0]);
        }
    }
}
