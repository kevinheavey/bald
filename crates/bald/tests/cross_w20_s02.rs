//! GNU ld --plt-localentry may omit the caller's TOC reload for a zero local entry.
use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn exported_ppc64_aliases_keep_the_local_entry_in_gnu_mode() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    t.write("aliases.ld", "inner = f; outer = inner;");
    for target in ["powerpc64le-linux-gnu", "powerpc64-linux-gnu"] {
        let obj = t.obj_for(
            "provider",
            target,
            &[],
            r#"
            .abiversion 2
            .text
            .globl f
            .type f,@function
        f:  addis 2,12,.TOC.-f@ha
            addi 2,2,.TOC.-f@l
            .localentry f,.-f
            blr
"#,
        );
        for flavor in ["ld.bfd", "ld.lld"] {
            t.link_ok(&t.bald(flavor), &["-shared", &obj, "aliases.ld"]);
            let table = t.tool("readelf", &["--dyn-syms", "-W", "out"]);
            for name in ["f", "inner", "outer"] {
                let row = table.lines().find(|line| line.split_whitespace().last() == Some(name)).unwrap();
                assert_eq!(
                    row.contains("<localentry>: 8"),
                    name == "f" || flavor == "ld.bfd",
                    "{target} {flavor}: {row}"
                );
            }
        }
    }
}
