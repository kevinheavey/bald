#![cfg(target_os = "linux")]
//! GNU ld's `.symtab` names an imported definition with its version, as in
//! `value@V1`. A copy relocation also exports the library's other names of
//! the data, in hash order among the program's own exports, which have no version.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::{gnu_ld, have};

#[test]
fn exports_beside_the_names_of_copied_data_have_no_version() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && have(&["clang", "readelf"]) && gnu_ld().is_file(),
        "skipping: needs clang, readelf and GNU ld on an x86-64 Linux ELF host"
    );
    let t = AsmLinks::new();
    let library = t.obj(
        "library",
        ".bss\n.globl value\n.weak one,two,three\n.type value,@object\n.type one,@object\n.type two,@object\n\
         .type three,@object\n.size value,8\n.size one,8\n.size two,8\n.size three,8\n\
         value:\none:\ntwo:\nthree: .zero 8\n",
    );
    let exports: Vec<String> = (0..12).map(|n| format!("own{n}")).collect();
    let labels: String = exports.iter().map(|name| format!(".globl {name}\n{name}: ret\n")).collect();
    let program = t.obj("program", &format!(".text\n.globl _start\n_start: movl value(%rip), %eax\nret\n{labels}"));
    t.write("versions.map", "V1 { value; one; two; three; };");
    let bald = t.bald("ld.bfd");
    t.link_to_ok(&gnu_ld(), "library.so", &["-shared", "--version-script", "versions.map", &library], false);
    for (linker, warm) in [(&gnu_ld(), false), (&bald, false), (&bald, true), (&bald, true)] {
        let warm_flags: &[&str] = if warm { &["--incremental"] } else { &[] };
        t.link_to_ok(linker, "out", &[warm_flags, &["--export-dynamic", &program, "library.so"]].concat(), warm);
        let symbols = Image::read(&t.path("out")).symbol_records(false);
        assert!(symbols.contains_key("value@V1"), "{}: {symbols:?}", linker.display());
        for name in &exports {
            assert!(symbols.contains_key(name.as_str()), "{} {name}: {symbols:?}", linker.display());
        }
    }
}
