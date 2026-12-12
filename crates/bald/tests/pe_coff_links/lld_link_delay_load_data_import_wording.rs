//! lld-link refuses to delay-load a data import in its own words, naming
//! the import library's member: "cannot delay-load k.lib(k.dll) due to
//! import of data: __declspec(dllimport) dv".

use bald_test_support_drivers::{command_in, uncached_in, write_fixture};
use bald_test_support_pe::pe::P;

#[test]
fn lld_link_refuses_delay_loading_data_in_its_words() {
    let Some(t) = P::with_tools_quiet() else { return };
    std::fs::write(t.path("k.def"), "LIBRARY k.dll\nEXPORTS\ndv DATA\nfn\n").unwrap();
    let lib = command_in("llvm-lib", t.dir.path()).args(["/def:k.def", "/machine:x64", "/out:k.lib"]).output();
    assert!(lib.unwrap().status.success());
    write_fixture(t.path("a.s"), ".text\n.globl start\nstart: movq __imp_dv(%rip), %rax\ncallq *__imp_fn(%rip)\nret\n");
    // lld-link 23 needs the delay-load helper before it checks the imports.
    write_fixture(t.path("dh.s"), ".text\n.globl __delayLoadHelper2\n__delayLoadHelper2: ret\n");
    for name in ["a", "dh"] {
        let mc = command_in("llvm-mc", t.dir.path())
            .args(["-filetype=obj", "-triple", "x86_64-pc-windows-msvc", &format!("{name}.s")])
            .args(["-o", &format!("{name}.obj")])
            .output();
        assert!(mc.unwrap().status.success());
    }
    let out = uncached_in(bald_test_support_base::bald_executable(), t.dir.path())
        .args([
            "-flavor",
            "link",
            "--no-fork",
            "/entry:start",
            "/subsystem:console",
            "/nodefaultlib",
            "a.obj",
            "dh.obj",
            "k.lib",
        ])
        .args(["/delayload:k.dll", "/out:out.exe"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("cannot delay-load k.lib(k.dll) due to import of data: __declspec(dllimport) dv"),
        "{stderr}"
    );
}
