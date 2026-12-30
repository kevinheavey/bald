//! GNU ld's PE script has the sections of one name together in `.text` and
//! `.data`, such as `.jcr`, whose entries a program walks up to a null
//! pointer. Bald kept the order of the inputs instead, so what other files
//! had in `.data` came in between.

use bald_test_support_pe::pe::P;
use std::process::Command;

#[test]
fn gnu_pe_sections_of_one_name_stay_together_in_text_and_data() {
    let Some(t) = P::with_extra_tools(&["x86_64-w64-mingw32-as", "x86_64-w64-mingw32-ld"]) else { return };
    let run = |program: &str, args: &[&str]| {
        let output =
            Command::new(program).env("BALD_CACHE", "0").current_dir(t.dir.path()).args(args).output().unwrap();
        assert!(output.status.success(), "{program} {args:?}: {}", String::from_utf8_lossy(&output.stderr));
    };
    let names = [
        (".data", "dw"),
        (".data2", "dw"),
        (".data$x", "dw"),
        (".jcr", "dw"),
        (".data_cygwin_nocopy", "dw"),
        (".glue_7t", "xr"),
        (".glue_7", "xr"),
        (".gcc_exc", "xr"),
        (".gcc_except_table", "dr"),
    ];
    // Each file has them in the opposite order of the script.
    for (file, start) in [("a", ".text\n.globl start\nstart: ret\n"), ("b", "")] {
        let mut source = String::from(start);
        for (at, (name, flags)) in names.iter().enumerate().rev() {
            source += &format!(".section {name},\"{flags}\"\n.ascii \"<{file}{at}>\"\n");
        }
        std::fs::write(t.path(&format!("{file}.s")), source).unwrap();
        run("x86_64-w64-mingw32-as", &[&format!("{file}.s"), "-o", &format!("{file}.o")]);
    }
    let inputs = ["-m", "i386pep", "-e", "start", "a.o", "b.o", "-o"];
    run("x86_64-w64-mingw32-ld", &[&inputs[..], &["ld.exe"]].concat());
    let bald = bald_test_support_base::bald_executable();
    run(bald.to_str().unwrap(), &[&["-flavor", "ld.bfd"], &inputs[..], &["bald.exe"]].concat());
    let order = |image: &str| -> Vec<String> {
        let bytes = std::fs::read(t.path(image)).unwrap();
        (bytes.windows(4).filter(|tag| tag[0] == b'<' && tag[3] == b'>' && tag[2].is_ascii_digit()))
            .map(|tag| String::from_utf8_lossy(tag).into_owned())
            .collect()
    };
    let expected: Vec<String> =
        [5, 6, 7, 8, 0, 1, 2, 3, 4].iter().flat_map(|at| ["a", "b"].map(|file| format!("<{file}{at}>"))).collect();
    assert_eq!(order("ld.exe"), expected, "GNU ld");
    assert_eq!(order("bald.exe"), expected);
}
