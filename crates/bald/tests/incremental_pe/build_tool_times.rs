//! A build tool may set the times of a link's outputs after it (Siso gives
//! every output of a step one new time when the step left one's bytes as
//! they were: a patch leaves an import library, a null link every output).
//! A patch still applies, its image digest proving the bytes. An image whose
//! bytes changed does not patch.
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::export_rva as export;
use bald_test_support_pe::pe::{P, assert_ok, read_at_rva, stderr, tools};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output};

const TARGET: &str = "x86_64-pc-windows-msvc";

fn link(t: &P, inputs: &[&Path]) -> Output {
    link_with(t, inputs, &[])
}

fn link_with(t: &P, inputs: &[&Path], extra: &[String]) -> Output {
    Command::new(bald_executable())
        .args(["--no-fork", "--stats", "/incremental", "/nodefaultlib", "/entry:entry", "/subsystem:console"])
        .arg("/export:f")
        .arg(format!("/out:{}", t.path("app.exe").display()))
        .args(inputs)
        .args(extra)
        .env_remove("BALD_INTERNAL_TEST_PE_REPLACE")
        .env("BALD_CACHE", t.path("cache").into_os_string())
        .output()
        .unwrap()
}

fn f_value(t: &P) -> u32 {
    let image = t.path("app.exe");
    let mut rva = export(&image, "f");
    let mut code = read_at_rva(&image, rva, 5);
    // An incremental link's export reaches it through a jump thunk.
    if code[0] == 0xe9 {
        rva = rva.wrapping_add(5).wrapping_add(i32::from_le_bytes(code[1..5].try_into().unwrap()) as u64);
        code = read_at_rva(&image, rva, 5);
    }
    assert_eq!(code[0], 0xb8, "{code:x?}");
    u32::from_le_bytes(code[1..5].try_into().unwrap())
}

/// Set the image's modification time to the one it has: its change time moves.
fn retime(t: &P) {
    let file = std::fs::OpenOptions::new().write(true).open(t.path("app.exe")).unwrap();
    let modified = file.metadata().unwrap().modified().unwrap();
    file.set_modified(modified).unwrap();
}

#[test]
fn outputs_whose_times_a_build_tool_set_still_patch() {
    if !tools() {
        return;
    }
    let t = P::new();
    let entry = t.cc_flags(TARGET, "entry.s", ".text\n.globl entry\nentry: call f; ret\n", &[]);
    let f = |value: u32| t.cc_flags(TARGET, "f.s", &format!(".text\n.globl f\nf: mov ${value},%eax; ret\n"), &[]);
    f(1);
    let inputs = [&entry as &Path, &t.path("f.obj")];
    assert_ok(&link(&t, &inputs));
    retime(&t);
    f(2);
    let output = link(&t, &inputs);
    assert_ok(&output);
    let log = stderr(&output);
    assert!(log.contains("pe-replace:") && !log.contains("changed outside the linker"), "{log}");
    assert_eq!(f_value(&t), 2);

    // A rewrite that keeps the size and the modification time is no longer
    // the image the patch state describes: the link is full, and right.
    let image = t.path("app.exe");
    let modified = std::fs::metadata(&image).unwrap().modified().unwrap();
    let mut bytes = std::fs::read(&image).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0x5a;
    std::fs::write(&image, &bytes).unwrap();
    std::fs::OpenOptions::new().write(true).open(&image).unwrap().set_modified(modified).unwrap();
    f(3);
    let output = link(&t, &inputs);
    assert_ok(&output);
    assert!(!stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
    assert_eq!(f_value(&t), 3);
}

/// Siso, after a step: when the step left an output's bytes as they were,
/// every output gets one new time.
fn date_like_siso(before: &[u8], outputs: &[std::path::PathBuf]) {
    if std::fs::read(&outputs[0]).unwrap() == before {
        let now = std::time::SystemTime::now();
        for path in outputs {
            std::fs::OpenOptions::new().write(true).open(path).unwrap().set_modified(now).unwrap();
        }
    }
}

#[test]
fn outputs_a_build_tool_dated_after_a_null_link_still_patch() {
    if !tools() {
        return;
    }
    let t = P::new();
    let entry = t.cc_flags(TARGET, "entry.s", ".text\n.globl entry\nentry: call f; ret\n", &[]);
    let f = |value: u32| t.cc_flags(TARGET, "f.s", &format!(".text\n.globl f\nf: mov ${value},%eax; ret\n"), &[]);
    f(1);
    let inputs = [&entry as &Path, &t.path("f.obj")];
    let outputs = [t.path("app.exe"), t.path("app.pdb")];
    let pdb = ["/debug".to_string(), format!("/pdb:{}", outputs[1].display())];
    let step = || {
        let before = std::fs::read(&outputs[0]).unwrap_or_default();
        let output = link_with(&t, &inputs, &pdb);
        assert_ok(&output);
        date_like_siso(&before, &outputs);
        stderr(&output)
    };
    step();
    let log = step();
    assert!(log.contains("null-link:"), "{log}");
    f(2);
    let log = step();
    assert!(log.contains("pe-replace:") || log.contains("patch-link:"), "{log}");
    assert_eq!(f_value(&t), 2);

    // Bytes rewritten, then both outputs dated alike: no longer the image
    // the patch state describes, so the link is full, and right.
    let mut bytes = std::fs::read(&outputs[0]).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0x5a;
    std::fs::write(&outputs[0], &bytes).unwrap();
    date_like_siso(&bytes, &outputs);
    f(3);
    let log = step();
    assert!(!log.contains("pe-replace:") && !log.contains("patch-link:"), "{log}");
    assert_eq!(f_value(&t), 3);

    // A PDB of the same file and size that no longer names the image (its
    // GUID changed), dated with the image: not the PDB the link wrote.
    assert!(step().contains("null-link:"));
    let image = std::fs::read(&outputs[0]).unwrap();
    let record = image.windows(4).position(|w| w == b"RSDS").unwrap() + 4;
    let guid = &image[record..record + 16];
    let mut pdb = std::fs::read(&outputs[1]).unwrap();
    let mut changed = 0;
    for at in 0..pdb.len() - 16 {
        if &pdb[at..at + 16] == guid {
            pdb[at] ^= 1;
            changed += 1;
        }
    }
    assert!(changed > 0);
    std::fs::OpenOptions::new().write(true).open(&outputs[1]).unwrap().write_all(&pdb).unwrap();
    date_like_siso(&image, &outputs);
    f(4);
    let log = step();
    assert!(log.contains("PE side outputs changed") && !log.contains("pe-replace:"), "{log}");
    assert_eq!(f_value(&t), 4);
}
