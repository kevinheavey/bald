//! rustc rebuilds a dependency's rlib with its codegen units repartitioned
//! after an edit: units come and go and functions move between them, every
//! unit's name carries a fresh per-invocation token, and generic instances
//! are COMDATs that several units define. A patch adds the new units and
//! removes the gone ones, as a full link would select them.
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, has, run, tools};
use std::process::Command;

/// A function `name` returning `value`, as rustc emits one: in a COMDAT of its
/// own, unique (`one_only`), or a generic instance any unit may define
/// (`discard`).
fn function(name: &str, value: u32, shared: bool) -> String {
    let policy = if shared { "discard" } else { "one_only" };
    format!(".section .text${name},\"xr\",{policy},{name}\n.globl {name}\n.p2align 4\n{name}: movl ${value}, %eax\nret\n")
}

fn compile(t: &P, file: &str, source: &str) {
    std::fs::write(t.path("unit.s"), source).unwrap();
    run(Command::new("clang").args(["-target", "x86_64-pc-windows-msvc", "-c"]).arg(t.path("unit.s")).arg("-o").arg(t.path(file)));
}

/// The rlib of `units`: each (codegen unit, its functions).
fn rlib(t: &P, token: &str, units: &[(&str, &[(&str, u32, bool)])]) {
    let _ = std::fs::remove_file(t.path("libdep.rlib"));
    let mut members = Vec::new();
    for (unit, functions) in units {
        let file = format!("dep-0123456789abcdef.{unit}.{token}.rcgu.o");
        let source: String = functions.iter().map(|&(name, value, shared)| function(name, value, shared)).collect();
        compile(t, &file, &source);
        members.push(file);
    }
    run(Command::new("llvm-ar").current_dir(t.path("")).args(["crs", "libdep.rlib"]).args(&members));
}

/// An incremental link to `<tag>.exe`, with `<tag>`'s own relink cache: a
/// fresh tag links in full. Without a PDB, the GUID hashes the selection.
fn link(t: &P, tag: &str, pdb: bool) -> String {
    let mut command = Command::new(bald_executable());
    command
        .args(["--no-fork", "--stats", "/nodefaultlib", "/entry:entry", "/subsystem:console", "/machine:x64"])
        .args(["/incremental", "/opt:noref"]);
    if pdb {
        command.arg("/debug:full").arg(format!("/pdb:{}", t.path(&format!("{tag}.pdb")).display()));
    } else {
        command.arg("--build-id");
    }
    let output = command
        .arg(format!("/out:{}", t.path(&format!("{tag}.exe")).display()))
        .arg(t.path("bin.0.rcgu.o"))
        .arg(t.path("libdep.rlib"))
        .env("BALD_CACHE", t.path(&format!("{tag}.cache")))
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stderr).unwrap()
}

fn guid(t: &P, tag: &str) -> Vec<u8> {
    let image = std::fs::read(t.path(&format!("{tag}.exe"))).unwrap();
    let at = image.windows(4).position(|b| b == b"RSDS").unwrap();
    image[at + 4..at + 20].to_vec()
}

fn exit_code(t: &P, tag: &str) -> Option<i32> {
    if !cfg!(windows) {
        return None;
    }
    Command::new(t.path(&format!("{tag}.exe"))).status().unwrap().code()
}

#[test]
fn repartitioned_rlib_units_patch_as_a_full_link_selects_them() {
    if !tools() || !has("llvm-ar") {
        return;
    }
    for pdb in [true, false] {
        repartition(pdb);
    }
}

fn repartition(pdb: bool) {
    let t = P::new();
    // The binary's own unit calls into the dependency: `f_a` first, or (to
    // select the units in the other order) `f_b` first.
    let bin = |first: &str, second: &str| {
        compile(
            &t,
            "bin.0.rcgu.o",
            &format!(
                ".text\n.globl entry\nentry: subq $40, %rsp\ncall {first}\nmovl %eax, %ecx\ncall {second}\n\
                 addl %eax, %ecx\ncall g\naddl %ecx, %eax\naddq $40, %rsp\nret\n"
            ),
        )
    };
    // (token, units): f_b moves from unit B to a new unit C, which also
    // instantiates the shared `g`; then B comes back.
    let steps: &[(&str, &[(&str, &[(&str, u32, bool)])])] = &[
        ("1111111", &[("aaaa", &[("f_a", 1, false), ("g", 100, true)]), ("bbbb", &[("f_b", 10, false), ("g", 100, true)])]),
        ("2222222", &[("aaaa", &[("f_a", 2, false), ("g", 100, true)]), ("cccc", &[("f_b", 20, false), ("g", 100, true)])]),
        // The same units, after the order no longer matches the state's.
        ("5555555", &[("aaaa", &[("f_a", 5, false), ("g", 100, true)]), ("cccc", &[("f_b", 25, false), ("g", 100, true)])]),
        ("3333333", &[("aaaa", &[("f_a", 3, false), ("g", 100, true)]), ("cccc", &[("f_b", 30, false)])]),
        // The binary now calls `f_b` first: its unit is selected first.
        ("6666666", &[("aaaa", &[("f_a", 6, false), ("g", 100, true)]), ("cccc", &[("f_b", 60, false), ("g", 100, true)])]),
        ("4444444", &[("aaaa", &[("f_a", 4, false), ("g", 100, true)]), ("bbbb", &[("f_b", 40, false), ("g", 100, true)])]),
    ];
    for (step, (token, units)) in steps.iter().enumerate() {
        if *token == "6666666" {
            bin("f_b", "f_a");
        } else if step == 0 {
            bin("f_a", "f_b");
        }
        rlib(&t, token, units);
        let log = link(&t, "warm", pdb);
        let fresh = format!("fresh{step}");
        link(&t, &fresh, pdb);
        if step > 0 {
            assert!(log.contains("patch-link:"), "pdb={pdb} step {step}: {log}");
        }
        if !pdb {
            assert_eq!(guid(&t, "warm"), guid(&t, &fresh), "step {step}: {log}");
        }
        let expected = exit_code(&t, &fresh);
        assert_eq!(exit_code(&t, "warm"), expected, "step {step}: {log}");
    }
}
