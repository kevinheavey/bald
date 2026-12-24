//! rustc rebuilds a crate, a dependency's rlib or the binary's own units on
//! the command line, with its codegen units repartitioned after an edit: units come and go and functions move between them, every
//! unit's name carries a fresh per-invocation token, and generic instances
//! are COMDATs that several units define. A patch adds the new units and
//! removes the gone ones, as a full link would select them.
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, assert_exit_in_prefix, has, run, tools};
use std::path::PathBuf;
use std::process::Command;

/// An rlib's codegen units: each (unit, its functions: (name, value, shared)).
type Units<'a> = [(&'a str, &'a [(&'a str, u32, bool)])];

/// A function `name` returning `value`, as rustc emits one: in a COMDAT of its
/// own, unique (`one_only`), or a generic instance any unit may define
/// (`discard`).
fn function(name: &str, value: u32, shared: bool) -> String {
    let policy = if shared { "discard" } else { "one_only" };
    format!(
        ".section .text${name},\"xr\",{policy},{name}\n.globl {name}\n.p2align 4\n{name}: movl ${value}, %eax\nret\n"
    )
}

fn compile(t: &P, file: &str, source: &str) {
    std::fs::write(t.path("unit.s"), source).unwrap();
    run(Command::new("clang")
        .args(["-target", "x86_64-pc-windows-msvc", "-c"])
        .arg(t.path("unit.s"))
        .arg("-o")
        .arg(t.path(file)));
}

/// The rlib of `units`: each (codegen unit, its functions).
fn rlib(t: &P, token: &str, units: &Units<'_>) {
    archive(
        t,
        "dep",
        token,
        units.iter().map(|(unit, functions)| {
            (*unit, functions.iter().map(|&(name, value, shared)| function(name, value, shared)).collect())
        }),
    );
}

/// Crate `krate`'s rlib of `units`: each (codegen unit, its assembly).
fn archive<'a>(t: &P, krate: &str, token: &str, units: impl IntoIterator<Item = (&'a str, String)>) {
    let _ = std::fs::remove_file(t.path(&format!("lib{krate}.rlib")));
    let mut members = Vec::new();
    for (unit, source) in units {
        let file = format!("{krate}-0123456789abcdef.{unit}.{token}.rcgu.o");
        compile(t, &file, &source);
        members.push(file);
    }
    run(Command::new("llvm-ar").current_dir(t.path("")).args(["crs", &format!("lib{krate}.rlib")]).args(&members));
}

/// An incremental link to `<tag>.exe`, with `<tag>`'s own relink cache: a
/// fresh tag links in full. Without a PDB, the GUID hashes the selection.
fn link(t: &P, tag: &str, pdb: bool) -> String {
    let dep2 = Some(t.path("libdep2.rlib")).filter(|path| path.exists());
    link_inputs(t, tag, pdb, [t.path("bin.0.rcgu.o"), t.path("libdep.rlib")].into_iter().chain(dep2))
}

/// `link`, of `inputs` in their order.
fn link_inputs(t: &P, tag: &str, pdb: bool, inputs: impl IntoIterator<Item = PathBuf>) -> String {
    let mut command = Command::new(bald_executable());
    command
        .args(["--no-fork", "--stats", "/nodefaultlib", "/entry:entry", "/subsystem:console", "/machine:x64"])
        .args(["/incremental", "/opt:noref"]);
    if pdb {
        command.arg("/debug:full").arg(format!("/pdb:{}", t.path(&format!("{tag}.pdb")).display()));
    } else {
        command.arg("/build-id");
    }
    let output = command
        .arg(format!("/out:{}", t.path(&format!("{tag}.exe")).display()))
        .args(inputs)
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
        eprintln!("skipping: needs the COFF tools and llvm-ar");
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
    let steps: &[(&str, &Units<'_>)] = &[
        (
            "1111111",
            &[("aaaa", &[("f_a", 1, false), ("g", 100, true)]), ("bbbb", &[("f_b", 10, false), ("g", 100, true)])],
        ),
        (
            "2222222",
            &[("aaaa", &[("f_a", 2, false), ("g", 100, true)]), ("cccc", &[("f_b", 20, false), ("g", 100, true)])],
        ),
        // The same units, after the order no longer matches the state's.
        (
            "5555555",
            &[("aaaa", &[("f_a", 5, false), ("g", 100, true)]), ("cccc", &[("f_b", 25, false), ("g", 100, true)])],
        ),
        ("3333333", &[("aaaa", &[("f_a", 3, false), ("g", 100, true)]), ("cccc", &[("f_b", 30, false)])]),
        // The binary now calls `f_b` first: its unit is selected first.
        (
            "6666666",
            &[("aaaa", &[("f_a", 6, false), ("g", 100, true)]), ("cccc", &[("f_b", 60, false), ("g", 100, true)])],
        ),
        (
            "4444444",
            &[("aaaa", &[("f_a", 4, false), ("g", 100, true)]), ("bbbb", &[("f_b", 40, false), ("g", 100, true)])],
        ),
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

/// Unit `unit`'s static initializer, a `.CRT$XCU` entry that appends `digit`
/// to `acc` in `base`.
fn initializer(unit: &str, base: u32, digit: u32) -> String {
    format!(
        ".text\ninit_{unit}: movl acc(%rip), %eax\nimull ${base}, %eax\naddl ${digit}, %eax\nmovl %eax, acc(%rip)\n\
         ret\n.section .CRT$XCU,\"dr\"\n.quad init_{unit}\n"
    )
}

/// A unit of crate `krate` defining `name` (returning `value`, and calling
/// `calls` first if any) and, with a `digit`, a static initializer appending
/// it to `acc`, as a `.CRT$XCU` entry.
fn initialized(name: &str, value: u32, calls: Option<&str>, digit: Option<u32>) -> String {
    let initializer = digit.map_or(String::new(), |digit| initializer(name, 10, digit));
    let call = calls.map_or(String::new(), |callee| format!("subq $40, %rsp\ncall {callee}\naddq $40, %rsp\n"));
    function(name, value, false)
        .replace(&format!("{name}: movl ${value}, %eax\n"), &format!("{name}: {call}movl ${value}, %eax\n"))
        + &initializer
}

#[test]
fn units_selected_in_another_order_across_rlibs_keep_initializer_order() {
    if !tools() || !has("llvm-ar") {
        eprintln!("skipping: needs the COFF tools and llvm-ar");
        return;
    }
    for (pdb, initializers) in [(true, true), (false, true), (true, false), (false, false)] {
        across_rlibs(pdb, initializers);
    }
}

fn across_rlibs(pdb: bool, initializers: bool) {
    let t = P::new();
    // The binary runs the initializers between its `.CRT$XCA` and `.CRT$XCZ`
    // markers, then returns what they appended to `acc` and what `callee`
    // returned. It keeps a pointer to `f_d`, so dep2's unit is always
    // selected.
    let bin = |callee: &str| {
        compile(
            &t,
            "bin.0.rcgu.o",
            &format!(
                ".section .CRT$XCA,\"dr\"\nxc_a: .quad 0\n.section .CRT$XCZ,\"dr\"\nxc_z: .quad 0\n\
                 .data\n.globl acc\nacc: .long 0\n.text\n.globl entry\n\
                 entry: pushq %rbx\npushq %rsi\nsubq $40, %rsp\nleaq xc_a(%rip), %rbx\nleaq xc_z(%rip), %rsi\n\
                 next: addq $8, %rbx\ncmpq %rsi, %rbx\njae done\nmovq (%rbx), %rax\ntestq %rax, %rax\nje next\n\
                 call *%rax\njmp next\n\
                 done: call {callee}\nimull $100, acc(%rip), %ecx\naddl %ecx, %eax\naddq $40, %rsp\npopq %rsi\npopq %rbx\nret\n\
                 .section .rdata,\"dr\"\n.quad f_d\n"
            ),
        )
    };
    // (token, the binary's callee, dep's value, dep2's value, whether dep2's
    // unit calls dep's): the binary calls each crate's unit first, then only
    // dep2's, which pulls in dep's after it.
    let steps: &[(&str, &str, u32, u32, bool)] = &[
        ("1111111", "f_a", 1, 2, false),
        ("2222222", "f_a", 3, 4, false),
        ("3333333", "f_d", 5, 6, true),
        ("4444444", "f_d", 7, 8, true),
    ];
    for (step, &(token, callee, a, d, pulls)) in steps.iter().enumerate() {
        if step == 0 || callee != steps[step - 1].1 {
            bin(callee);
        }
        archive(&t, "dep", token, [("aaaa", initialized("f_a", a, None, initializers.then_some(1)))]);
        // At first the binary refers to both units' functions, so they are
        // selected in their archives' order; then only dep2's refers to
        // dep's, which it pulls in after itself.
        let unit = initialized("f_d", d, pulls.then_some("f_a"), initializers.then_some(2));
        archive(&t, "dep2", token, [("dddd", unit)]);
        let log = link(&t, "warm", pdb);
        let fresh = format!("fresh{step}");
        link(&t, &fresh, pdb);
        // Selected in the other order, the initializers run in the other
        // order: the patch would leave their entries where they were.
        if initializers && step == 2 {
            assert!(log.contains("reorders a CRT or TLS table's entries"), "pdb={pdb} step {step}: {log}");
        } else if step > 0 {
            assert!(log.contains("patch-link:"), "pdb={pdb} initializers={initializers} step {step}: {log}");
        }
        if !pdb {
            assert_eq!(guid(&t, "warm"), guid(&t, &fresh), "step {step}: {log}");
        }
        let expected = exit_code(&t, &fresh);
        assert_eq!(exit_code(&t, "warm"), expected, "initializers={initializers} step {step}: {log}");
    }
}

/// After a patch that admitted units selected in another order, a unit the
/// reorder moved nothing across compares its recorded selection
/// dependencies, which are the same in either order: an edit to it patches
/// without selecting again.
#[test]
fn units_the_reorder_moved_nothing_across_patch_without_selecting_again() {
    if !tools() || !has("llvm-ar") {
        eprintln!("skipping: needs the COFF tools and llvm-ar");
        return;
    }
    let t = P::new();
    let bin = |first: &str, second: &str| {
        compile(
            &t,
            "bin.0.rcgu.o",
            &format!(
                ".text\n.globl entry\nentry: subq $40, %rsp\ncall {first}\nmovl %eax, %ecx\ncall {second}\naddl %eax, %ecx\n\
                 call f_d\naddl %ecx, %eax\naddq $40, %rsp\nret\n"
            ),
        )
    };
    let dep = |a: u32, b: u32| {
        let units: &Units<'_> = &[("aaaa", &[("f_a", a, false)]), ("bbbb", &[("f_b", b, false)])];
        rlib(&t, "1111111", units);
    };
    let dep2 = |d: u32| archive(&t, "dep2", "1111111", [("dddd", function("f_d", d, false))]);
    let step = |name: &str| {
        let log = link(&t, "warm", true);
        link(&t, name, true);
        assert_eq!(exit_code(&t, "warm"), exit_code(&t, name), "{name}: {log}");
        log
    };
    bin("f_a", "f_b");
    dep(1, 10);
    dep2(100);
    step("fresh0");
    // The binary calls `f_b` first: dep's units load the other way round.
    bin("f_b", "f_a");
    let log = step("fresh1");
    assert!(log.contains("patch-link:"), "{log}");
    // dep2's unit still loads after both.
    dep2(200);
    let log = step("fresh2");
    assert!(log.contains("patch-link:") && !log.contains("pe-selection-replayed"), "{log}");
    // dep's moved; it refers to nothing, so its dependencies are alike in
    // either order too.
    dep(2, 10);
    let log = step("fresh3");
    assert!(log.contains("patch-link:"), "{log}");
}

/// The binary's own units are on the command line, not in an archive. When
/// an edit moves functions between them, units come and go there, at any
/// place in the order, and a dependency's may in the same build.
#[test]
fn repartitioned_units_on_the_command_line_patch_as_a_full_link_orders_them() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-ar"));
    for pdb in [true, false] {
        repartition_direct(pdb);
    }
}

/// A unit's functions, and the digit its static initializer appends, if any.
type Direct<'a> = (&'a str, &'a [(&'a str, u32, bool)], Option<u32>);
/// The names' token, the units in order, `f_d`'s unit and value in the rlib, and the exit status.
type Step<'a> = (&'a str, &'a [Direct<'a>], (&'a str, u32), i32);

fn repartition_direct(pdb: bool) {
    let t = P::new();
    // Runs the initializers between its `.CRT$XCA` and `.CRT$XCZ` markers,
    // which append base-4 digits to `acc`, then returns ten times the sum of
    // what the functions return, plus `acc`: the exit status shows every
    // definition the image holds and the initializers' order.
    let main = ".section .CRT$XCA,\"dr\"\nxc_a: .quad 0\n.section .CRT$XCZ,\"dr\"\nxc_z: .quad 0\n\
         .data\n.globl acc\nacc: .long 0\n.text\n.globl entry\n\
         entry: pushq %rbx\npushq %rsi\nsubq $40, %rsp\nleaq xc_a(%rip), %rbx\nleaq xc_z(%rip), %rsi\n\
         next: addq $8, %rbx\ncmpq %rsi, %rbx\njae done\nmovq (%rbx), %rax\ntestq %rax, %rax\nje next\n\
         call *%rax\njmp next\n\
         done: call f_a\nmovl %eax, %ebx\ncall f_b\naddl %eax, %ebx\ncall f_d\n\
         addl %ebx, %eax\nimull $10, %eax\naddl acc(%rip), %eax\naddq $40, %rsp\npopq %rsi\npopq %rbx\nret\n";
    let g = ("g", 1, true);
    // A function of a unit that instantiates `g` adds what `g` returns.
    let body = |functions: &[(&str, u32, bool)], (name, value, shared): (&str, u32, bool)| {
        let calls = !shared && functions.contains(&g);
        let source = function(name, value, shared);
        if calls { source.replace("movl", "call g\naddl") } else { source }
    };
    let steps: &[Step<'_>] = &[
        (
            "1111111",
            &[
                ("main", &[], None),
                ("bbbb", &[("f_b", 2, false), g], Some(1)),
                ("dddd", &[("f_a", 3, false), g], Some(2)),
            ],
            ("aaaa", 4),
            110 + 6,
        ),
        // `f_b` moves to a new unit before every other, and its old unit leaves
        // with its initializer.
        (
            "2222222",
            &[("aaaa", &[("f_b", 5, false), g], None), ("main", &[], None), ("dddd", &[("f_a", 3, false), g], Some(2))],
            ("aaaa", 4),
            140 + 2,
        ),
        // A new unit comes between the others, and the rlib is repartitioned too.
        (
            "3333333",
            &[
                ("aaaa", &[("f_b", 5, false), g], None),
                ("main", &[], None),
                ("cccc", &[g], None),
                ("dddd", &[("f_a", 6, false)], Some(2)),
            ],
            ("bbbb", 7),
            190 + 2,
        ),
        // The same units again, one edited.
        (
            "4444444",
            &[
                ("aaaa", &[("f_b", 4, false), g], None),
                ("main", &[], None),
                ("cccc", &[g], None),
                ("dddd", &[("f_a", 6, false)], Some(2)),
            ],
            ("bbbb", 7),
            180 + 2,
        ),
        // The first units come back.
        (
            "5555555",
            &[("main", &[], None), ("bbbb", &[("f_b", 2, false), g], None), ("dddd", &[("f_a", 3, false), g], Some(2))],
            ("aaaa", 4),
            110 + 2,
        ),
        // One unit takes both functions and leaves nothing to the others.
        (
            "6666666",
            &[("main", &[], None), ("eeee", &[("f_a", 9, false), ("f_b", 8, false), g], None)],
            ("aaaa", 4),
            230,
        ),
    ];
    for (step, (token, units, (dep, value), expected)) in steps.iter().enumerate() {
        archive(&t, "dep", token, [(*dep, function("f_d", *value, false))]);
        let mut inputs = Vec::new();
        for &(unit, functions, digit) in *units {
            let file = format!("bin-0123456789abcdef.{unit}.{token}.rcgu.o");
            let source = if unit == "main" {
                main.to_owned() + &function("g", 1, true)
            } else {
                functions.iter().map(|&f| body(functions, f)).collect::<String>()
                    + &digit.map_or(String::new(), |digit| initializer(unit, 4, digit))
            };
            compile(&t, &file, &source);
            inputs.push(t.path(&file));
        }
        inputs.push(t.path("libdep.rlib"));
        let log = link_inputs(&t, "warm", pdb, inputs.clone());
        if step > 0 {
            assert!(log.contains("patch-link:"), "pdb={pdb} step {step}: {log}");
        }
        if !pdb {
            let fresh = format!("fresh{step}");
            link_inputs(&t, &fresh, pdb, inputs.clone());
            assert_eq!(guid(&t, "warm"), guid(&t, &fresh), "step {step}: {log}");
        }
        assert_exit_in_prefix(&t.path("warm.exe"), &t.path("wineprefix"), *expected);
        // rustc deletes a build's objects before the next.
        for input in &inputs {
            std::fs::remove_file(input).unwrap();
        }
    }
}

/// The first edit after a full link moves a function another object calls to
/// a new unit of the rlib, whose layout leaves a jump where the function was.
/// A new static function of the old unit, which fits that place best, stays
/// clear of it.
#[test]
fn a_new_static_function_keeps_clear_of_a_moved_functions_jump() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-ar"));
    for pdb in [true, false] {
        let t = P::new();
        compile(
            &t,
            "bin.0.rcgu.o",
            ".text\n.globl entry\nentry: subq $40, %rsp\ncall f_a\nmovl %eax, %ebx\ncall f_b\naddl %ebx, %eax\n\
             addq $40, %rsp\nret\n",
        );
        let old_unit = |f_a: &str, rest: &str| {
            format!(".section .text,\"xr\",one_only,f_a\n.globl f_a\n.p2align 4\n{f_a}{rest}")
                + &function("f_c", 9, false)
        };
        let unit = old_unit("f_a: movl $1, %eax\nret\n", &function("f_b", 20, false));
        archive(&t, "dep", "1111111", [("aaaa", unit)]);
        link(&t, "warm", pdb);
        // `f_a` returns what the static function does.
        let unit = old_unit("f_a: jmp local\n", "") + ".text\n.p2align 4\nlocal: movl $3, %eax\nret\n";
        archive(&t, "dep", "2222222", [("aaaa", unit), ("bbbb", function("f_b", 40, false))]);
        let log = link(&t, "warm", pdb);
        assert!(log.contains("patch-link:") && log.contains("pe-replace-cold:"), "pdb={pdb}: {log}");
        assert_exit_in_prefix(&t.path("warm.exe"), &t.path("wineprefix"), 43);
    }
}
