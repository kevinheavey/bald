#![cfg(target_os = "linux")]
//! lld's symbol-ordering warnings name the file behind each symbol:
//! `abs.o: unable to order absolute symbol`, `o.o: unable to order
//! undefined symbol`, `libsh.so: unable to order shared symbol`.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::command_in;

#[test]
fn ordering_warnings_name_their_files() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let lib =
        t.object("sh.s", ".globl shfn\n.type shfn,@function\nshfn: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let library = t.path("libsh.so");
    t.link_ok(&["-flavor", "ld.lld", "-shared", lib.to_str().unwrap(), "-o", library.to_str().unwrap()]);
    let main =
        t.object("o.s", ".globl _start\n_start: call undef_fn@PLT\nret\n.section .note.GNU-stack,\"\",@progbits\n");
    let absolute = t.object("abs.s", ".globl absy\nabsy = 0x1234\n.section .note.GNU-stack,\"\",@progbits\n");
    let order = t.write("order.txt", "undef_fn\nabsy\nshfn\n");
    let output = command_in(bald_test_support_base::bald_bfd_executable(), t.path("x").parent().unwrap())
        .args(["-flavor", "ld.lld", "-o", "out", "--unresolved-symbols=ignore-all"])
        .args([main.as_path(), absolute.as_path(), library.as_path()])
        .arg(format!("--symbol-ordering-file={}", order.display()))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    for warning in [
        "o.o: unable to order undefined symbol: undef_fn",
        "abs.o: unable to order absolute symbol: absy",
        "libsh.so: unable to order shared symbol: shfn",
    ] {
        assert!(stderr.lines().any(|line| line.ends_with(warning)), "{warning}: {stderr}");
    }
}

/// Past a few names the referring files are remembered, not searched for again.
#[test]
fn many_undefined_names_warn_with_their_first_file() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let calls = |names: std::ops::Range<usize>| names.map(|i| format!("call u{i}@PLT\n")).collect::<String>();
    // The last file refers to every name, the ones before it to some.
    let mut objects = Vec::new();
    for (name, calls) in [("a", calls(20..30)), ("b", calls(10..25)), ("c", calls(0..40))] {
        let text = format!(".globl f{name}\nf{name}: {calls}.section .note.GNU-stack,\"\",@progbits\n");
        objects.push(t.object(&format!("{name}.s"), &text));
    }
    let names: Vec<usize> = (0..40).map(|i| i * 7 % 40).collect();
    let order = t.write("order.txt", names.iter().map(|i| format!("u{i}\n")).collect::<String>());
    let output = command_in(bald_test_support_base::bald_bfd_executable(), t.path("x").parent().unwrap())
        .args(["-flavor", "ld.lld", "-shared", "-o", "out"])
        .args(&objects)
        .arg(format!("--symbol-ordering-file={}", order.display()))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    let warnings: Vec<_> = stderr.lines().map(|line| line.rsplit('/').next().unwrap()).collect();
    let expected: Vec<_> = names
        .iter()
        .map(|&i| {
            let file = if (20..30).contains(&i) {
                'a'
            } else if (10..20).contains(&i) {
                'b'
            } else {
                'c'
            };
            format!("{file}.o: unable to order undefined symbol: u{i}")
        })
        .collect();
    assert_eq!(warnings, expected, "{stderr}");
}
