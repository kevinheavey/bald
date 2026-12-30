#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{readelf_stdout, sym_addr_opt};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_elf::elf_harness::bald_ld;
use std::process::Command;

#[test]
fn only_data_archive_definitions_upgrade_a_common_symbol() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("common.s", ".text\n.globl _start\n_start: ret\n.comm common,8,8\n");
    for kind in ["function", "gnu_indirect_function", "object"] {
        let source = format!(
            "{}\n.globl common\n.type common,@{kind}\ncommon: {}\n.globl extracted_marker\n.set extracted_marker,23\n",
            if kind == "object" { ".data" } else { ".text" },
            if kind == "object" { ".quad 7" } else { "ret" }
        );
        let object = t.object("provider.s", &source);
        let archive = t.path("libprovider.a");
        Command::new("ar").arg("rcs").arg(&archive).arg(&object).checked_output();
        let image = t.path("image");
        let result = uncached(bald_bfd_executable())
            .arg("--no-fork")
            .arg(&main)
            .input_output(&archive, &image)
            .output()
            .unwrap();
        assert!(result.status.success(), "{kind}: {}", String::from_utf8_lossy(&result.stderr));
        assert_eq!(
            sym_addr_opt(&image, "extracted_marker").is_some(),
            kind == "object",
            "{kind}: {}",
            readelf_stdout(&["-sW"], &image)
        );
    }
}

/// GNU ld walks an archive in order, again after each pass that extracted a
/// member. The walk that extracts the member with the COMMON must pass over
/// a function of that name after it: the next one finds the data definition
/// before it. Bald took the function, and the program wrote to its code.
#[test]
fn a_function_after_the_member_with_a_common_does_not_upgrade_it() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("main.s", ".globl _start\n.text\n_start: ret\n.data\n.quad wanted\n");
    let common = t.object("common.s", ".data\n.globl wanted\nwanted: .quad 0\n.comm shared,8,8\n");
    let define = |kind: &str| {
        let (section, body) = if kind == "object" { (".data", ".quad 5") } else { (".text", "ret") };
        format!(
            "{section}\n.globl shared, {kind}\n.type shared,@{kind}\nshared: {body}\n.size shared,.-shared\n{kind}:\n"
        )
    };
    let data = t.object("data.s", &define("object"));
    for kind in ["function", "gnu_indirect_function"] {
        let function = t.object("function.s", &define(kind));
        for (members, extracted) in [
            (&[&data, &common, &function][..], true),
            (&[&common, &function, &data], true),
            (&[&function, &data, &common], true),
            (&[&function, &common, &function], false),
        ] {
            let archive = t.path("libshared.a");
            let _ = std::fs::remove_file(&archive);
            Command::new("ar").arg("rcs").arg(&archive).args(members).checked_output();
            for group in [false, true] {
                let image = t.path("image");
                let mut command = uncached(bald_bfd_executable());
                command.arg("--no-fork").args(group.then_some("--start-group")).arg(&main).arg(&archive);
                command.args(group.then_some("--end-group")).arg("-o").arg(&image).checked_as("link the archive");
                let symbols = readelf_stdout(&["-sW"], &image);
                assert!(sym_addr_opt(&image, "wanted").is_some(), "{symbols}");
                assert_eq!(sym_addr_opt(&image, "object").is_some(), extracted, "{kind} {members:?}: {symbols}");
                assert!(sym_addr_opt(&image, kind).is_none(), "{kind} {members:?}: {symbols}");
            }
        }
    }
}

#[test]
fn lld_forced_roots_are_read_before_libraries_and_late_entry_roots() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let provider = t.object("forced.s", ".text\n.globl forced\nforced: ret\n.globl marker\n.set marker,23\n");
    let archive = t.path("libforced.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&provider).checked_output();
    let shared = t.path("libforced.so");
    Command::new("ld").arg("-shared").input_output(&provider, &shared).checked_output();
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    for explicit in [false, true] {
        let image = t.path("forced.out");
        let mut cmd = Command::new(&lld);
        cmd.env("BALD_CACHE", "0").args(["--no-fork", "-e", "forced"]);
        if explicit {
            cmd.args(["-u", "forced"]);
        }
        cmd.arg(&archive).arg(&shared).arg("-o").arg(&image).checked_as("forced link");
        // A late entry root uses the DSO; -u extracts the archive first.
        assert_eq!(sym_addr_opt(&image, "marker").is_some(), explicit);
    }
}

#[test]
fn lld_fortran_common_only_consults_archives_read_after_the_common() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("common-order.s", ".text\n.globl _start\n_start: ret\n.comm common,8,8\n");
    let provider = t.object(
        "data-order.s",
        ".data\n.globl common\n.type common,@object\ncommon: .quad 7\n.globl marker\n.set marker,23\n",
    );
    let archive = t.path("liborder.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&provider).checked_output();
    let lld = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &lld).unwrap();
    for grouped in [false, true] {
        for early in [false, true] {
            let image = t.path("common-order.out");
            let mut cmd = Command::new(&lld);
            cmd.env("BALD_CACHE", "0").args(["--no-fork", "--fortran-common"]);
            if grouped {
                cmd.arg("--start-group");
            }
            if early {
                cmd.arg(&archive).arg(&main);
            } else {
                cmd.arg(&main).arg(&archive);
            }
            if grouped {
                cmd.arg("--end-group");
            }
            cmd.arg("-o").arg(&image).checked_as("COMMON link");
            assert_eq!(sym_addr_opt(&image, "marker").is_some(), !early, "grouped={grouped} early={early}");
        }
    }
}

#[test]
fn an_unneeded_dso_does_not_shadow_an_archive_definition() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("need.s", ".text\n.globl _start\n_start: call value\n");
    let provider = t.object("value.s", ".text\n.globl value\nvalue: ret\n.globl marker\n.set marker,23\n");
    let archive = t.path("libvalue.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&provider).checked_output();
    let shared = t.path("libvalue.so");
    Command::new("ld").arg("-shared").input_output(&provider, &shared).checked_output();
    for forced in [false, true] {
        let image = t.path("needed.out");
        let mut cmd = bald_ld();
        cmd.env("BALD_CACHE", "0").args(["--no-fork", "--as-needed"]);
        if forced {
            cmd.args(["-u", "value"]);
        }
        cmd.arg(&shared).arg(&archive);
        if !forced {
            cmd.arg(&main);
        }
        cmd.arg("-o").arg(&image).checked_as("as-needed link");
        // `-u` is a reference in front of the library, which then is needed.
        assert_eq!(sym_addr_opt(&image, "marker").is_some(), !forced);
    }
}

#[test]
fn common_group_upgrades_require_new_undefined_names_and_a_fresh_map_walk() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("gm.s", ".text\n.globl _start\n_start: call x; call y\n");
    let weak = t.object("gw.s", ".text\n.globl x\nx: ret\n.weak s4\ns4: ret\n");
    let data = t.object("gd.s", ".data\n.globl s4\n.type s4,@object\ns4: .quad 7\n.globl gd_m\n.set gd_m,23\n");
    let z = t.object("gz.s", ".text\n.globl z\nz: ret\n");
    for new_undefined in [false, true] {
        for data_first in [false, true] {
            let common = t.object(
                "gc.s",
                &format!(".text\n.globl y\ny: {}\n.comm s4,8,8\n", if new_undefined { "call z; ret" } else { "ret" }),
            );
            let first = t.path("libfirst.a");
            let second = t.path("libsecond.a");
            let _ = std::fs::remove_file(&first);
            let _ = std::fs::remove_file(&second);
            let mut ar = Command::new("ar");
            ar.arg("rcs").arg(&first);
            if data_first {
                ar.arg(&data).arg(&weak);
            } else {
                ar.arg(&weak).arg(&data);
            }
            ar.checked_as("ar first");
            Command::new("ar").arg("rcs").arg(&second).arg(&common).arg(&z).checked_as("ar second");
            let image = t.path("group.out");
            uncached(bald_bfd_executable())
                .arg("--no-fork")
                .arg(&main)
                .arg("--start-group")
                .arg(&first)
                .arg(&second)
                .arg("--end-group")
                .output_file(&image)
                .checked_as("group link");
            assert_eq!(
                sym_addr_opt(&image, "gd_m").is_some(),
                new_undefined,
                "new={new_undefined} data_first={data_first}"
            );
        }
    }
}

#[test]
fn gnu_common_binding_matches_provider_kind_and_input_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object(
        "dso-common.s",
        ".text\n.globl _start\n_start: mov common(%rip),%edi; mov $60,%eax; syscall\n.comm common,8,8\n",
    );
    for kind in ["strong", "weak", "bss", "function"] {
        let body = match kind {
            "bss" => ".bss\ncommon: .zero 8",
            "function" => ".text\n.type common,@function\ncommon: ret",
            _ => ".data\n.type common,@object\ncommon: .quad 19",
        };
        let provider = t.object(
            "dso-common-provider.s",
            &format!(".globl common\n.size common,8\n{}\n{body}\n", if kind == "weak" { ".weak common" } else { "" }),
        );
        let shared = t.path("libcommon.so");
        Command::new("ld").arg("-shared").input_output(&provider, &shared).checked_as("ld shared");
        for as_needed in [false, true] {
            for before in [false, true] {
                // GNU's early weak-provider rule differs from a later weak
                // provider; compare both orders rather than assuming only
                // initialized strong definitions can supply COMMON storage.
                let mut expected = None;
                for reference in [true, false] {
                    let image = t.path(if reference { "dso-common-reference.out" } else { "dso-common.out" });
                    let mut cmd = if reference {
                        Command::new("ld")
                    } else {
                        let mut candidate = bald_ld();
                        candidate.arg("--no-fork");
                        candidate
                    };
                    cmd.env("BALD_CACHE", "0").args(["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]);
                    if as_needed {
                        cmd.arg("--as-needed");
                    }
                    if before {
                        cmd.arg(&shared).arg(&main);
                    } else {
                        cmd.arg(&main).arg(&shared);
                    }
                    cmd.arg("-o").arg(&image).checked_as("COMMON DSO link");
                    let actual = Command::new(&image).status().unwrap().code();
                    if reference {
                        expected = Some(actual.expect("GNU-linked fixture terminated by signal"));
                    } else {
                        assert_eq!(actual, expected, "{kind} as_needed={as_needed} before={before}");
                    }
                }
            }
        }
    }
}

#[test]
fn permitted_unresolved_references_do_not_extract_backward_in_gnu_mode() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("backward-main.s", ".text\n.globl _start\n_start: call helper\n");
    let provider =
        t.object("backward-provider.s", ".text\n.globl helper\nhelper: ret\n.globl marker\n.set marker,23\n");
    let archive = t.path("libbackward.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&provider).checked_output();
    for flags in [
        vec!["-shared"],
        vec!["--unresolved-symbols=ignore-all"],
        vec!["--warn-unresolved-symbols"],
        vec!["--noinhibit-exec"],
    ] {
        let image = t.path("backward.out");
        uncached(bald_bfd_executable())
            .arg("--no-fork")
            .args(&flags)
            .arg(&archive)
            .input_output(&main, &image)
            .checked_as("backward link");
        assert!(sym_addr_opt(&image, "marker").is_none(), "{flags:?}");
    }
}

/// GNU ld leaves an executable's shared library references that may stay
/// undefined to the loader: under `--allow-shlib-undefined` they extract no
/// member of an archive read before the library, while an object's
/// reference still does.
#[test]
fn permitted_shlib_references_do_not_extract_backward_in_gnu_mode() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let library = t.object("lib.s", ".text\n.globl g\ng: jmp helper@PLT\n");
    let library_so = t.path("libd.so");
    Command::new("ld").args(["-shared", "-soname", "libd.so"]).input_output(&library, &library_so).checked_as("DSO");
    let provider = t.object("provider.s", ".text\n.globl helper\nhelper: ret\n.globl marker\n.set marker,23\n");
    let archive = t.path("libbackward.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&provider).checked_output();
    for (object_reference, flag) in [
        (false, "--allow-shlib-undefined"),
        (false, "--unresolved-symbols=ignore-in-shared-libs"),
        (true, "--allow-shlib-undefined"),
    ] {
        let call = if object_reference { "call helper\n" } else { "" };
        let main = t.object("main.s", &format!(".text\n.globl _start\n_start: call g@PLT\n{call}"));
        let image = t.path("backward.out");
        uncached(bald_bfd_executable())
            .arg("--no-fork")
            .arg(flag)
            .arg(&main)
            .arg(&archive)
            .input_output(&library_so, &image)
            .checked_as("backward link");
        assert_eq!(
            sym_addr_opt(&image, "marker").is_some(),
            object_reference,
            "{flag} object_reference={object_reference}"
        );
    }
}

/// GNU ld keeps an --as-needed library read while a name it defines is
/// undefined, so an archive read after it extracts no member for that name,
/// whether the reference comes from an object or an extracted member; a
/// shared library's reference keeps no --as-needed library.
#[test]
fn an_as_needed_library_before_an_archive_shadows_its_member() {
    for dense in [false, true] {
        as_needed_archive_shadow(dense);
    }
}

fn as_needed_archive_shadow(dense: bool) {
    let Some(mut t) = TestDir::x86_64() else { return };
    let provider = t.object("foo.s", ".text\n.globl foo\n.type foo,@function\nfoo: ret\n");
    let libfoo = t.path("libfoo.so");
    Command::new("ld").args(["-shared", "-soname", "libfoo.so"]).input_output(&provider, &libfoo).checked_as("libfoo");
    let user = t.object("user.s", ".text\n.globl user\nuser: jmp foo@PLT\n");
    let libuser = t.path("libuser.so");
    Command::new("ld")
        .args(["-shared", "-soname", "libuser.so"])
        .arg(&user)
        .input_output(&libfoo, &libuser)
        .checked_as("libuser");
    let namespace = if dense {
        (0..16_384).map(|index| format!(".globl pad_{index}\n.set pad_{index},1\n")).collect::<String>()
    } else {
        String::new()
    };
    let member =
        t.object("member.s", &format!(".text\n.globl foo\nfoo: ret\n.globl marker\n.set marker,23\n{namespace}"));
    let archive = t.path("libmember.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&member).checked_output();
    if dense {
        // Keep lazy inputs in the majority even in the two-DSO case.
        for index in 0..3 {
            let padding =
                t.object(&format!("padding{index}.s"), &format!(".globl spare_{index}\n.set spare_{index},1\n"));
            Command::new("ar").arg("rs").arg(&archive).arg(padding).checked_as("ar padding");
        }
    }
    let caller = t.object("caller.s", ".text\n.globl caller\ncaller: call foo@PLT\n");
    let callers = t.path("libcaller.a");
    Command::new("ar").arg("rcs").arg(&callers).arg(&caller).checked_output();
    let direct = t.object("direct.s", ".text\n.globl _start\n_start: call foo@PLT\n");
    let indirect = t.object("indirect.s", ".text\n.globl _start\n_start: call caller\n");
    let through = t.object("through.s", ".text\n.globl _start\n_start: call user@PLT\n");
    for (main, before, shadowed) in
        [(&direct, None, true), (&indirect, Some(&callers), true), (&through, Some(&libuser), false)]
    {
        let image = t.path("shadow.out");
        uncached(bald_bfd_executable())
            .arg("--no-fork")
            .arg(main)
            .args(before)
            .arg("--as-needed")
            .arg(&libfoo)
            .input_output(&archive, &image)
            .checked_as("shadow link");
        let dynamic = readelf_stdout(&["-d"], &image);
        assert_eq!(dynamic.contains("[libfoo.so]"), shadowed, "{}:\n{dynamic}", main.display());
        assert_eq!(sym_addr_opt(&image, "marker").is_none(), shadowed, "{}", main.display());
    }
}

/// An --as-needed library whose definition a member extracted before it
/// provides is dropped with its references, which extract no member of an
/// earlier archive even though nothing defined the name before the first
/// drain.
#[test]
fn a_dropped_as_needed_library_extracts_nothing_backward() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let library = t.object("lib.s", ".text\n.globl f4\n.type f4,@function\nf4: jmp helper@PLT\n");
    let library_so = t.path("libd.so");
    Command::new("ld").args(["-shared", "-soname", "libd.so"]).input_output(&library, &library_so).checked_as("DSO");
    let helper = t.object("helper.s", ".text\n.globl helper\nhelper: ret\n.globl marker\n.set marker,23\n");
    let f4 = t.object("f4.s", ".text\n.globl f4\nf4: ret\n");
    let archive = t.path("liba.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&helper).arg(&f4).checked_output();
    let main = t.object("main.s", ".text\n.globl _start\n_start: call f4\n");
    let image = t.path("dropped.out");
    uncached(bald_bfd_executable())
        .arg("--no-fork")
        .arg(&main)
        .arg(&archive)
        .arg("--as-needed")
        .input_output(&library_so, &image)
        .checked_as("dropped link");
    let dynamic = readelf_stdout(&["-d"], &image);
    assert!(!dynamic.contains("[libd.so]"), "{dynamic}");
    assert!(sym_addr_opt(&image, "marker").is_none());
}

#[test]
fn copying_needed_entries_requires_a_kept_parent() {
    check_copying_from_parent(0);
    // Enough exports for the name filter in the final retention check.
    check_copying_from_parent(4096);
}

fn check_copying_from_parent(extra_exports: usize) {
    use std::fmt::Write as _;
    let Some(mut t) = TestDir::x86_64() else { return };
    let child = t.object("child.s", ".text\n.globl bfun\nbfun: ret\n");
    let mut source = ".text\n.globl afun\nafun: ret\n".to_owned();
    for i in 0..extra_exports {
        writeln!(source, ".globl other_{i}\n.set other_{i},{i}").unwrap();
    }
    let parent = t.object("parent.s", &source);
    let child_so = t.path("libchild.so");
    let parent_so = t.path("libparent.so");
    Command::new("ld")
        .args(["-shared", "-soname", "libchild.so"])
        .input_output(&child, &child_so)
        .checked_as("child DSO");
    Command::new("ld").arg("-shared").arg(&parent).input_output(&child_so, &parent_so).checked_as("parent DSO");
    for keep in [false, true] {
        let main = t.object(
            "copy-main.s",
            &format!(".text\n.globl _start\n_start: call bfun; {} ret\n", if keep { "call afun;" } else { "" }),
        );
        let result = uncached(bald_bfd_executable())
            .arg("--no-fork")
            .arg(&main)
            .args(["--as-needed", "--copy-dt-needed-entries", "-rpath-link"])
            .arg(t.path(""))
            .input_output(&parent_so, t.path("copy.out"))
            .output()
            .unwrap();
        assert_eq!(
            result.status.success(),
            keep,
            "{extra_exports} extra exports, keep={keep}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        if !keep {
            assert!(String::from_utf8_lossy(&result.stderr).contains("bfun"));
        }
    }
}

#[test]
fn large_dso_seed_probes_preserve_order_as_needed_and_hidden_references() {
    use std::fmt::Write as _;
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = ".text\n.globl foo\nfoo: mov $37,%eax\n ret\n".to_owned();
    for i in 0..16_384 {
        writeln!(source, ".globl pad_{i}\n.set pad_{i},{i}").unwrap();
    }
    let object = t.object("many.s", &source);
    let shared = t.path("libmany.so");
    Command::new("cc")
        .args(["-nostdlib", "-shared", "-Wl,-soname,libmany.so", "-o"])
        .arg(&shared)
        .arg(&object)
        .checked_as("build large shared library");
    let provider = t.object(
        "provider.s",
        ".text\n.globl foo\nfoo: mov $42,%eax\n ret\n.globl extracted_marker\n.set extracted_marker,23\n",
    );
    let archive = t.archive("provider.a", &[&provider], "rcs");
    let entry = ".text\n.globl _start\n_start: call foo\n mov %eax,%edi\n mov $60,%eax\n syscall\n";
    let normal = t.object("normal.s", entry);
    let hidden = t.object("hidden.s", &format!("{entry}.hidden foo\n"));
    for flavor in ["ld", "ld.lld"] {
        let linker = t.path(flavor);
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &linker).unwrap();
        for threads in [1, 4, 16, 32] {
            // (DSO first, as-needed, hidden reference, archive selected).
            for (first, needed, local, selected) in [
                (true, false, false, false),
                (false, false, false, true),
                (true, true, false, flavor == "ld"),
                (true, false, true, true),
            ] {
                let image = t.path("large-seeds");
                let main = if local { &hidden } else { &normal };
                let mut command = Command::new(&linker);
                command
                    .env("BALD_CACHE", "0")
                    .arg("--no-fork")
                    .arg(format!("--threads={threads}"))
                    .args(["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-rpath"])
                    .arg(t.dir.path())
                    .arg(if needed { "--as-needed" } else { "--no-as-needed" })
                    .output_file(&image);
                if first {
                    command.arg(&shared).arg(main).arg(&archive);
                } else {
                    command.arg(main).arg(&archive).arg(&shared);
                }
                command.checked_as("link with large DSO");
                assert_eq!(
                    sym_addr_opt(&image, "extracted_marker").is_some(),
                    selected,
                    "{flavor} t{threads} first={first} needed={needed} hidden={local}"
                );
                assert_eq!(Command::new(&image).status().unwrap().code(), Some(if selected { 42 } else { 37 }));
            }
        }
    }
}

#[test]
fn wrapped_references_grow_the_undefined_list_during_group_replay() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("wrap-main.s", ".globl _start,foo\n_start: call x; call y; ret\nfoo: ret\n");
    let wrapper = t.object("wrap.s", ".globl __wrap_foo\n__wrap_foo: ret\n");
    // The weak/COMMON competition forces ordered replay. A simple pair of
    // wrapper archives takes the speculative path and misses this bug.
    let weak = t.object("wrap-weak.s", ".globl x\nx: ret\n.weak common\ncommon: ret\n");
    let data = t.object("wrap-data.s", ".data\n.p2align 3\n.globl common\n.type common,@object\ncommon: .quad 7\n");
    let user = t.object("wrap-user.s", ".globl y\ny: call foo; ret\n.comm common,8,8\n");
    let archives = [t.path("libwrap.a"), t.path("libweak.a"), t.path("libuser.a")];
    for (archive, objects) in archives.iter().zip([vec![wrapper], vec![weak, data], vec![user]]) {
        Command::new("ar").arg("rcs").arg(archive).args(objects).checked_output();
    }
    let padding = t.object(
        "wrap-padding.s",
        &(0..16384).map(|i| format!(".globl unused{i}\n.set unused{i},{i}\n")).collect::<String>(),
    );
    for dense in [false, true] {
        if dense {
            Command::new("ar").arg("rcs").arg(&archives[0]).arg(&padding).checked_as("ar padding");
        }
        for binary in [bald_bfd_executable(), "ld".into()] {
            let output = t.path("wrap-group");
            let mut command = Command::new(&binary);
            if binary == bald_bfd_executable() {
                command.args(["--no-fork"]);
            }
            command
                .env("BALD_CACHE", "0")
                .arg("--wrap=foo")
                .arg(&main)
                .arg("--start-group")
                .args(&archives)
                .arg("--end-group")
                .output_file(&output)
                .checked_as("wrapped group replay");
            assert!(sym_addr_opt(&output, "__wrap_foo").is_some());
        }
    }
}
