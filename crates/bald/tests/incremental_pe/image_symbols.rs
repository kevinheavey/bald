use crate::common_providers::{FixtureInputs, TARGETS};
use bald_test_support_base::{bald_executable, elf_core::output_ok};
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{has, tools};
use std::process::Command;

/// An auto-imported variable has a PDB public at its import slot, but only its
/// `__imp_` name is in the image's COFF symbol table. A patch must keep it so.
#[test]
fn a_patch_leaves_names_of_the_pdb_out_of_the_image() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-dlltool") && has("llvm-nm"));
    for target in &TARGETS {
        let inputs = FixtureInputs::new(target);
        let fixture = inputs.fixture();
        let link = |prefix: &str| {
            let output = Command::new(bald_executable())
                .args(bald_test_support_incremental::SERIAL_STATS)
                .args(["--enable-auto-import", "/debug", "/debug:symtab"])
                .args(crate::support::RETAIN_INPUTS)
                .arg(format!("/machine:{}", target.machine))
                .arg(format!("/out:{}", fixture.exe(prefix).display()))
                .arg(format!("/pdb:{}", fixture.path(&format!("{prefix}.pdb")).display()))
                .args(["consumer.obj", "unchanged.obj", "provider.lib"].map(|name| fixture.path(name)))
                .env("BALD_CACHE", fixture.path(&format!("{prefix}.cache")))
                .output()
                .unwrap();
            let log = String::from_utf8_lossy(&output.stderr).into_owned();
            assert!(output.status.success(), "{}: {log}", target.target);
            log
        };
        let names = |prefix: &str| {
            let mut nm = command_in("llvm-nm", fixture.path(""));
            let output = output_ok(nm.args(["--just-symbol-name", &format!("{prefix}.exe")]), "llvm-nm");
            let mut names: Vec<_> =
                std::str::from_utf8(&output.stdout).unwrap().lines().map(|name| name.trim().to_owned()).collect();
            names.sort_unstable();
            names
        };
        fixture.compile_unchanged();
        fixture.compile_consumer(target.base, ".long 1\n");
        link("warm");
        fixture.compile_consumer(target.base, ".long 2\n");
        let log = link("warm");
        assert!(log.contains("patch-link:"), "{}: {log}", target.target);
        link("fresh");
        let warm = names("warm");
        assert!(warm.contains(&format!("__imp_{}", target.base)), "{warm:?}");
        assert_eq!(warm, names("fresh"), "{}", target.target);
    }
}

/// Link an `edited.o` of each of `sources` and `fixed.o` from an archive as GNU
/// ld does, and compare the rows of the bounds that its script defines with a full link's.
fn script_bounds(fixed: &str, sources: &[&str], prefix: &str) -> Option<Vec<(Vec<String>, String)>> {
    let t = bald_test_support_pe::pe::P::with_tools()?;
    if !has("llvm-nm") || !has("llvm-ar") {
        return None;
    }
    let target = "x86_64-w64-windows-gnu";
    let library = t.llvm_ar("fixed.a", &[&t.assemble("fixed", target, fixed)]);
    let step = |source: &&str| {
        let edited = t.assemble("edited", target, source);
        let [(warm, log), (fresh, _)] =
            [("warm.exe", t.path("cache")), ("fresh.exe", "0".into())].map(|(image, cache)| {
                let mut link = command_in(bald_executable(), t.path(""));
                link.args(["--no-fork", "--stats", "--incremental", "-m", "i386pep", "-e", "entry", "-o", image])
                    .args([&edited, &library])
                    .env("BALD_CACHE", cache);
                let log = String::from_utf8(output_ok(&mut link, "ld.bfd").stderr).unwrap();
                let nm = output_ok(command_in("llvm-nm", t.path("")).arg(image), "llvm-nm");
                let symbols = String::from_utf8(nm.stdout).unwrap();
                let rows = symbols.lines().filter(|row| row.split(' ').next_back().unwrap().starts_with(prefix));
                let mut rows: Vec<_> = rows.map(str::to_owned).collect();
                rows.sort_unstable();
                (rows, log)
            });
        assert_eq!(warm, fresh, "{source}: {log}");
        (fresh, log)
    };
    Some(sources.iter().map(step).collect())
}

/// A change of instructions alone can keep the table. Moving a local name
/// within the same contribution needs a new row even if its size is fixed.
#[test]
fn gnu_symbols_stay_for_code_edits_and_follow_a_moved_label() {
    let fixed = ".text\n.globl fixed\nfixed: retq\n";
    let source = |value: u32, at: u32| {
        format!(
            ".text\n.globl entry\nentry: call fixed\nmovl ${value}, %eax\n\
             .fill {at},1,0x90\nmarker: .fill {},1,0x90\nretq\n",
            12 - at
        )
    };
    let edits = [source(1, 3), source(2, 3), source(3, 3), source(3, 5)];
    let Some(links) = script_bounds(fixed, &edits.each_ref().map(String::as_str), "marker") else { return };
    assert_eq!(links[0].0.len(), 1);
    assert_eq!(links[0].0, links[2].0);
    assert!(links[1].1.contains("pe-symbols-fixed:"), "{}", links[1].1);
    assert!(links[2].1.contains("pe-symbols-fixed:"), "{}", links[2].1);
    assert_ne!(links[2].0, links[3].0);
    assert!(links[3].1.contains("pe-symbols-refresh:"), "{}", links[3].1);
}

/// Rebuilding a large table must keep both owners' locals, including
/// equal spellings at section boundaries, and all the untouched globals.
#[test]
fn large_gnu_symbol_tables_follow_local_and_external_offsets() {
    use std::fmt::Write;
    let mut fixed = ".text\n.globl fixed\nfixed: retq\n".to_string();
    for i in (0..9000).rev() {
        writeln!(fixed, ".globl probe_global_{i}\nprobe_global_{i}: nop").unwrap();
    }
    fixed.push_str("probe_local:\n");
    let source = |at: u32| {
        format!(
            ".text\n.globl entry\nentry: call fixed\n.fill {at},1,0x90\nprobe_local: nop\n\
             .globl probe_moved\nprobe_moved: .fill {},1,0x90\nretq\n",
            12 - at
        )
    };
    let [a, b] = [3, 5].map(source);
    let Some(links) = script_bounds(&fixed, &[&a, &b, &a], "probe_") else { return };
    assert_eq!(links[0].0.len(), 9003);
    assert_ne!(links[0].0, links[1].0);
    assert_eq!(links[0].0, links[2].0);
    for (_, log) in &links[1..] {
        assert!(log.contains("pe-symbols-refresh:") && log.contains("patch-link:"), "{log}");
    }
}

/// GNU ld's script names the start and end of each `.CRT` table. A patch that
/// lays out the object whose entry begins one must not take those names from
/// the symbol table: here, the runtime's, as its end of the TLS template moves.
#[test]
fn a_patch_keeps_the_bounds_of_a_table_that_starts_in_an_object_it_moves() {
    let edited = |size: u32| format!(".section .tls$M,\"dw\"\n.fill {size},1,1\n");
    let [small, large] = [8, 40].map(edited);
    let fixed = ".text\n.globl entry\nentry: retq\n.section .tls$ZZZ,\"dw\"\n.globl last\nlast: .quad 1\n\
                 .section .CRT$XDA,\"dr\"\n.quad entry\n";
    let Some(links) = script_bounds(fixed, &[&small, &large, &small], "___crt_x") else { return };
    for (bounds, log) in &links {
        assert_eq!(bounds.len(), 11, "{bounds:?}: {log}");
    }
    assert!(links[1].1.contains("patch-link"), "{}", links[1].1);
}

/// The TLS template's end moves when an edit makes the template larger.
#[test]
fn the_name_of_the_end_of_the_tls_template_moves_with_it() {
    let edited = |size: u32| format!(".section .tls$M,\"dw\"\n.fill {size},1,1\n.data\n.quad ___tls_end__\n");
    let [small, large] = [8, 40].map(edited);
    let fixed = ".text\n.globl entry\nentry: retq\n";
    let Some(links) = script_bounds(fixed, &[&small, &large, &small], "___tls_") else { return };
    assert!(links[1].1.contains("patch-link"), "{}", links[1].1);
    assert!(links[1].1.contains("pe-symbols-refresh:"), "{}", links[1].1);
    // One that an unchanged object refers to cannot move alone.
    let fixed = format!("{fixed}.data\n.quad ___tls_end__\n");
    let links = script_bounds(&fixed, &[&small, &large, &small], "___tls_").unwrap();
    assert!(!links[1].1.contains("patch-link"), "{}", links[1].1);
}

/// GNU ld lists a label of the assembler's (storage class 6) as a local, and
/// LLD does not, nor a static function that has an auxiliary record.
#[test]
fn a_patched_object_keeps_the_locals_a_full_link_lists() {
    let gcc = "x86_64-w64-mingw32-gcc";
    bald_test_support_host_tools::skip_unless!(tools() && has(gcc) && has("llvm-nm"));
    let t = bald_test_support_pe::pe::P::new();
    for (flavor, listed) in [("ld.bfd", &["entry", "label", "local"][..]), ("ld.lld", &["entry"])] {
        // The label moves in a function of one size, then of another.
        for (step, (before, after)) in [(1, 900), (2, 899), (900, 1), (1, 40)].into_iter().enumerate() {
            let source = format!(
                ".def local; .scl 3; .type 32; .endef\n.text\nlocal: ret\n.globl entry\nentry: call local\n\
                 .fill {before}, 1, 0x90\nlabel: .fill {after}, 1, 0x90\nret\n"
            );
            std::fs::write(t.path("edited.s"), source).unwrap();
            output_ok(command_in(gcc, t.path("")).args(["-c", "edited.s"]), gcc);
            let [warm, fresh] = [("warm.exe", t.path(flavor)), ("fresh.exe", "0".into())].map(|(image, cache)| {
                let mut link = command_in(bald_executable(), t.path(""));
                link.args(["-flavor", flavor, "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                    .args(["-e", "entry", "-o", image, "edited.o"])
                    .env("BALD_CACHE", cache);
                let log = String::from_utf8(output_ok(&mut link, flavor).stderr).unwrap();
                assert!(step == 0 || image == "fresh.exe" || log.contains("patch-link"), "{flavor} {step}: {log}");
                let nm = output_ok(command_in("llvm-nm", t.path("")).arg(image), "llvm-nm");
                let symbols = String::from_utf8(nm.stdout).unwrap();
                let rows = symbols.lines().filter_map(|line| line.split_once(' '));
                let row = |name: &str| rows.clone().find(|(_, kind)| kind[2..] == *name);
                let entry = u64::from_str_radix(row("entry").unwrap().0, 16).unwrap();
                let place = |at: &str| i64::try_from(u64::from_str_radix(at, 16).unwrap()).unwrap() - entry as i64;
                ["entry", "label", "local"].map(|name| row(name).map(|(at, _)| (name, place(at))))
            });
            assert_eq!(warm, fresh, "{flavor} {step}");
            let names: Vec<_> = fresh.iter().flatten().map(|row| row.0).collect();
            assert_eq!(names, listed, "{flavor}");
        }
    }
}

/// LLD lists an object's absolute locals and leaves out the compiler's
/// `@feat.00` mark. A patched table must gain and lose them as a new one does.
#[test]
fn a_patch_lists_the_absolute_symbols_a_full_link_does() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-nm"));
    const LOCALS: [&str; 5] = ["", ".set level, 5\n", ".set level, 7\n", ".set level, 5\n.set other, 9\n", ""];
    const MARK: &str = ".globl \"@feat.00\"\n.set \"@feat.00\", 0\n";
    const LOCAL_MARK: &str = ".set \"@feat.00\", 0\n";
    for target in &TARGETS {
        let inputs = FixtureInputs::new(target);
        for mark in [LOCAL_MARK, MARK] {
            let fixture = inputs.fixture();
            let compile = |name: &str, tail: &str| {
                fixture.compile(name, format!("{mark}.text\n.globl {name}\n{name}: ret\n{tail}"));
            };
            let link = |prefix: &str| {
                let output = Command::new(bald_executable())
                    .args(bald_test_support_incremental::SERIAL_STATS)
                    .args(["/debug:symtab", "/subsystem:console", "/safeseh:no", "/entry:entry"])
                    .args(crate::support::RETAIN_INPUTS)
                    .arg(format!("/machine:{}", target.machine))
                    .arg(format!("/out:{}", fixture.exe(prefix).display()))
                    .args(["start.obj", "edited.obj", "kept.obj"].map(|name| fixture.path(name)))
                    .env("BALD_CACHE", fixture.path(&format!("{prefix}.cache")))
                    .output()
                    .unwrap();
                let log = String::from_utf8_lossy(&output.stderr).into_owned();
                assert!(output.status.success(), "{}: {log}", target.target);
                log
            };
            // Addresses can differ, but not an absolute symbol's value.
            let symbols = |prefix: &str| {
                let output = output_ok(
                    command_in("llvm-nm", fixture.path("")).args(["--format=posix", &format!("{prefix}.exe")]),
                    "llvm-nm",
                );
                let mut symbols: Vec<_> = std::str::from_utf8(&output.stdout)
                    .unwrap()
                    .lines()
                    .map(|line| {
                        let fields: Vec<_> = line.split_whitespace().collect();
                        let absolute = fields[1].eq_ignore_ascii_case("a");
                        fields[..if absolute { 3 } else { 2 }].join(" ")
                    })
                    .collect();
                symbols.sort_unstable();
                symbols
            };
            let reference = if target.machine == "x86" { "_entry" } else { "entry" };
            fixture
                .compile("start", format!(".text\n.globl {reference}\n{reference}: ret\n.data\n.rva edited, kept\n"));
            compile("kept", ".set level, 5\n");
            for (step, tail) in LOCALS.iter().enumerate() {
                compile("edited", &format!("{tail}.long {step}\n"));
                let log = link("warm");
                assert_eq!(log.contains("patch-link:"), step != 0, "{} {step}: {log}", target.target);
                let _ = std::fs::remove_file(fixture.path("fresh.cache"));
                link("fresh");
                assert_eq!(symbols("warm"), symbols("fresh"), "{} {mark:?} {step}", target.target);
            }
        }
    }
}
