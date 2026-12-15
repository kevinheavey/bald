//! Exercise startup, libc imports and loader writes with the driver-selected CRT.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::Replay;

fn hello(cc: &str, driver: &str, extra: &[&str]) -> Replay {
    let source = "#include <stdio.h>\nint main(void) { puts(\"Hello\"); }\n";
    let saved = hosted::link(cc, driver, source, extra, b"Hello\n");
    assert_eq!(saved.invocation.gcc_plugin.is_some(), cc == "gcc");
    assert_eq!(saved.invocation.driver == bald_validate_invocation::Driver::Lld, driver == "lld");
    let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(coverage.fields > 0 && coverage.frames > 0 && coverage.dynamic_fields > 0);
    saved
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn compiler_driven_dynamic_glibc() {
    for (cc, driver) in [("gcc", "bfd"), ("clang", "bfd"), ("clang", "lld")] {
        for pie in [false, true] {
            let flags = if pie { ["-fPIE", "-pie"] } else { ["-fno-pie", "-no-pie"] };
            let saved = hello(cc, driver, &flags);
            assert_eq!(saved.invocation.pie, pie);
        }
    }
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn changed_libc_bindings_and_startup_hooks() {
    // Use a literal build ID to reach each semantic check after replay.
    for (cc, driver) in [("gcc", "bfd"), ("clang", "lld")] {
        let saved = hello(cc, driver, &["-fPIE", "-pie", "-Wl,--build-id=0x1234abcd"]);
        mutations(&saved);
    }
}

fn mutations(saved: &Replay) {
    let image = &saved.image;
    let out = bald_validate_elf::parse_pie(image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let symbol = |name: &[u8]| out.symbols.iter().position(|s| s.name == name).unwrap();
    let reject = |bad: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, bad).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "expected {reason:?}, got {err}");
    };
    let change = |at: u64, reason: &str| {
        let mut bad = image.clone();
        bad[at as usize] ^= 1;
        reject(&bad, reason);
    };
    let dynamic = section(b".dynamic");
    let tag = |kind: u64| {
        let row = dynamic.data.as_chunks::<16>().0.iter().position(|r| r[..8] == kind.to_le_bytes()).unwrap();
        dynamic.offset + row as u64 * 16 + 8
    };
    change(tag(1), "DT_NEEDED");
    for kind in [12, 13, 25, 26, 27, 28] {
        change(tag(kind), "dynamic startup tags");
    }
    change(section(b".init").offset, "unrelocated byte");
    change(section(b".fini").offset, "unrelocated byte");
    let abi = section(b".note.ABI-tag");
    change(abi.offset + 20, "ABI tag");
    let stack = out.segments.iter().position(|p| p.kind == 0x6474_e551).unwrap();
    change(out.phoff + stack as u64 * 56 + 4, "PT_GNU_STACK");

    // An aligned, in-range hook agrees with the loader record, but not
    // with crtbegin's original R_X86_64_64 in .init_array.
    let init = section(b".init_array");
    let fini = section(b".fini_array");
    assert_ne!(init.data, fini.data);
    let relas = section(b".rela.dyn");
    let rows = relas.data.as_chunks::<24>().0;
    let row = rows.iter().position(|r| r[..8] == init.addr.to_le_bytes() && r[8..16] == 8u64.to_le_bytes()).unwrap();
    let addend = relas.offset + row as u64 * 24 + 16;
    change(addend, "unexpected RELA site or addend");
    let mut bad = image.clone();
    for at in [init.offset as usize, addend as usize] {
        bad[at..at + 8].copy_from_slice(&fini.data[..8]);
    }
    reject(&bad, "expected target");

    // Keep the entire set of GLOB_DAT sites and names, but swap which
    // import each slot binds. CRT code still addresses the original slots.
    let mut globals = rows
        .iter()
        .enumerate()
        .filter(|(_, r)| r[8..12] == 6u32.to_le_bytes())
        .map(|(i, _)| relas.offset as usize + 24 * i + 12);
    let (a, b) = (globals.next().unwrap(), globals.next().unwrap());
    let mut bad = image.clone();
    bad[a..a + 4].copy_from_slice(&image[b..b + 4]);
    bad[b..b + 4].copy_from_slice(&image[a..a + 4]);
    reject(&bad, "expected target");

    let symtab = section(b".symtab");
    let at = |name: &[u8]| symtab.offset + symbol(name) as u64 * 24;
    for name in [b"__dso_handle".as_slice(), b"__TMC_END__", b"_init", b"_fini"] {
        change(at(name) + 5, "wrong output definition");
    }
    change(at(b"__FRAME_END__") + 8, "missing local");
    change(at(b"_DYNAMIC") + 8, "CRT anchor");
    change(at(b"_GLOBAL_OFFSET_TABLE_") + 8, "CRT anchor");
    if saved.invocation.driver == bald_validate_invocation::Driver::Lld {
        change(at(b"__TMC_LIST__") + 8, "missing local");
        let note = out.segments.iter().position(|p| p.kind == 4 && p.offset == abi.offset).unwrap();
        assert_eq!(out.segments[note].filesz, abi.size + section(b".note.gnu.build-id").size);
        change(out.phoff + note as u64 * 56 + 40, "PT_NOTE");
    }

    // Redirect main's puts call to another well-formed PLT entry.
    let text = section(b".text");
    let main = out.symbols[symbol(b"main")];
    let start = text.offset + main.value - text.addr;
    change(start, "unrelocated byte");
    let plt = section(b".plt");
    let calls = if bald_validate_elf::properties::ibt(&out).unwrap() {
        let secure = section(b".plt.sec");
        secure.addr..secure.addr + secure.size
    } else {
        plt.addr + 16..plt.addr + plt.size
    };
    let code = &image[start as usize..(start + main.size) as usize];
    let call = code
        .windows(5)
        .enumerate()
        .find(|(i, ins)| {
            let disp = i32::from_le_bytes(ins[1..].try_into().unwrap());
            let target = (main.value + *i as u64 + 5).wrapping_add_signed(i64::from(disp));
            ins[0] == 0xe8 && calls.contains(&target)
        })
        .unwrap()
        .0;
    let mut bad = image.clone();
    let site = start as usize + call + 1;
    let disp = i32::try_from(i128::from(plt.addr) - i128::from(main.value) - call as i128 - 5).unwrap();
    bad[site..site + 4].copy_from_slice(&disp.to_le_bytes());
    reject(&bad, "expected target");

    let sites = bald_validate_frames::initial_pc_sites(&out).unwrap();
    let (index, initial_pc) = sites[&plt.addr];
    change(out.sections[index].offset + initial_pc + 4, "wrong range");
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn preinit_and_script_bounds_are_local_to_the_executable() {
    let source = r#"
#include <stdio.h>
#include <stdint.h>
typedef void (*hook)(void);
__attribute__((visibility("protected"))) volatile int trace;
static void first(void) { trace = 1; }
static hook early __attribute__((section(".preinit_array"), used)) = first;
__attribute__((constructor(210))) static void third(void) { trace += 4; }
__attribute__((constructor(200))) static void second(void) { trace = 2 * trace + 1; }
__attribute__((destructor(302))) static void last(void) { trace = 0; }
extern hook __init_array_start[], __init_array_end[];
int main(void) {
    puts("Here");
    uintptr_t bytes = (uintptr_t)__init_array_end - (uintptr_t)__init_array_start;
    return trace != 7 || bytes != 3 * sizeof(hook);
}
"#;
    for (cc, driver) in [("gcc", "bfd"), ("clang", "lld")] {
        let flags = ["-fPIE", "-pie", "-Wl,--build-id=0x1234abcd"];
        let saved = hosted::link(cc, driver, source, &flags, b"Here\n");
        validate_invocation(&saved.invocation, &saved.image).unwrap();
        let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
        let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
        let symbol = |name: &[u8]| {
            let index = out.symbols.iter().position(|s| s.name == name).unwrap();
            section(b".symtab").offset + 24 * index as u64
        };
        let change = |at: u64, reason: &str| {
            let mut bad = saved.image.clone();
            bad[at as usize] ^= 1;
            let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "{err}");
        };
        let dynamic = section(b".dynamic");
        for tag in [32u64, 33] {
            let rows = dynamic.data.as_chunks::<16>().0;
            let slot = rows.iter().position(|r| r[..8] == tag.to_le_bytes()).unwrap();
            change(dynamic.offset + 16 * slot as u64 + 8, "dynamic startup tags");
        }
        change(symbol(b"trace") + 5, "wrong output definition");
        change(symbol(b"__init_array_start") + 8, "invalid output boundary");
        change(symbol(b"__init_array_end") + 8, "invalid output boundary");
    }
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn local_client_got_slots_are_used_and_rebased() {
    let source = r#"
#include <stdio.h>
#include <stdint.h>
__attribute__((visibility("hidden"))) int local_data = 7;
int main(void) {
    uintptr_t n = (uintptr_t)&local_data;
    __asm__ volatile ("subq local_data@GOTPCREL(%%rip), %0": "+r"(n)::"cc");
    puts("Here");
    return n != 0;
}
"#;
    for (cc, driver) in [("gcc", "bfd"), ("clang", "lld")] {
        for packed in [false, true] {
            let mut flags = vec!["-fPIE", "-pie", "-Wl,--build-id=0x1234abcd"];
            if packed {
                flags.push("-Wl,-z,pack-relative-relocs");
            }
            let saved = hosted::link(cc, driver, source, &flags, b"Here\n");
            validate_invocation(&saved.invocation, &saved.image).unwrap();
            let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
            let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
            let got = section(b".got");
            let local = out.symbols.iter().find(|s| s.name == b"local_data").unwrap();
            let slot = got.data.as_chunks::<8>().0.iter().position(|v| *v == local.value.to_le_bytes()).unwrap();
            let mut bad = saved.image.clone();
            bad[got.offset as usize + 8 * slot] ^= 1;
            if packed {
                // All packed slots must still be adjusted exactly once.
                let mut missing = saved.image.clone();
                missing[section(b".relr.dyn").offset as usize] ^= 2;
                let err = validate_invocation(&saved.invocation, &missing).unwrap_err();
                assert!(matches!(&err, Error::Contradiction(s) if s.contains("unexpected RELR")), "{err}");

                // This is a loader requirement without an importing
                // symbol. Keep its ELF hash consistent with a wrong name.
                let strings = section(b".dynstr");
                let need = section(b".gnu.version_r");
                let abi = b"GLIBC_ABI_DT_RELR";
                let index = strings.data.windows(abi.len()).position(|s| s == abi).unwrap();
                let row = need
                    .data
                    .as_chunks::<16>()
                    .0
                    .iter()
                    .position(|r| r[8..12] == (index as u32).to_le_bytes())
                    .unwrap();
                let mut wrong = saved.image.clone();
                let at = strings.offset as usize + index;
                wrong[at] ^= 1;
                let hash = bald_validate_elf::hash::sysv(&wrong[at..at + abi.len()]);
                let at = need.offset as usize + row * 16;
                wrong[at..at + 4].copy_from_slice(&hash.to_le_bytes());
                let err = validate_invocation(&saved.invocation, &wrong).unwrap_err();
                assert!(matches!(&err, Error::Contradiction(s) if s.contains("required version")), "{err}");
            } else {
                // Both the unbiased word and loader addend agree with
                // the same incorrect target. Only code use can refute it.
                let site = got.addr + 8 * slot as u64;
                let relas = section(b".rela.dyn");
                let rows = relas.data.as_chunks::<24>().0;
                let row =
                    rows.iter().position(|r| r[..8] == site.to_le_bytes() && r[8..16] == 8u64.to_le_bytes()).unwrap();
                bad[relas.offset as usize + 24 * row + 16] ^= 1;
            }
            let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains("GOT relocation type")), "{err}");
        }
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn executable_tls_and_gc_with_rust_driver_flags() {
    let source = r#"
#include <stdio.h>
_Thread_local volatile int number = 29;
_Thread_local volatile long zero;
int unused(void) { return 64; }
int main(void) {
    zero += number;
    printf("%ld\n",zero);
    return zero != 29;
}
"#;
    let flags = [
        "-fPIE",
        "-pie",
        "-g",
        "-ffunction-sections",
        "-Wl,--build-id=0x1234abcd,--gc-sections,-z,now,-z,relro,-O1,--strip-debug",
    ];
    let saved = hosted::link("gcc", "bfd", source, &flags, b"29\n");
    let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(coverage.excluded_debug.sections > 0);
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    assert!(out.symbols.iter().all(|s| s.name != b"unused"));
    // Keep the output geometry intact but expose a forbidden debug
    // section through the section-name table.
    let strings = out.sections.iter().find(|s| s.name == b".shstrtab").unwrap();
    let at = strings.offset as usize + strings.data.windows(9).position(|n| n == b".comment\0").unwrap();
    for name in [b".debug_x", b".zdebug_"] {
        let mut bad = saved.image.clone();
        bad[at..at + 8].copy_from_slice(name);
        let result = validate_invocation(&saved.invocation, &bad);
        assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains("--strip-debug")), "{result:?}");
    }
    let data = out.sections.iter().find(|s| s.name == b".tdata").unwrap();
    let mut bad = saved.image.clone();
    bad[data.offset as usize] ^= 1;
    assert!(
        matches!(validate_invocation(&saved.invocation,&bad),Err(Error::Contradiction(s)) if s.contains("unrelocated byte"))
    );
    let mut cmd = saved.invocation;
    cmd.unchecked.retain(|f| f != "-z now");
    assert!(matches!(validate_invocation(&cmd, &saved.image), Err(Error::Contradiction(_))));
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn mixed_copy_and_ordinary_data() {
    let source = r#"
        #include <stdio.h>
        #include <unistd.h>
        volatile int count;
        __attribute__((aligned(128))) volatile char diagnostics[16];
        int main(void) {
            count = optind;
            setbuf(stderr,0);
            fprintf(stdout,"combined %d\n",count);
            return 0;
        }
    "#;
    for driver in ["bfd", "lld"] {
        let saved = hosted::link(
            "gcc",
            driver,
            source,
            &["-fPIE", "-pie", "-fno-use-linker-plugin", "-Wl,--build-id=0x1234abcd"],
            b"combined 1\n",
        );
        let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
        assert!(coverage.dynamic_fields >= 3);
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn copied_aliases_and_interior_addresses() {
    // All three public names share one glibc object. The executable
    // references just one of them. optind supplies a separate interior use.
    let saved = hosted::link(
        "gcc",
        "bfd",
        r#"
          extern char **environ;
          extern int optind;
          int main(void) {
              return !environ || ((volatile unsigned char *)&optind)[1] != 0;
          }
        "#,
        &["-fPIE", "-pie", "-Wl,--build-id=0x1234abcd"],
        b"",
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let syms = section(b".dynsym");
    let names = section(b".dynstr").data;
    let rows = syms.data.as_chunks::<24>().0;
    let index = |name: &[u8]| {
        rows.iter()
            .position(|row| {
                let at = u32::from_le_bytes(row[..4].try_into().unwrap()) as usize;
                names[at..].split(|&b| b == 0).next() == Some(name)
            })
            .unwrap()
    };
    let address = |i: usize| u64::from_le_bytes(rows[i][8..16].try_into().unwrap());
    let owner = index(b"environ");
    let reject = |at: usize, bytes: &[u8], reason: &str| {
        let mut bad = saved.image.clone();
        bad[at..at + bytes.len()].copy_from_slice(bytes);
        let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains(reason)), "{err}");
    };
    let rela = section(b".rela.dyn");
    let copy = rela
        .data
        .as_chunks::<24>()
        .0
        .iter()
        .position(|r| r[8..12] == 5u32.to_le_bytes() && r[12..16] == (owner as u32).to_le_bytes())
        .unwrap();
    for alias in [index(b"_environ"), index(b"__environ")] {
        assert_eq!(address(owner), address(alias));
        let at = syms.offset as usize + 24 * alias;
        reject(at + 4, &[rows[alias][4] ^ 0x30], "COPY symbol metadata");
        reject(at + 8, &(address(alias) + 8).to_le_bytes(), "COPY symbol metadata");
        reject(
            section(b".gnu.version").offset as usize + 2 * alias,
            &1u16.to_le_bytes(),
            "unexpected import or version",
        );
        reject(rela.offset as usize + 24 * copy + 12, &(alias as u32).to_le_bytes(), "wrong COPY relocation");
    }
    let text = section(b".text");
    let target = address(index(b"optind")) + 1;
    let (offset, bytes) = text
        .data
        .windows(4)
        .enumerate()
        .find(|(i, b)| {
            (text.addr + *i as u64 + 4).checked_add_signed(i64::from(i32::from_le_bytes((*b).try_into().unwrap())))
                == Some(target)
        })
        .unwrap();
    let disp = i32::from_le_bytes(bytes.try_into().unwrap());
    reject(text.offset as usize + offset, &(disp - 1).to_le_bytes(), "expected target");
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn runtime_path_value_order_and_tag_follow_the_captured_driver() {
    for (cc, driver) in [("gcc", "bfd"), ("clang", "lld")] {
        for legacy in [false, true] {
            let tags = if legacy { "-Wl,--disable-new-dtags" } else { "-Wl,--enable-new-dtags" };
            let mut args = vec![
                "-fPIE",
                "-pie",
                "-Wl,--build-id=0x1234abcd",
                tags,
                "-Wl,-rpath,$ORIGIN/libs",
                "-Wl,--rpath=/usr/local/lib",
                "-Wl,-rpath=$ORIGIN/libs",
            ];
            let expected = if driver == "bfd" {
                "$ORIGIN/libs:/usr/local/lib"
            } else {
                args.extend(["-Wl,-rpath-link,unused", "-Wl,-rpath,$ORIGIN/../lib:"]);
                "$ORIGIN/libs:/usr/local/lib:$ORIGIN/libs:$ORIGIN/../lib:"
            };
            let saved = hello(cc, driver, &args);
            let cmd = saved.invocation;
            assert_eq!(cmd.rpath.as_deref(), Some(expected));
            assert_eq!(cmd.legacy_rpath, legacy);
            let place = saved.image.windows(expected.len()).position(|s| s == expected.as_bytes()).unwrap();
            let mut bad = saved.image.clone();
            bad[place + expected.len() - 1] ^= 1;
            let err = validate_invocation(&cmd, &bad).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong library search path")), "{err}");
            let image = bald_validate_elf::parse_pie(&saved.image).unwrap();
            let dynamic = image.sections.iter().find(|s| s.name == b".dynamic").unwrap();
            let (tag, other) = if legacy { (15_u64, 29_u64) } else { (29_u64, 15_u64) };
            let rows = dynamic.data.as_chunks::<16>().0;
            let slot = rows.iter().position(|r| r[..8] == tag.to_le_bytes()).unwrap();
            let at = dynamic.offset as usize + slot * 16;
            let mut swapped = saved.image.clone();
            swapped[at..at + 8].copy_from_slice(&other.to_le_bytes());
            let err = validate_invocation(&cmd, &swapped).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains("missing library search path")), "{err}");
        }
    }
}

// Regression for 7afe36cc33. A COPY of the only name used by main must
// also interpose the provider's other strong name and its weak alias.
#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn gnu_copy_includes_the_providers_other_strong_name() {
    use std::process::Command;

    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    std::fs::write(
        dir.join("provider.c"),
        r#"
            volatile int a=1;
            extern volatile int b __attribute__((weak,alias("a")));
            extern volatile int c __attribute__((alias("a")));
            int same(void) {return a==b && b==c;}
        "#,
    )
    .unwrap();
    assert!(
        Command::new("gcc")
            .current_dir(dir)
            .args(["-O2", "-fPIC", "-shared", "-Wl,-soname,libdemo.so", "-o", "libdemo.so", "provider.c"])
            .status()
            .unwrap()
            .success()
    );
    let saved = hosted::capture(
        dir,
        "gcc",
        "bfd",
        "extern volatile int a; extern int same(void); int main(void) {a=5; return !same();}",
        &["-fPIE", "-pie", "-fno-use-linker-plugin", "-Wl,--build-id=0x1234abcd", "./libdemo.so"],
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let rela = out.sections.iter().find(|s| s.name == b".rela.dyn").unwrap();
    assert_eq!(rela.data.as_chunks::<24>().0.iter().filter(|r| r[8..12] == 5u32.to_le_bytes()).count(), 1);
    assert!(Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).status().unwrap().success());
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn copy_and_got_uses_of_one_object_need_distinct_destinations() {
    let saved = hosted::link(
        "gcc",
        "lld",
        r#"
        #include <stdio.h>
        int main(void) {
            FILE **slot;
            FILE *direct;
            asm volatile("mov stdout@GOTPCREL(%%rip), %0\n\tmov stdout(%%rip), %1" : "=r"(slot), "=r"(direct));
            return *slot != direct;
        }
        "#,
        &["-fPIE", "-pie", "-fno-use-linker-plugin", "-Wl,--build-id=0x1234abcd"],
        b"",
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let rows = section(b".rela.dyn").data.as_chunks::<24>().0;
    let copy = rows.iter().find(|r| r[8..12] == 5u32.to_le_bytes()).unwrap();
    let got = rows.iter().find(|r| r[8..12] == 6u32.to_le_bytes() && r[12..16] == copy[12..16]).unwrap();
    let text = section(b".text");
    let address = |r: &[u8]| u64::from_le_bytes(r[..8].try_into().unwrap());
    for (row, other) in [(got, copy), (copy, got)] {
        let (offset, _) = text
            .data
            .windows(4)
            .enumerate()
            .find(|(i, b)| {
                let next = text.addr + *i as u64 + 4;
                next.checked_add_signed(i64::from(i32::from_le_bytes((*b).try_into().unwrap()))) == Some(address(row))
            })
            .unwrap();
        let displacement = (address(other) as i64 - (text.addr + offset as u64 + 4) as i64) as i32;
        let at = text.offset as usize + offset;
        let mut wrong = saved.image.clone();
        wrong[at..at + 4].copy_from_slice(&displacement.to_le_bytes());
        let err = validate_invocation(&saved.invocation, &wrong).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains("expected target")), "{err}");
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn lld_primary_copy_keeps_the_strong_reference_binding() {
    let saved = hosted::link(
        "gcc",
        "lld",
        r#"
        #include <netinet/in.h>
        int main(void) { return in6addr_any.s6_addr[0] != 0; }
        "#,
        &["-fPIE", "-pie", "-fno-use-linker-plugin", "-Wl,--build-id=0x1234abcd"],
        b"",
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let rows = section(b".rela.dyn").data.as_chunks::<24>().0;
    let copy = rows.iter().find(|r| r[8..12] == 5u32.to_le_bytes()).unwrap();
    let row = u32::from_le_bytes(copy[12..16].try_into().unwrap()) as usize;
    let mut bad = saved.image.clone();
    let at = section(b".dynsym").offset as usize + row * 24 + 4;
    assert_eq!(bad[at], 0x11);
    bad[at] = 0x21;
    let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
    assert!(matches!(&err,Error::Contradiction(s) if s.contains("COPY symbol metadata")), "{err}");
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn systemtap_link_time_pointers_in_a_hosted_pie() {
    let saved = hosted::link(
        "gcc",
        "lld",
        r#"
        asm(".pushsection .text.hit,\"ax\",@progbits\n"
            ".Lhit: nop\n"
            ".popsection\n"
            ".pushsection .stapsdt.base,\"aG\",@progbits,.stapsdt.base,comdat\n"
            ".weak _.stapsdt.base\n.hidden _.stapsdt.base\n"
            "_.stapsdt.base: .byte 0\n.size _.stapsdt.base,1\n"
            ".popsection\n"
            ".pushsection .note.stapsdt,\"\",@note\n"
            ".balign 4\n.long 8, .Lend-.Lstart, 3\n.asciz \"stapsdt\"\n"
            ".Lstart: .quad .Lhit, _.stapsdt.base, 0\n"
            ".asciz \"test\", \"hit\", \"\"\n.Lend:\n.balign 4\n.popsection\n");
        int main(void) { return 0; }
        "#,
        &["-fPIE", "-pie", "-fno-use-linker-plugin", "-Wl,--build-id=0x1234abcd"],
        b"",
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let note = out.sections.iter().find(|s| s.name == b".note.stapsdt").unwrap();
    for offset in [20, 28] {
        let mut bad = saved.image.clone();
        bad[note.offset as usize + offset] ^= 1;
        let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains("expected target")), "{err}");
    }
}

#[test]
#[ignore = "requires Clang, glibc, Bald and the link_snapshot example"]
fn hidden_weak_hook_needs_a_null_got_word_and_a_direct_zero_target() {
    let dir = tempfile::tempdir().unwrap();
    let saved = hosted::capture(
        dir.path(),
        "clang",
        "lld",
        r#"
        asm(".weak trace_hook\n.hidden trace_hook\n"
            ".globl invoke_hook\n.type invoke_hook,@function\n"
            "invoke_hook:\n.cfi_startproc\n"
            "cmpq $0, trace_hook@GOTPCREL(%rip)\n"
            "je 1f\n"
            "jmp trace_hook@PLT\n"
            "1: ret\n.cfi_endproc\n.size invoke_hook, .-invoke_hook\n"
            ".weak debug_hook\n.hidden debug_hook\n"
            ".globl invoke_debug\n.type invoke_debug,@function\n"
            "invoke_debug:\n.cfi_startproc\n"
            "movq debug_hook@GOTPCREL(%rip), %rax\n"
            "testq %rax, %rax\n"
            "je 1f\n"
            "jmp debug_hook@PLT\n"
            "1: ret\n.cfi_endproc\n.size invoke_debug, .-invoke_debug\n");
        "#,
        &["-fPIC", "-shared", "-Wl,-soname,libhooks.so,--build-id=0x34567890"],
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
    let got = out.sections.iter().find(|s| s.name == b".got").unwrap();
    for (name, opcode, bias, jump) in
        [(b"invoke_hook".as_slice(), [0x48, 0x83, 0x3d], 8, 10), (b"invoke_debug", [0x48, 0x8b, 0x05], 7, 12)]
    {
        let hook = out.symbols.iter().find(|s| s.name == name).unwrap();
        let start = (text.offset + hook.value - text.addr) as usize;
        let bytes = &saved.image[start..];
        assert_eq!(&bytes[..3], &opcode);
        let displacement = i32::from_le_bytes(bytes[3..7].try_into().unwrap());
        let slot = (hook.value + bias).checked_add_signed(i64::from(displacement)).unwrap();
        let word = (got.offset + slot - got.addr) as usize;
        assert_eq!(&saved.image[word..word + 8], &[0; 8]);
        assert_eq!(bytes[jump], 0xe9);
        for offset in [start + 3, word, start + jump + 1] {
            let mut changed = saved.image.clone();
            changed[offset] ^= 1;
            assert!(matches!(validate_invocation(&saved.invocation, &changed), Err(Error::Contradiction(_))));
        }
        if bias == 7 {
            let mut relaxed = saved.image.clone();
            relaxed[start + 1] = 0x8d;
            relaxed[start + 3..start + 7].copy_from_slice(&(-(hook.value as i32 + 7)).to_le_bytes());
            assert!(matches!(validate_invocation(&saved.invocation, &relaxed), Err(Error::Contradiction(_))));
        }
    }
}
