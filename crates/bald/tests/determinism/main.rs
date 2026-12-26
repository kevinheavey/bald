//! `BALD_DETERMINISM_LONG=1` grows the corpus, adds thread counts, and
//! repeats each six times, cycling through --threads, BALD_THREADS and
//! --no-fork. Differing outputs and a repro line are kept under
//! `$TMPDIR/bald-determinism/<case>/<variant>/`; `BALD_DETERMINISM_KEEP=1`
//! keeps every case's inputs and outputs too.

mod corpus;
mod harness;
mod messages;

use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::write_fixture;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::macho::{Sdk, have_tools};
use corpus::{Size, compile, driver_link_line};
use harness::{Findings, Link, Mode, Threads, check, strings};
use std::path::Path;

/// The case's scratch directory, kept (and named) under
/// `BALD_DETERMINISM_KEEP=1` for a look at what was linked.
fn work_dir() -> tempfile::TempDir {
    let keep = std::env::var_os("BALD_DETERMINISM_KEEP").is_some_and(|v| v != "0");
    let dir = tempfile::Builder::new().prefix("bald-determinism-").disable_cleanup(keep).tempdir().unwrap();
    if keep {
        eprintln!("keeping {}", dir.path().display());
    }
    dir
}

fn size(mode: &Mode) -> Size {
    if mode.long {
        Size { units: 64, functions: 200, cxx_units: 12 }
    } else {
        Size { units: 10, functions: 30, cxx_units: 3 }
    }
}

/// Links through a GCC driver: `driver args` resolved to bald's own command
/// line with `-###`, each written to `out/<name>`.
fn driver_links(dir: &Path, driver: &str, objects: &[std::path::PathBuf], links: &[(&str, &[&str])]) -> Vec<Link> {
    links
        .iter()
        .map(|(name, flags)| {
            let output = dir.join("out").join(name);
            let map = dir.join("out").join(format!("{name}.map"));
            let mut args: Vec<String> =
                strings(flags).into_iter().map(|flag| flag.replace("@MAP@", &map.display().to_string())).collect();
            args.extend(strings(objects));
            args.extend(["-o".into(), output.display().to_string()]);
            let args: Vec<&str> = args.iter().map(String::as_str).collect();
            Link {
                name: (*name).into(),
                dir: dir.to_owned(),
                args: driver_link_line(driver, &args, dir),
                output,
                extra: if flags.iter().any(|f| f.contains("@MAP@")) { vec![map] } else { Vec::new() },
                threads: Threads::Gnu,
            }
        })
        .collect()
}

fn run_all(links: &[Link], mode: &Mode) {
    let mut findings = Findings::default();
    for link in links {
        check(link, mode, &mut findings);
    }
    findings.check();
}

/// x86-64 ELF, natively: PIE, a shared library, -r, and a linker script.
#[test]
fn elf_x86_64() {
    skip_unless!(
        cfg!(all(target_os = "linux", target_arch = "x86_64")) && available("gcc") && available("g++"),
        "skipping: not an x86-64 Linux host with gcc and g++"
    );
    let mode = Mode::from_env();
    let size = size(&mode);
    let work = work_dir();
    let dir = work.path();
    let sources = corpus::write(&dir.join("src"), size, true, true);
    let objects = compile(
        &sources,
        &["gcc"],
        &["g++"],
        &["-g", "-ggnu-pubnames", "-O1", "-fPIC", "-ffunction-sections", "-fdata-sections"],
    );
    let mut links = driver_links(
        dir,
        "g++",
        &objects,
        &[
            ("pie-gc-icf-relr", &["-pie", "-Wl,--gc-sections,--icf=all,--build-id,-z,pack-relative-relocs"]),
            (
                // RELR whose growth shifts the sections after it unevenly.
                "pie-relr-noseparate-code",
                &["-pie", "-Wl,-z,pack-relative-relocs,-z,noseparate-code"],
            ),
            (
                "pie-gdb-index-zlib",
                &["-pie", "-Wl,--gdb-index,--compress-debug-sections=zlib,--emit-relocs", "-Wl,-Map=@MAP@"],
            ),
            ("shared-zstd", &["-shared", "-Wl,--compress-debug-sections=zstd,--build-id=sha1,--hash-style=both"]),
        ],
    );
    let out = dir.join("out");
    links.push(Link {
        name: "relocatable".into(),
        dir: dir.to_owned(),
        args: [vec!["-r".into(), "-o".into(), out.join("relocatable.o").display().to_string()], strings(&objects)]
            .concat(),
        output: out.join("relocatable.o"),
        extra: Vec::new(),
        threads: Threads::Gnu,
    });

    // Freestanding objects under a script that places data by hand.
    let free = corpus::write(&dir.join("free"), size, false, false);
    let free = compile(
        &free,
        &["gcc"],
        &["g++"],
        &["-g", "-O1", "-DNO_TLS", "-fno-pic", "-fno-stack-protector", "-ffunction-sections", "-fdata-sections"],
    );
    let script = write_fixture(
        dir.join("script.ld"),
        "ENTRY(det_entry)\nSECTIONS {\n\
         \x20 . = 0x400000 + SIZEOF_HEADERS;\n\
         \x20 .text : { *(.text.det_entry) *(.text .text.*) } =0x90909090\n\
         \x20 .rodata : { *(.rodata .rodata.*) LONG(0xdeadbeef) QUAD(0x0123456789abcdef) BYTE(1) SHORT(2) FILL(0xcc) . = ALIGN(64); }\n\
         \x20 . = ALIGN(0x1000);\n\
         \x20 .data : { *(.data .data.*) FILL(0x5a5a) . += 32; QUAD(ADDR(.text)) }\n\
         \x20 .bss : { *(.bss .bss.* COMMON) }\n}\n",
    );
    links.push(Link {
        name: "script-fill-long-quad".into(),
        dir: dir.to_owned(),
        args: [
            vec![
                "-static".into(),
                "-T".into(),
                script.display().to_string(),
                "--gc-sections".into(),
                "--build-id".into(),
                "-o".into(),
                out.join("script").display().to_string(),
            ],
            strings(&free),
        ]
        .concat(),
        output: out.join("script"),
        extra: Vec::new(),
        threads: Threads::Gnu,
    });
    run_all(&links, &mode);
}

/// A PIE for a GNU cross target, linked as its compiler driver links.
fn elf_cross(prefix: &str, extra: &[&str]) {
    let (gcc, gxx) = (format!("{prefix}gcc"), format!("{prefix}g++"));
    skip_unless!(available(&gcc) && available(&gxx), "skipping: {gcc} or {gxx} not installed");
    let mode = Mode::from_env();
    let work = work_dir();
    let dir = work.path();
    let sources = corpus::write(&dir.join("src"), size(&mode), true, true);
    let objects =
        compile(&sources, &[&gcc], &[&gxx], &["-g", "-O1", "-fPIC", "-ffunction-sections", "-fdata-sections"]);
    let flags = [&["-pie", "-Wl,--gc-sections,--build-id"][..], extra].concat();
    let name = format!("{prefix}pie");
    let links = driver_links(dir, &gxx, &objects, &[(&name, &flags)]);
    run_all(&links, &mode);
}

#[test]
fn elf_aarch64() {
    elf_cross("aarch64-linux-gnu-", &["-Wl,--icf=all,-z,pack-relative-relocs"]);
}

#[test]
fn elf_riscv64() {
    elf_cross("riscv64-linux-gnu-", &["-Wl,--compress-debug-sections=zlib,-z,pack-relative-relocs,-z,noseparate-code"]);
}

#[test]
fn elf_arm() {
    elf_cross("arm-linux-gnueabihf-", &["-Wl,--icf=all"]);
}

#[test]
fn elf_ppc64le() {
    elf_cross("powerpc64le-linux-gnu-", &["-Wl,--emit-relocs"]);
}

#[test]
fn elf_s390x() {
    elf_cross("s390x-linux-gnu-", &["-Wl,--compress-debug-sections=zstd"]);
}

/// MinGW: a C++ executable in both layouts, and a DLL with its import library.
/// The default layout follows from whether there is a cache.
#[test]
fn pe_mingw() {
    let (gcc, gxx) = ("x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-g++");
    skip_unless!(available(gcc) && available(gxx), "skipping: {gcc} or {gxx} not installed");
    let mode = Mode::from_env();
    let work = work_dir();
    let dir = work.path();
    let sources = corpus::write(&dir.join("src"), size(&mode), true, true);
    let objects = compile(&sources, &[gcc], &[gxx], &["-g", "-O1", "-ffunction-sections", "-fdata-sections"]);
    let implib = dir.join("out/libdet.dll.a");
    let implib_flag = format!("-Wl,--out-implib,{}", implib.display());
    let mut links = driver_links(
        dir,
        gxx,
        &objects,
        &[
            ("app.exe", &["-Wl,--gc-sections,--incremental"]),
            ("plain.exe", &["-Wl,--gc-sections,--no-incremental"]),
            ("det.dll", &["-shared", "-Wl,--incremental", &implib_flag]),
        ],
    );
    links[2].extra.push(implib);
    run_all(&links, &mode);
}

/// lld-link: a freestanding executable with its PDB and map, and a DLL with
/// its import library.
#[test]
fn pe_lld_link() {
    let probe = std::process::Command::new("clang")
        .args(["--target=x86_64-pc-windows-msvc", "-x", "c", "-c", "-", "-o"])
        .arg(std::env::temp_dir().join(format!("bald-determinism-probe-{}.obj", std::process::id())))
        .stdin(std::process::Stdio::null())
        .output();
    skip_unless!(probe.is_ok_and(|out| out.status.success()), "skipping: clang cannot target x86_64-pc-windows-msvc");
    let mode = Mode::from_env();
    let work = work_dir();
    let dir = work.path();
    let sources = corpus::write(&dir.join("src"), size(&mode), false, false);
    let objects = compile(
        &sources,
        &["clang", "--target=x86_64-pc-windows-msvc"],
        &["clang++", "--target=x86_64-pc-windows-msvc"],
        &["-g", "-gcodeview", "-O1", "-DNO_TLS", "-ffunction-sections", "-fdata-sections"],
    );
    let out = dir.join("out");
    let link = |name: &str, flags: &[&str], extra: Vec<std::path::PathBuf>| Link {
        name: name.into(),
        dir: dir.to_owned(),
        args: [
            strings(&["-flavor", "link", "/nologo", "/nodefaultlib", "/debug", "/brepro"]),
            strings(flags),
            vec![format!("/out:{}", out.join(name).display())],
            strings(&objects),
        ]
        .concat(),
        output: out.join(name),
        extra,
        threads: Threads::Env,
    };
    let map = out.join("app.map");
    let map_flag = format!("/lldmap:{}", map.display());
    let links = [
        link(
            "app.exe",
            &["/entry:det_entry", "/subsystem:console", "/opt:ref,icf", &map_flag],
            vec![out.join("app.pdb"), map],
        ),
        link("det.dll", &["/dll", "/noentry", "/export:det_entry"], vec![out.join("det.pdb"), out.join("det.lib")]),
    ];
    run_all(&links, &mode);
}

/// Wasm: a freestanding module exporting `det_entry`, in both layouts. The
/// default layout of a debug build follows from whether there is a cache.
#[test]
fn wasm32() {
    let probe = std::process::Command::new("clang")
        .args(["--target=wasm32", "-x", "c", "-c", "-", "-o"])
        .arg(std::env::temp_dir().join(format!("bald-determinism-probe-{}.wasm.o", std::process::id())))
        .stdin(std::process::Stdio::null())
        .output();
    skip_unless!(probe.is_ok_and(|out| out.status.success()), "skipping: clang cannot target wasm32");
    let mode = Mode::from_env();
    let work = work_dir();
    let dir = work.path();
    let sources = corpus::write(&dir.join("src"), size(&mode), false, false);
    let objects = compile(
        &sources,
        &["clang", "--target=wasm32"],
        &["clang++", "--target=wasm32"],
        &["-g", "-O1", "-DNO_TLS", "-ffunction-sections", "-fdata-sections"],
    );
    let links = [("incremental", "det.wasm"), ("no-incremental", "plain.wasm")].map(|(layout, output)| {
        let output = dir.join("out").join(output);
        Link {
            name: format!("wasm-{layout}"),
            dir: dir.to_owned(),
            args: [
                strings(&["-flavor", "wasm", "--no-entry", "--export=det_entry", "--gc-sections"]),
                vec![format!("--{layout}"), "-o".into(), output.display().to_string()],
                strings(&objects),
            ]
            .concat(),
            output,
            extra: Vec::new(),
            threads: Threads::Gnu,
        }
    });
    run_all(&links, &mode);
}

/// arm64 Mach-O: an executable and a dylib against the SDK, or a stand-in.
#[test]
fn macho_arm64() {
    skip_unless!(have_tools(), "skipping: arm64 Mach-O toolchain unavailable");
    let mode = Mode::from_env();
    let work = work_dir();
    let dir = work.path();
    let sources = corpus::write(&dir.join("src"), size(&mode), true, false);
    let target = "--target=arm64-apple-macos11";
    let objects = compile(&sources, &["clang", target], &["clang++", target], &["-g", "-O1"]);
    let sdk = Sdk::or_stand_in();
    let base = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0", "-syslibroot", &sdk.path, "-lSystem"];
    let out = dir.join("out");
    let link = |name: &str, flags: &[&str]| Link {
        name: name.into(),
        dir: dir.to_owned(),
        args: [
            strings(&base),
            strings(flags),
            vec!["-o".into(), out.join(name).display().to_string()],
            strings(&objects),
        ]
        .concat(),
        output: out.join(name),
        extra: Vec::new(),
        threads: Threads::Ld64,
    };
    let links =
        [link("app", &["-dead_strip"]), link("libdet.dylib", &["-dylib", "-install_name", "@rpath/libdet.dylib"])];
    run_all(&links, &mode);
}
