//! `/OPT:REF` (and the MinGW driver's `--gc-sections`) compared with LLD 23:
//! which symbols survive from the entry point, `/include`, exports,
//! `.drectve` `/include` and `/export`, data references, alternate names,
//! static constructors and templates, with ICF, `/debug` and in DLLs.

use crate::support::{cc_for, clang_tools};
use bald_test_support_lld::{Flavor, reference_lld, reference_lld_path};
use bald_test_support_pe::pe::{P, bald_as_lld_link};
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

/// Roots of every kind beside dead code and data; `ENTRY` names the entry.
const ROOTS: &str = "int used(void) { return 1; }\n\
    int dead(void) { return 2; }\n\
    int inc_root(void) { return 3; }\n\
    __declspec(dllexport) int exported_root(void) { return 4; }\n\
    int drectve_inc(void) { return 5; }\n\
    int drectve_exp(void) { return 6; }\n\
    #pragma comment(linker, \"/include:drectve_inc\")\n\
    #pragma comment(linker, \"/export:drectve_exp\")\n\
    int dead_data = 7;\n\
    int used_data = 8;\n\
    int via_data(void) { return 9; }\n\
    int (*fp)(void) = via_data;\n\
    int unused_fp_target(void) { return 10; }\n\
    int (*dead_fp)(void) = unused_fp_target;\n\
    int ENTRY(void) { return used() + used_data + fp(); }\n";

const KEPT_FROM_MAIN: [&str; 9] =
    ["drectve_exp", "drectve_inc", "exported_root", "fp", "main", "used", "used_data", "via_data", "inc_root"];

fn ready() -> bool {
    if !reference_lld_path(Flavor::LldLink).is_file() {
        eprintln!("skipping: no reference lld-link");
        return false;
    }
    clang_tools(&[])
}

/// The symbol names an `/lldmap` or `-Map` lists.
fn kept(map: &Path) -> BTreeSet<String> {
    std::fs::read_to_string(map)
        .unwrap()
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let [address, _, _, name] = fields[..] else { return None };
            u64::from_str_radix(address, 16).ok()?;
            (!name.contains(':') && !name.starts_with('.')).then(|| name.to_owned())
        })
        .collect()
}

fn run_link(mut command: Command, stem: &str, args: &[String]) {
    let output = command.env("BALD_CACHE", "0").args(args).output().unwrap();
    assert!(output.status.success(), "{stem}: {}", String::from_utf8_lossy(&output.stderr));
}

/// Link in lld-link mode with LLD and bald; assert both keep `expected`.
#[track_caller]
fn lld_link_keeps(t: &P, stem: &str, args: &[&str], input: &Path, expected: &[&str]) {
    let mut kept_sets = Vec::new();
    for (command, who) in [(reference_lld(Flavor::LldLink), "ref"), (bald_as_lld_link(t.dir.path()), "bald")] {
        let map = t.path(&format!("{stem}.{who}.map"));
        let mut line: Vec<String> = ["/nologo", "/nodefaultlib", "/demangle:no"].map(String::from).to_vec();
        line.extend(args.iter().map(|arg| arg.to_string()));
        line.push(format!("/lldmap:{}", map.display()));
        line.push(format!("/out:{}", t.path(&format!("{stem}.{who}.exe")).display()));
        line.push(input.display().to_string());
        run_link(command, stem, &line);
        kept_sets.push(kept(&map));
    }
    let expected: BTreeSet<String> = expected.iter().map(|name| name.to_string()).collect();
    assert_eq!(kept_sets[0], expected, "{stem}: LLD keeps");
    assert_eq!(kept_sets[1], kept_sets[0], "{stem}: bald keeps what LLD keeps");
}

/// The entry point, `/include`, `dllexport`, `.drectve` directives and data
/// references root sections; `/OPT:NOREF` and `/debug` alone keep everything;
/// a DLL without an entry keeps its exports alone.
#[test]
fn roots_keep_what_lld_link_keeps() {
    if !ready() {
        return;
    }
    let t = P::new();
    let object = cc_for(
        &t,
        "x86_64-pc-windows-msvc",
        "roots.c",
        &ROOTS.replace("ENTRY", "main"),
        &["-O0", "-ffunction-sections", "-fdata-sections"],
    );
    lld_link_keeps(&t, "ref", &["/entry:main", "/opt:ref", "/include:inc_root"], &object, &KEPT_FROM_MAIN);
    let without_include = &KEPT_FROM_MAIN[..8];
    lld_link_keeps(&t, "debug-ref", &["/entry:main", "/debug", "/opt:ref"], &object, without_include);
    let everything = [&KEPT_FROM_MAIN[..], &["dead", "dead_data", "dead_fp", "unused_fp_target"]].concat();
    lld_link_keeps(&t, "noref", &["/entry:main", "/opt:noref"], &object, &everything);
    lld_link_keeps(&t, "debug", &["/entry:main", "/debug"], &object, &everything);
    lld_link_keeps(
        &t,
        "dll",
        &["/dll", "/noentry", "/opt:ref"],
        &object,
        &["drectve_exp", "drectve_inc", "exported_root"],
    );
}

/// Static constructors (their `.CRT$XCU` entries root them), used template
/// instances and alternate names' defaults survive; dead templates and
/// inline functions do not, with ICF or without.
#[test]
fn constructors_templates_and_alternate_names_keep_what_lld_link_keeps() {
    if !ready() {
        return;
    }
    let t = P::new();
    let object = cc_for(
        &t,
        "x86_64-pc-windows-msvc",
        "cpp.cpp",
        "extern \"C\" int _fltused = 0;\n\
         struct Ctor { Ctor(); }; int ctor_ran = 0; Ctor::Ctor() { ctor_ran = 1; }\n\
         static Ctor ctor_instance;\n\
         template <class T> T dead_tmpl(T x) { return x + 1; }\n\
         template <class T> T live_tmpl(T x) { return x + 2; }\n\
         inline int dead_inline() { return 5; }\n\
         extern \"C\" int alt_default(void) { return 7; }\n\
         #pragma comment(linker, \"/alternatename:alt_name=alt_default\")\n\
         extern \"C\" int alt_name(void);\n\
         extern \"C\" int main() { return live_tmpl(1) + alt_name(); }\n\
         int force_dead_tmpl() { return dead_tmpl(3.0) + dead_inline(); }\n",
        &["-O0", "-ffunction-sections", "-fdata-sections", "-Wno-main"],
    );
    let expected = [
        "??$live_tmpl@H@@YAHH@Z",
        "??0Ctor@@QEAA@XZ",
        "??__Ector_instance@@YAXXZ",
        "?ctor_ran@@3HA",
        "_GLOBAL__sub_I_cpp.cpp",
        "alt_default",
        "alt_name",
        "ctor_instance",
        "main",
    ];
    lld_link_keeps(&t, "cpp", &["/entry:main", "/opt:ref"], &object, &expected);
    lld_link_keeps(&t, "cpp-icf", &["/entry:main", "/opt:ref,icf"], &object, &expected);
}

/// The MinGW driver's `--gc-sections` keeps what ld.lld keeps, with and
/// without `--export-all-symbols`.
#[test]
fn mingw_gc_sections_keeps_what_ld_lld_keeps() {
    if !ready() {
        return;
    }
    let ld_lld = reference_lld_path(Flavor::LdLld);
    if !ld_lld.is_file() {
        eprintln!("skipping: no reference ld.lld");
        return;
    }
    let t = P::new();
    // MinGW's `main` calls `__main`, which only the CRT defines.
    let object = cc_for(
        &t,
        "x86_64-w64-mingw32",
        "roots.c",
        &ROOTS.replace("ENTRY", "start"),
        &["-O0", "-ffunction-sections", "-fdata-sections"],
    );
    let bald = bald_test_support_base::bald_as(t.dir.path(), "ld.lld");
    for (stem, extra) in [("gc", &[][..]), ("gc-export-all", &["--export-all-symbols"][..])] {
        let mut kept_sets = Vec::new();
        for (linker, who) in [(&ld_lld, "ref"), (&bald, "bald")] {
            let map = t.path(&format!("{stem}.{who}.map"));
            let mut line: Vec<String> = ["-m", "i386pep", "-e", "start", "--gc-sections"].map(String::from).to_vec();
            line.extend(extra.iter().map(|arg| arg.to_string()));
            line.push(format!("-Map={}", map.display()));
            line.extend(["-o".to_owned(), t.path(&format!("{stem}.{who}.exe")).display().to_string()]);
            line.push(object.display().to_string());
            run_link(Command::new(linker), stem, &line);
            kept_sets.push(kept(&map));
        }
        // Exporting every symbol makes every symbol a root.
        assert_eq!(kept_sets[0].contains("dead"), !extra.is_empty(), "{stem}: {:?}", kept_sets[0]);
        assert_eq!(kept_sets[1], kept_sets[0], "{stem}: bald keeps what ld.lld keeps");
    }
}

/// lld-link lays its export directory out unaligned where `.edata` merges
/// into `.rdata`, right after the data before it: whole maps match.
#[test]
fn export_directories_lay_out_as_lld_link_lays_them_out() {
    if !ready() {
        return;
    }
    let t = P::new();
    let object = cc_for(
        &t,
        "x86_64-pc-windows-msvc",
        "m.c",
        "int fa(void) { return 1; }\nint fb(void) { return 2; }\n\
         int fx(int x) { return x * 7 + 1; }\nint fy(int x) { return x * 7 + 1; }\n\
         const char msg[] = \"hello\";\nint data_v = 3;\n\
         __declspec(dllexport) int exported(void) { return data_v; }\n\
         int main(void) { return fa() + fb() + fx(1) + fy(2) + msg[0]; }\n",
        &["-O0", "-ffunction-sections", "-fdata-sections"],
    );
    for (stem, args) in
        [("exe", &["/entry:main", "/opt:ref,icf"][..]), ("dll", &["/dll", "/noentry", "/opt:noref"][..])]
    {
        let maps = [(reference_lld(Flavor::LldLink), "ref"), (bald_as_lld_link(t.dir.path()), "bald")].map(
            |(command, who)| {
                // The same file name in each directory: the export directory names it.
                let dir = t.path(who);
                std::fs::create_dir_all(&dir).unwrap();
                let line: Vec<String> = ["/nologo", "/nodefaultlib", "/subsystem:console"]
                    .iter()
                    .chain(args)
                    .map(|arg| arg.to_string())
                    .chain([
                        format!("/lldmap:{}", dir.join(format!("{stem}.map")).display()),
                        format!("/out:{}", dir.join(format!("{stem}.exe")).display()),
                        object.display().to_string(),
                    ])
                    .collect();
                run_link(command, stem, &line);
                std::fs::read_to_string(dir.join(format!("{stem}.map"))).unwrap()
            },
        );
        assert_eq!(maps[1], maps[0], "{stem}: bald's map is lld-link's");
    }
}
