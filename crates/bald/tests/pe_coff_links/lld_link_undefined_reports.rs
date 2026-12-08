//! Undefined symbols in lld-link mode compared with LLD 23: whether the link
//! fails, which names it reports (in bald's own wording), and what `/force`
//! writes. Unreferenced code and `/OPT:REF` do not hide a name; members an
//! archive does not extract report nothing.

use crate::support::{cc_for, clang_tools};
use bald_test_support_lld::{Flavor, reference_lld, reference_lld_path};
use bald_test_support_pe::pe::{P, bald_as_lld_link};
use std::collections::BTreeSet;
use std::path::Path;

const BASE: [&str; 4] = ["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:main"];

fn ready() -> bool {
    if !reference_lld_path(Flavor::LldLink).is_file() {
        eprintln!("skipping: no reference lld-link");
        return false;
    }
    clang_tools(&["llvm-lib"])
}

/// One link's outcome: success, the undefined names it reported, and
/// whether it wrote an image.
#[derive(Debug, PartialEq)]
struct Outcome {
    ok: bool,
    names: BTreeSet<String>,
    image: bool,
}

/// lld-link writes `undefined symbol: NAME` (an import as
/// `__declspec(dllimport) NAME`); bald writes ``undefined symbol `NAME` ``
/// (an import as `__imp_NAME`).
fn names(stderr: &str) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for line in stderr.lines() {
        if let Some((_, rest)) = line.split_once("undefined symbol: ") {
            let name = rest.trim();
            names.insert(name.strip_prefix("__declspec(dllimport) ").map_or(name.to_owned(), |n| format!("__imp_{n}")));
        } else if let Some((_, rest)) = line.split_once("undefined symbol `") {
            names.insert(rest.split('`').next().unwrap_or("").to_owned());
        }
    }
    names
}

#[track_caller]
fn same(t: &P, stem: &str, args: &[&str], inputs: &[&Path], expected: &Outcome) {
    let outcomes: Vec<Outcome> = [(reference_lld(Flavor::LldLink), "ref"), (bald_as_lld_link(t.dir.path()), "bald")]
        .into_iter()
        .map(|(mut command, who)| {
            let image = t.path(&format!("{stem}.{who}.exe"));
            let output = command
                .current_dir(t.dir.path())
                .env("BALD_CACHE", "0")
                .args(BASE)
                .arg(format!("/out:{}", image.display()))
                .args(args)
                .args(inputs)
                .output()
                .unwrap();
            Outcome {
                ok: output.status.success(),
                names: names(&String::from_utf8_lossy(&output.stderr)),
                image: image.is_file(),
            }
        })
        .collect();
    assert_eq!(&outcomes[0], expected, "{stem}: LLD");
    assert_eq!(outcomes[1], outcomes[0], "{stem}: bald fails, reports and writes as LLD does");
}

fn outcome(ok: bool, names: &[&str], image: bool) -> Outcome {
    Outcome { ok, names: names.iter().map(|name| name.to_string()).collect(), image }
}

/// Every undefined name is reported once, even from code nothing calls and
/// under `/OPT:REF`; `/force` writes the image anyway.
#[test]
fn every_undefined_name_is_reported_and_force_writes_the_image() {
    if !ready() {
        return;
    }
    let t = P::new();
    let object = cc_for(
        &t,
        "x86_64-pc-windows-msvc",
        "a.c",
        "int miss1(void); int miss2(void); int miss_dead(void);\n\
         int used(void) { return miss1() + miss1() + miss2(); }\n\
         int dead(void) { return miss_dead(); }\n\
         int main(void) { return used(); }\n",
        &["-O0", "-ffunction-sections"],
    );
    let all = ["miss1", "miss2", "miss_dead"];
    same(&t, "basic", &[], &[&object], &outcome(false, &all, false));
    same(&t, "opt-ref", &["/opt:ref"], &[&object], &outcome(false, &all, false));
    same(&t, "force", &["/force"], &[&object], &outcome(true, &all, true));
    same(&t, "force-unresolved", &["/force:unresolved"], &[&object], &outcome(true, &all, true));
}

/// Imports, `/include` names and alternate names without their default are
/// undefined; an archive member nothing extracts reports nothing.
#[test]
fn imports_roots_alternate_names_and_archives_report_as_lld_link_does() {
    if !ready() {
        return;
    }
    let t = P::new();
    let cc = |name: &str, source: &str| cc_for(&t, "x86_64-pc-windows-msvc", name, source, &["-O0"]);
    let import = cc(
        "imp.c",
        "__declspec(dllimport) int imported_missing(void);\nint main(void) { return imported_missing(); }\n",
    );
    same(&t, "import", &[], &[&import], &outcome(false, &["__imp_imported_missing"], false));
    let alternate = cc(
        "alt.c",
        "#pragma comment(linker, \"/alternatename:weakf=nonexistent_default\")\n\
         int weakf(void);\nint main(void) { return weakf(); }\n",
    );
    same(&t, "alternate", &[], &[&alternate], &outcome(false, &["weakf"], false));
    let main = cc("main.c", "int main(void) { return 0; }\n");
    same(&t, "include", &["/include:not_anywhere"], &[&main], &outcome(false, &["not_anywhere"], false));
    let member = cc("member.c", "int needs_missing(void);\nint member_fn(void) { return needs_missing(); }\n");
    let archive = t.llvm_lib("l.lib", &[&member]);
    same(&t, "archive", &[], &[&main, &archive], &outcome(true, &[], true));
}
