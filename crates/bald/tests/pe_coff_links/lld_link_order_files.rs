//! `/ORDER:@file` compared with LLD 23's lld-link: which COMDAT leaders a
//! file moves, in what order, and which names it reports missing, across
//! objects, data, ICF, `/OPT:REF`, i386 decoration, C++ names, archives and
//! repeated lines.

use crate::support::{cc_for, clang_tools};
use bald_test_support_lld::{Flavor, reference_lld, reference_lld_path};
use bald_test_support_pe::pe::{P, bald_as_lld_link};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const X64: &str = "x86_64-pc-windows-msvc";
const I386: &str = "i686-pc-windows-msvc";

/// Functions and data in their own COMDATs, two of them identical for ICF and
/// one referenced by nothing.
const PROGRAM: &str = "int fa(void) { return 1; }\n\
    int fb(void) { return 2; }\n\
    int fc(void) { return 3; }\n\
    const int ra = 1, rb = 2;\n\
    int da = 3, db = 4;\n\
    int fx(int x) { return x * 7 + 1; }\n\
    int fy(int x) { return x * 7 + 1; }\n\
    int unused_listed(void) { return 8; }\n\
    int main(void) { return fa() + fb() + fc() + ra + rb + da + db + fx(1) + fy(2); }\n";

fn ready() -> bool {
    if !reference_lld_path(Flavor::LldLink).is_file() {
        eprintln!("skipping: no reference lld-link");
        return false;
    }
    clang_tools(&[])
}

/// One link's map, as `(address, symbol)` in address order, and its stderr.
struct Linked {
    symbols: Vec<(u64, String)>,
    stderr: String,
}

impl Linked {
    /// `names` in the order the image lays them out.
    fn order(&self, names: &[&str]) -> Vec<String> {
        let mut seen = Vec::new();
        for (_, name) in &self.symbols {
            if names.contains(&name.as_str()) && !seen.contains(name) {
                seen.push(name.clone());
            }
        }
        seen
    }

    /// The names the missing-symbol warnings report, sorted.
    fn missing(&self) -> Vec<String> {
        let mut names: Vec<String> = self
            .stderr
            .lines()
            .filter_map(|line| line.split_once("missing symbol: "))
            .map(|(_, rest)| rest.split_whitespace().next().unwrap_or("").to_owned())
            .collect();
        names.sort();
        names
    }
}

fn compile(t: &P, target: &str, name: &str, source: &str) -> PathBuf {
    cc_for(t, target, name, source, &["-O0", "-ffunction-sections", "-fdata-sections"])
}

/// Link `inputs` with `/order:@<file holding order>` under lld-link and bald.
fn link_both(t: &P, stem: &str, order: &str, args: &[&str], inputs: &[&Path]) -> [Linked; 2] {
    let file = t.path(&format!("{stem}.order"));
    std::fs::write(&file, order).unwrap();
    let mut bald = bald_as_lld_link(t.dir.path());
    bald.env("BALD_CACHE", "0");
    [(reference_lld(Flavor::LldLink), "ref"), (bald, "bald")].map(|(mut command, who)| {
        let map = t.path(&format!("{stem}.{who}.map"));
        let output: Output = command
            .current_dir(t.dir.path())
            // Mangled names stay one map field each.
            .args(["/nologo", "/nodefaultlib", "/entry:main", "/demangle:no"])
            .arg(format!("/order:@{}", file.display()))
            .arg(format!("/out:{}", t.path(&format!("{stem}.{who}.exe")).display()))
            .arg(format!("/lldmap:{}", map.display()))
            .args(args)
            .args(inputs)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(output.status.success(), "{who}: {stderr}");
        let symbols = std::fs::read_to_string(&map)
            .unwrap()
            .lines()
            .filter_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                let [address, _, _, name] = fields[..] else { return None };
                let address = u64::from_str_radix(address, 16).ok()?;
                (!name.contains(':')).then(|| (address, name.to_owned()))
            })
            .collect();
        Linked { symbols, stderr }
    })
}

#[track_caller]
fn assert_same(stem: &str, [reference, bald]: &[Linked; 2], names: &[&str], expected: &[&str]) {
    assert_eq!(reference.order(names), expected, "{stem}: lld-link's layout");
    assert_eq!(bald.order(names), reference.order(names), "{stem}: bald lays the names out as lld-link does");
    assert_eq!(bald.missing(), reference.missing(), "{stem}: bald reports lld-link's missing names");
}

/// Listed leaders from any object come first, in file order; whitespace,
/// blank lines, CRLF and `#` comments are not names.
#[test]
fn listed_leaders_lead_their_sections_in_file_order() {
    if !ready() {
        return;
    }
    let t = P::new();
    let program = compile(&t, X64, "m.c", PROGRAM);
    let other = compile(&t, X64, "o.c", "int fo(void) { return 5; }\n");
    let functions = ["fa", "fb", "fc", "fo", "main"];
    // `/include` keeps `fo`, which nothing calls, from `/OPT:REF`.
    let linked = link_both(&t, "code", "fc\nmain\nfo\nfa\n", &["/include:fo"], &[&program, &other]);
    assert_same("code", &linked, &functions, &["fc", "main", "fo", "fa", "fb"]);
    let linked = link_both(&t, "spacing", "\n  fc\t\n# fb\n\nfb \r\nfa\r\n", &[], &[&program]);
    assert_same("spacing", &linked, &functions, &["fc", "fb", "fa", "main"]);
    let linked = link_both(&t, "data", "db\nda\nrb\nra\n", &[], &[&program]);
    assert_same("data", &linked, &["da", "db"], &["db", "da"]);
}

/// A repeated name takes the place its last line gives it, counting only the
/// names ordered before that line; equal places keep the input order.
#[test]
fn repeated_names_take_their_last_place() {
    if !ready() {
        return;
    }
    let t = P::new();
    let program = compile(&t, X64, "m.c", PROGRAM);
    let names = ["fa", "fb", "fc"];
    for (index, (order, expected)) in [
        ("fb\nfa\nfb\n", ["fa", "fb", "fc"]),
        ("fb\nfb\nfa\n", ["fa", "fb", "fc"]),
        ("fc\nfb\nfb\nfa\n", ["fc", "fa", "fb"]),
        ("fb\nfa\nfb\nfc\n", ["fa", "fb", "fc"]),
        ("fc\nfa\nfb\nfc\n", ["fa", "fb", "fc"]),
        // A missing name takes no place, so fa ties the repeated fb.
        ("fb\nfb\nabsent\nfa\nfc\n", ["fa", "fb", "fc"]),
    ]
    .into_iter()
    .enumerate()
    {
        let stem = format!("repeat{index}");
        let linked = link_both(&t, &stem, order, &[], &[&program]);
        assert_same(&format!("{stem} {order:?}"), &linked, &names, &expected);
    }
}

/// Names only an unextracted archive member defines and non-COMDAT code are
/// missing; a static function's COMDAT and one `/OPT:REF` drops are not.
#[test]
fn missing_names_follow_lld_link() {
    if !ready() {
        return;
    }
    let t = P::new();
    let program = compile(
        &t,
        X64,
        "s.c",
        "static int __attribute__((noinline)) hidden(void) { return 9; }\n\
         int la(void);\n\
         int main(void) { return hidden() + la(); }\n",
    );
    let first = compile(&t, X64, "la.c", "int la(void) { return 1; }\n");
    let second = compile(&t, X64, "lc.c", "int lc(void) { return 3; }\n");
    let archive = t.llvm_lib("l.lib", &[&first, &second]);
    let linked = link_both(&t, "missing", "lc\nhidden\nla\nmain\n", &[], &[&program, &archive]);
    assert_same("missing", &linked, &["hidden", "la", "main"], &["hidden", "la", "main"]);
    assert_eq!(linked[0].missing(), ["lc"]);
    let plain = cc_for(&t, X64, "p.c", PROGRAM, &["-O0", "-fno-function-sections"]);
    let linked = link_both(&t, "plain", "fb\nfa\n", &[], &[&plain]);
    assert_same("plain", &linked, &["fa", "fb"], &["fa", "fb"]);
    let program = compile(&t, X64, "m.c", PROGRAM);
    for (stem, opt) in [("ref", "/opt:ref"), ("noref", "/opt:noref")] {
        let linked = link_both(&t, stem, "unused_listed\nfb\nfx\nfy\n", &[opt, "/opt:icf"], &[&program]);
        assert_same(stem, &linked, &["fa", "fb", "fc"], &["fb", "fa", "fc"]);
        assert!(linked[0].missing().is_empty(), "{stem}: {}", linked[0].stderr);
    }
}

/// i386 names are matched with the C prefix added unless already decorated;
/// C++ names are matched as mangled.
#[test]
fn decorated_and_mangled_names_match_as_lld_link_matches_them() {
    if !ready() {
        return;
    }
    let t = P::new();
    let program = compile(&t, I386, "m32.c", PROGRAM);
    let linked = link_both(&t, "i386", "fb\nmain\nfa\n", &["/machine:x86"], &[&program]);
    assert_same("i386", &linked, &["_fa", "_fb", "_fc", "_main"], &["_fb", "_main", "_fa", "_fc"]);
    let calls = compile(
        &t,
        I386,
        "s.c",
        "int __stdcall sa(int x) { return x; }\n\
         int __stdcall sb(int x) { return x + 1; }\n\
         int __fastcall fa2(int x) { return x + 2; }\n\
         int main(void) { return sa(1) + sb(2) + fa2(3); }\n",
    );
    // Plain names gain the C prefix, so neither these nor already-prefixed
    // names reach stdcall or C functions; both linkers report the name looked up.
    let linked = link_both(&t, "undecorated", "sb\nsa\n", &["/machine:x86"], &[&calls]);
    assert_same("undecorated", &linked, &["_sa@4", "_sb@4"], &["_sa@4", "_sb@4"]);
    assert_eq!(linked[0].missing(), ["_sa", "_sb"]);
    let linked = link_both(&t, "prefixed", "_fb\n_fa\n", &["/machine:x86"], &[&program]);
    assert_same("prefixed", &linked, &["_fa", "_fb"], &["_fa", "_fb"]);
    assert_eq!(linked[0].missing(), ["__fa", "__fb"]);
    let linked = link_both(&t, "stdcall", "_sb@4\n@fa2@4\n_sa@4\n", &["/machine:x86"], &[&calls]);
    assert_same("stdcall", &linked, &["_sa@4", "_sb@4", "@fa2@4", "_main"], &["_sb@4", "@fa2@4", "_sa@4", "_main"]);
    let cxx = compile(
        &t,
        X64,
        "c.cpp",
        "namespace n { int f(int x) { return x; } int f(double x) { return (int)x + 1; } }\n\
         template <class T> T tw(T x) { return x * 2; }\n\
         extern \"C\" int _fltused = 0;\n\
         int main() { return n::f(1) + n::f(2.0) + tw(3) + (int)tw(4.0); }\n",
    );
    let names = ["??$tw@N@@YANN@Z", "?f@n@@YAHN@Z", "main", "?f@n@@YAHH@Z", "??$tw@H@@YAHH@Z"];
    let order = names[..4].join("\n");
    let linked = link_both(&t, "cxx", &order, &[], &[&cxx]);
    assert_same("cxx", &linked, &names, &names);
}

/// ARM64 code and its `.pdata` follow the order as on x64.
#[test]
fn arm64_and_unwind_data_follow_the_order() {
    if !ready() {
        return;
    }
    let t = P::new();
    let program = compile(&t, "aarch64-pc-windows-msvc", "ma.c", PROGRAM);
    let linked = link_both(&t, "arm64", "fc\nmain\nfa\n", &["/machine:arm64"], &[&program]);
    assert_same("arm64", &linked, &["fa", "fb", "fc", "main"], &["fc", "main", "fa", "fb"]);
    let program = compile(&t, X64, "m.c", PROGRAM);
    let linked = link_both(&t, "unwind", "fb\nfa\n", &[], &[&program]);
    assert_same("unwind", &linked, &["fa", "fb"], &["fb", "fa"]);
    let starts = |who: &str| {
        let image = t.path(&format!("unwind.{who}.exe"));
        let text = Command::new("llvm-readobj").arg("--unwind").arg(&image).output().unwrap();
        String::from_utf8_lossy(&text.stdout)
            .lines()
            .filter(|line| line.contains("StartAddress"))
            .map(str::trim)
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    assert_eq!(starts("bald"), starts("ref"), "bald's .pdata follows the order as lld-link's does");
}
