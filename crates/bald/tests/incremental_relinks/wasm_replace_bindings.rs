//! Edits to a codegen unit that change what a full link binds, runs or
//! orders outside it: a re-placing patch must take them as a full link
//! would, or leave them to one.
use std::path::Path;
use std::process::{Command, Output};

const VAL: &str = "__attribute__((export_name(\"val\"))) int val(void)";

fn tools() -> bool {
    let has = |tool: &str| Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success());
    ["clang", "node", "llvm-ar"].into_iter().all(has)
}

fn compile(dir: &Path, stem: &str, source: &str) {
    // Assembly starts with a directive, C++ with `inline`.
    let ext = if source.starts_with('.') {
        "s"
    } else if source.starts_with("inline") {
        "cc"
    } else {
        "c"
    };
    let input = dir.join(format!("{stem}.{ext}"));
    std::fs::write(&input, source).unwrap();
    let flags: &[&str] = match ext {
        "s" => &["-mexception-handling", "-mreference-types"],
        "cc" => &["-O1", "-std=c++17"],
        _ => &["-O1", "-ffunction-sections", "-fdata-sections"],
    };
    let mut clang = Command::new("clang");
    clang.args(["--target=wasm32", "-c"]).args(flags).arg(input).arg("-o").arg(dir.join(format!("{stem}.o")));
    let out = clang.output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

fn link(dir: &Path, output: &str, args: &[&str]) -> Output {
    let mut command = Command::new(bald_test_support_base::bald_executable());
    let cache = if output.starts_with("scratch") { "0".into() } else { dir.join("cache") };
    command.current_dir(dir).env("BALD_CACHE", cache);
    command.args(["-flavor", "wasm", "--stats", "--incremental", "-o", output]).args(args).output().unwrap()
}

/// What each export returns, in order, after `_initialize`.
fn run(path: &Path) -> String {
    let script = "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
        const e = new WebAssembly.Instance(m, {}).exports; if (e._initialize) e._initialize();\
        console.log(Object.keys(e).filter(k => typeof e[k] == 'function').sort().map(k => k + '=' + e[k]()).join())";
    let out = Command::new("node").args(["-e", script]).arg(path).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

/// Links `args`, which name `a.rcgu.o`, with it compiled from `before` and
/// then `after`: the relink runs as a scratch link does or fails as it
/// does. Returns whether it was a re-placing patch.
fn edit(others: &[(&str, &str)], archive: &[&str], args: &[&str], before: &str, after: &str) -> bool {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    std::fs::create_dir(dir.join("scratch")).unwrap();
    for (stem, source) in others {
        compile(dir, stem, source);
    }
    // Each: the operation, the archive and its members.
    for words in archive {
        let status = Command::new("llvm-ar").current_dir(dir).args(words.split(' ')).status().unwrap();
        assert!(status.success());
    }
    compile(dir, "a.rcgu", before);
    let first = link(dir, "out.wasm", args);
    assert!(first.status.success(), "{}", String::from_utf8_lossy(&first.stderr));
    compile(dir, "a.rcgu", after);
    let relink = link(dir, "out.wasm", args);
    let scratch = link(dir, "scratch/out.wasm", args);
    let log = String::from_utf8_lossy(&relink.stderr).into_owned();
    assert_eq!(relink.status.success(), scratch.status.success(), "{args:?}: {log}");
    if scratch.status.success() {
        assert_eq!(run(&dir.join("out.wasm")), run(&dir.join("scratch/out.wasm")), "{args:?}: {log}");
    }
    log.contains("replace-link")
}

/// `val` returns 1, then calls `N`, which more than one input offers.
fn calls_n(others: &[(&str, &str)], archive: &[&str], inputs: &[&str]) -> bool {
    let args = [&["--no-entry", "a.rcgu.o"], inputs].concat();
    edit(others, archive, &args, &format!("{VAL} {{ return 1; }}"), &format!("int N(void); {VAL} {{ return N(); }}"))
}

#[test]
fn new_references_load_the_member_a_full_link_would() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let members = [("m5", "int N(void) { return 5; }"), ("m6", "int N(void) { return 6; }")];
    // A library found by `-l` is searched, so the patch still applies.
    assert!(calls_n(&members, &["rcs libfive.a m5.o", "rcs l6.a m6.o"], &["-L.", "-lfive", "l6.a"]));
    for (op, first) in [
        ("rcsT l5.a m5.o", &["l5.a", "l6.a"][..]),
        ("rcS l5.a m5.o", &["l5.a", "l6.a"]),
        ("rcs l5.a m5.o", &["--start-lib", "m5.o", "--end-lib", "l6.a"]),
    ] {
        calls_n(&members, &[op, "rcs l6.a m6.o"], first);
    }
}

#[test]
fn new_references_load_a_member_from_before_the_definition() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let user = |linkage: &str| {
        format!(
            "volatile int seven = 7; __attribute__(({linkage})) int N(void) {{ return seven; }}\n\
             __attribute__((export_name(\"w\"))) int w(void) {{ return N() + 100; }}"
        )
    };
    let member = ("m", "int N(void) { return 5; }");
    for user in [user("noinline"), user("weak")] {
        calls_n(&[member, ("b", user.as_str())], &["rcs lib.a m.o"], &["lib.a", "b.o"]);
        // After the definition the archive offers nothing new.
        assert!(calls_n(&[member, ("b", user.as_str())], &["rcs lib.a m.o"], &["b.o", "lib.a"]));
    }
}

#[test]
fn new_definitions_meet_those_of_a_library() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let library = [("k", "int N(void) { return 5; } int M(void) { return 9; }")];
    let before = format!("int M(void); {VAL} {{ return M(); }}");
    for linkage in ["weak", "noinline"] {
        let after = format!(
            "int M(void); __attribute__(({linkage})) int N(void) {{ return 70; }} {VAL} {{ return M() + N(); }}"
        );
        edit(&library, &["rcs libk.a k.o"], &["--no-entry", "a.rcgu.o", "-L.", "-lk"], &before, &after);
    }
}

/// With no call to `__wasm_call_ctors` left, each export runs the constructors.
#[test]
fn dropping_the_last_constructor_call_wraps_the_exports() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let ctor =
        "volatile int v; __attribute__((constructor)) static void c(void) { v += 42; } int get(void) { return v; }";
    let unit = |body: &str| {
        format!(
            "extern void __wasm_call_ctors(void); int get(void);\n\
             __attribute__((export_name(\"_initialize\"))) void init(void) {{ {body} }}\n{VAL} {{ return get(); }}"
        )
    };
    let args = ["--no-entry", "a.rcgu.o", "b.o"];
    edit(&[("b", ctor)], &[], &args, &unit("__wasm_call_ctors();"), &unit(""));
    edit(&[("b", ctor)], &[], &args, &unit(""), &unit("__wasm_call_ctors();"));
}

/// A weak reference keeps no member selected, nor its constructors.
#[test]
fn weak_references_keep_no_member() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let member = "volatile int z; __attribute__((constructor)) static void c(void) { z = 1; }\n\
        __attribute__((noinline)) int N(void) { return 5 + z; }";
    let weak =
        "__attribute__((weak)) int N(void); __attribute__((export_name(\"b\"))) int b(void) { return N ? N() : -1; }";
    let before = format!("int N(void); {VAL} {{ return N(); }}");
    let args = ["--no-entry", "a.rcgu.o", "b.o", "m.a"];
    edit(&[("m", member), ("b", weak)], &["rcs m.a m.o"], &args, &before, &format!("{VAL} {{ return 9; }}"));
}

#[test]
fn a_renamed_entry_is_missed() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let unit = |entry: &str| format!("void {entry}(void) {{}} {VAL} {{ return 3; }}");
    edit(&[], &[], &["a.rcgu.o"], &unit("_start"), &unit("start"));
}

/// Two COMDAT segments of one bounded section trade places.
#[test]
fn bounded_segments_keep_their_order() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let one = "inline __attribute__((section(\"set\"), used)) volatile int e1 = 1;\n";
    let two = "inline __attribute__((section(\"set\"), used)) volatile int e2 = 2;\n";
    let reader = format!(
        "extern volatile int __start_set[], __stop_set[];\n\
         {VAL} {{ int r = 0; for (volatile int *p = __start_set; p < __stop_set; p++) r = r * 10 + *p; return r; }}"
    );
    let args = ["--no-entry", "a.rcgu.o", "b.o"];
    edit(&[("b", &reader)], &[], &args, &format!("{one}{two}"), &format!("{two}{one}"));
}

const FUNCTION: &str = ".section .text.NAME,\"\",@\n.globl NAME\n.type NAME,@function\n.export_name NAME, NAME\n\
    NAME:\n.functype NAME () -> (i32)\nBODY\nend_function\n";

fn function(name: &str, body: &str) -> String {
    FUNCTION.replace("NAME", name).replace("BODY", body)
}

#[test]
fn table_and_tag_definitions_that_change_link_in_full() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let args = ["--no-entry", "a.rcgu.o", "b.o"];
    let table =
        |min: u32| format!(".globl tab\n.tabletype tab, funcref, {min}\ntab:\n{}", function("x", "i32.const 1"));
    let size = format!(".tabletype tab, funcref\n{}", function("val", "table.size tab"));
    edit(&[("b", &size)], &[], &args, &table(4), &table(9));
    let tag = |ty: &str| format!(".globl tg\n.tagtype tg {ty}\ntg:\n{}", function("x", "i32.const 1"));
    let throw = "try i32\ni32.const 5\nthrow tg\ncatch tg\nend_try";
    let throw = format!(".tagtype tg i32\n{}", function("val", throw));
    edit(&[("b", &throw)], &[], &args, &tag("i32"), &tag("i64"));
    edit(&[("b", &throw)], &[], &args, &tag("i32"), &function("x", "i32.const 1"));
}

/// The name section names a local global as it does another input's global one.
#[test]
fn local_globals_are_not_taken_for_their_namesakes() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let set = |head: &str, name: &str, value: u32| {
        let body = format!("i32.const {value}\nglobal.set cnt\ni32.const 0");
        format!("{head}.globaltype cnt, i32\ncnt:\n{}", function(name, &body))
    };
    let others = [("c", set(".globl cnt\n", "setc", 11)), ("b", set("", "setb", 77))];
    let others = others.each_ref().map(|(stem, source)| (*stem, source.as_str()));
    let unit = |body: &str| format!(".globaltype cnt, i32\n{}", function("val", body));
    let args = ["--no-entry", "a.rcgu.o", "c.o", "b.o"];
    let after = unit("global.get cnt\ni32.const 200\ni32.add\nblock\nend_block");
    edit(&others, &[], &args, &unit("global.get cnt\ni32.const 100\ni32.add"), &after);
}

/// A member the link extracted for a dead function runs its constructors
/// and lists its registrations once an edit uses it.
#[test]
fn a_dead_member_an_edit_uses_brings_its_constructors() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let main = format!(
        "extern int __start_reg[] __attribute__((weak)), __stop_reg[] __attribute__((weak));\n\
         __attribute__((section(\"reg\"))) int first = 1; int ran; int f(int); int l2(int);\n\
         __attribute__((export_name(\"count\"))) int count(void) {{ return __stop_reg - __start_reg; }}\n\
         __attribute__((export_name(\"ran\"))) int get(void) {{ return ran; }}\n\
         {VAL} {{ return f(1) + l2(1) + first; }}"
    );
    let live = "int l1(int); int l2(int x) { return x * 3; } int l2dead(int x) { return l1(x); }";
    for effect in [
        "extern int ran; __attribute__((constructor)) static void c(void) { ran = 1; }",
        "__attribute__((section(\"reg\"), used)) static int r = 2;",
        "__attribute__((section(\"reg\"))) int r = 2;",
    ] {
        let dead = format!("{effect} int l1(int x) {{ return x + 5; }}");
        let args = ["--no-entry", "a.rcgu.o", "b.o", "l.a"];
        let others = [("b", main.as_str()), ("l1", dead.as_str()), ("l2", live)];
        let after = "int l1(int); int f(int x) { return l1(x); }";
        edit(&others, &["rcs l.a l1.o l2.o"], &args, "int f(int x) { return x; }", after);
    }
}

/// The list of stub functions beside an archive goes by the archive's name:
/// renaming the archive finds the new name's, then and later.
#[test]
fn renamed_archives_take_the_stub_list_of_their_new_name() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    compile(dir, "s", &format!("int f(void); {VAL} {{ return f(); }}"));
    compile(dir, "o", "int other(void) { return 1; }");
    for name in ["liba.a", "libb.a", "libc.a"] {
        assert!(Command::new("llvm-ar").current_dir(dir).args(["rcs", name, "o.o"]).status().unwrap().success());
    }
    let relink = |archive: &str| {
        let args = ["--no-entry", "--unresolved-symbols=ignore-all", "s.o", archive];
        let out = link(dir, "out.wasm", &args);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let module = std::fs::read(dir.join("out.wasm")).unwrap();
        (module.windows(6).any(|w| w == b"\x03env\x01f"), String::from_utf8_lossy(&out.stderr).contains("null-link"))
    };
    assert_eq!(relink("liba.a"), (false, false));
    std::fs::write(dir.join("libb.imports"), "f\n").unwrap();
    assert_eq!(relink("libb.a"), (true, false));
    std::fs::remove_file(dir.join("libb.imports")).unwrap();
    assert_eq!(relink("libb.a"), (false, false));
    // With no list beside either name the link is reused, and still looks.
    assert_eq!(relink("libc.a"), (false, true));
    std::fs::write(dir.join("libc.imports"), "f\n").unwrap();
    assert_eq!(relink("libc.a"), (true, false));
}

/// `c` reaches `N` in the member `M` extracted, whose strong definition
/// won. Once nothing asks for `M`, `c` alone extracts the first archive's.
#[test]
fn a_member_reached_by_a_name_others_define_may_go() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let ctor = "extern int ran; __attribute__((constructor)) static void c(void) { ran += 1; }";
    let first = format!("{ctor} __attribute__((weak)) int N(void) {{ return 5; }}");
    let second = format!("{ctor} int N(void) {{ return 6; }} int M(void) {{ return 7; }}");
    let user = "int N(void); int ran; __attribute__((export_name(\"w\"))) int w(void) { return N() * 10 + ran; }";
    let args = ["--no-entry", "a.rcgu.o", "c.o", "first.a", "second.a"];
    let others = [("c", user), ("f", first.as_str()), ("s", second.as_str())];
    let archives = ["rcs first.a f.o", "rcs second.a s.o"];
    let before = format!("int M(void); {VAL} {{ return M(); }}");
    edit(&others, &archives, &args, &before, &format!("{VAL} {{ return 1; }}"));
}

/// Sums up section `reg`, which the members of `used` add entries to.
const REG: &str = "extern int __start_reg[] __attribute__((weak)), __stop_reg[] __attribute__((weak));\n\
    __attribute__((export_name(\"reg\"))) int reg(void) { int r = 0;\n\
    for (volatile int *p = __start_reg; p < __stop_reg; p++) r = r * 10 + *p; return r; }\n";

fn used(name: &str, value: u32) -> String {
    let int = format!("__attribute__((section(\"reg\"), used)) static int r_{name} = {value};\n");
    format!("{int}int {name}(void) {{ return {value}; }}\n")
}

#[test]
fn a_member_only_weakly_referred_to_takes_its_entries_away() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    // Dead code of `b` selects the member, a weak reference keeps it live.
    let others = [("b", &*format!("{REG}int m(void); int unused(void) {{ return m(); }}")), ("m", &*used("m", 4))];
    let before = format!("__attribute__((weak)) int m(void); {VAL} {{ return m ? m() : 0; }}");
    let args = ["--no-entry", "a.rcgu.o", "b.o", "lib.a"];
    edit(&others, &["rcs lib.a m.o"], &args, &before, &format!("{VAL} {{ return 7; }}"));
}

#[test]
fn a_reference_beside_a_pulled_definition_loads_the_first_member() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    // `second` is loaded for `kept`; the edit pulls `extra` from it, and
    // its strong reference to `n` loads `first`.
    let first = format!("{}__attribute__((weak)) int n(void) {{ return 1; }}", used("first", 5));
    let second = "int kept(void) { return 3; } int extra(void) { return 4; }\n\
        __attribute__((weak)) int n(void) { return 2; }";
    let b = format!(
        "{REG}int kept(void); __attribute__((weak)) int n(void);\n\
         __attribute__((export_name(\"b\"))) int b(void) {{ return kept() + (n ? n() : 0); }}"
    );
    let others = [("b", &*b), ("first", &*first), ("second", second)];
    let args = ["--no-entry", "a.rcgu.o", "b.o", "lib.a"];
    let after = format!("int extra(void); int n(void); {VAL} {{ return extra() * 10 + n(); }}");
    edit(&others, &["rcs lib.a first.o second.o"], &args, &format!("{VAL} {{ return 7; }}"), &after);
}

#[test]
fn members_keep_the_order_of_their_first_requests() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    // Each member's constructor, and its entry in a section, follow those
    // of the member selected before it.
    let member = |name: &str, value: u32| {
        let run = format!("static void c(void) {{ trace = trace * 10 + {value}; }}");
        let run = format!("extern int trace; __attribute__((constructor)) {run}");
        format!("{}{run}", used(name, value))
    };
    let b = "int trace; int one(void); int two(void);\n\
        __attribute__((export_name(\"trace\"))) int t(void) { return trace; }\n\
        __attribute__((export_name(\"b\"))) int b(void) { return one() + two(); }\n";
    let b = format!("{b}{REG}");
    let others = [("b", &*b), ("one", &*member("one", 1)), ("two", &*member("two", 2))];
    let args = ["--no-entry", "lib.a", "a.rcgu.o", "b.o"];
    let calls = |body: &str| format!("int one(void); int two(void); {VAL} {{ return {body}; }}");
    let archive = ["rcs lib.a one.o two.o"];
    for (before, after) in [("7", "two()"), ("two()", "7"), ("one() * 3 + two()", "two() * 3 + one()")] {
        edit(&others, &archive, &args, &calls(before), &calls(after));
    }
    // One of them alone has no order to keep.
    let others = [("b", &*b), ("one", &*member("one", 1)), ("two", "int two(void) { return 2; }")];
    assert!(edit(&others, &archive, &args, &calls("7"), &calls("two()")));
}

#[test]
fn a_dropped_first_request_may_give_a_name_another_definition() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    // `a` loads `strong` for `n`. Without it `b` loads `weak` for `kept`
    // first, whose `n` the later request in `b` takes.
    let b = "int kept(void); int n(void);\n\
        __attribute__((export_name(\"b\"))) int b(void) { return kept() + n(); }";
    let weak = "int kept(void) { return 10; } __attribute__((weak)) int n(void) { return 2; }";
    let others = [("b", b), ("strong", "int n(void) { return 1; }"), ("weak", weak)];
    let args = ["--no-entry", "lib.a", "a.rcgu.o", "b.o"];
    let calls = format!("int n(void); {VAL} {{ return n(); }}");
    for (before, after) in [(&calls, &format!("{VAL} {{ return 7; }}")), (&format!("{VAL} {{ return 7; }}"), &calls)] {
        edit(&others, &["rcs lib.a strong.o weak.o"], &args, before, after);
    }
}

#[test]
fn a_weak_reference_misses_a_member_an_edit_left_behind() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    compile(dir, "m", "int m(void) { return 4; }");
    let status = Command::new("llvm-ar").current_dir(dir).args(["rcs", "lib.a", "m.o"]).status().unwrap();
    assert!(status.success());
    let args = ["--no-entry", "a.rcgu.o", "lib.a"];
    for (body, expected) in [
        (format!("int m(void); {VAL} {{ return m(); }}"), "val=4\n"),
        (format!("{VAL} {{ return 7; }}"), "val=7\n"),
        (format!("__attribute__((weak)) int m(void); {VAL} {{ return m ? m() : 0; }}"), "val=0\n"),
    ] {
        compile(dir, "a.rcgu", &body);
        let out = link(dir, "out.wasm", &args);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(run(&dir.join("out.wasm")), expected, "{}", String::from_utf8_lossy(&out.stderr));
    }
}

#[test]
fn a_member_only_dead_code_requests_takes_its_definitions_away() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    // `dead` loads `strong`, whose `n` overrides that of `weak`.
    let b = "int n(void); __attribute__((export_name(\"b\"))) int b(void) { return n(); }";
    let strong = "int n(void) { return 2; } int m(void) { return 3; }";
    let others = [("b", b), ("weak", "__attribute__((weak)) int n(void) { return 1; }"), ("strong", strong)];
    let args = ["--no-entry", "a.rcgu.o", "b.o", "lib.a"];
    let before = format!("int m(void); int dead(void) {{ return m(); }} {VAL} {{ return 7; }}");
    edit(&others, &["rcs lib.a weak.o strong.o"], &args, &before, &format!("{VAL} {{ return 8; }}"));
}

#[test]
fn a_member_only_another_requests_leaves_with_it() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    // `a` alone loads `first`, and `first` alone loads `second`.
    let b = "__attribute__((weak)) int m(void);\n\
        __attribute__((export_name(\"b\"))) int b(void) { return m ? m() : 0; }";
    let others =
        [("b", b), ("first", "int m(void); int f(void) { return m(); }"), ("second", "int m(void) { return 3; }")];
    let args = ["--no-entry", "a.rcgu.o", "b.o", "lib.a"];
    let before = format!("int f(void); {VAL} {{ return f(); }}");
    edit(&others, &["rcs lib.a first.o second.o"], &args, &before, &format!("{VAL} {{ return 8; }}"));
}

#[test]
fn a_loaded_member_loads_what_its_dead_code_requests() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let b = "__attribute__((weak)) int m(void);\n\
        __attribute__((export_name(\"b\"))) int b(void) { return m ? m() : 0; }";
    let first = "int m(void); int f(void) { return 5; } int dead(void) { return m(); }";
    let others = [("b", b), ("first", first), ("second", "int m(void) { return 3; }")];
    let args = ["--no-entry", "a.rcgu.o", "b.o", "lib.a"];
    let after = format!("int f(void); {VAL} {{ return f(); }}");
    edit(&others, &["rcs lib.a first.o second.o"], &args, &format!("{VAL} {{ return 8; }}"), &after);
}

/// Without atomics, thread-locals become plain data and the unit disallows
/// shared memory, as rustc's do: a full link's check of that still passes.
#[test]
fn units_that_disallow_a_feature_nothing_uses_are_re_placed() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let local = "_Thread_local int t = 3; int *p(void) { return &t; }";
    let returns = |value: &str| format!("{local} {VAL} {{ return {value}; }}");
    let args = ["--no-entry", "a.rcgu.o"];
    // (A new function, or the edit would be patched where the unit lies.)
    let more = "__attribute__((noinline)) int more(void) { return t * 5; }";
    let after = format!("{local} {more} {VAL} {{ return more() + *p(); }}");
    assert!(edit(&[], &[], &args, &returns("*p()"), &after));
    assert!(edit(&[], &[], &args, &format!("{VAL} {{ return 1; }}"), &returns("*p() + 2")));
    // One the edit loads from an archive may disallow it too.
    let member = [("m", "_Thread_local int t = 4; int *q(void) { return &t; } int N(void) { return *q(); }")];
    assert!(calls_n(&member, &["rcs lib.a m.o"], &["lib.a"]));
}

/// A full link refuses a feature that one input uses and another disallows,
/// whichever of them the edit adds.
#[test]
fn an_edit_may_use_a_feature_another_input_disallows() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let policy = |prefix: char| {
        format!(
            ".globl b\n.type b,@function\nb:\n.functype b () -> (i32)\ni32.const 4\nend_function\n\
             .section .custom_section.target_features,\"\",@\n.int8 1\n.int8 {}\n.int8 7\n.ascii \"simd128\"\n",
            prefix as u32
        )
    };
    let plain = format!("int b(void); {VAL} {{ return b(); }}");
    let simd = format!("__attribute__((target(\"simd128\"))) {plain}");
    let disallows = policy('-');
    for args in [&["--no-entry", "a.rcgu.o", "b.o"][..], &["--no-entry", "--no-check-features", "a.rcgu.o", "b.o"]] {
        edit(&[("b", &disallows)], &[], args, &plain, &simd);
    }
    // The edited unit is the one that disallows it.
    let unit = |prefix, n: u32| policy(prefix).replace("const 4", &format!("const {n}"));
    let user = format!("__attribute__((target(\"simd128\"))) {plain}");
    let (uses, disallows) = (unit('+', 4), unit('-', 5));
    edit(&[("c", &user)], &[], &["--no-entry", "a.rcgu.o", "c.o"], &uses, &disallows);
}

/// rustc's std embeds bitcode, which no image keeps: members that have it
/// share no section whose order or contents an edit could change.
#[test]
fn members_with_embedded_bitcode_are_re_placed() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let embed = "__asm__(\".section .custom_section..llvmbc,\\\"\\\",@\\n.int8 1\\n\
        .section .custom_section..llvmcmd,\\\"\\\",@\\n.int8 2\\n\");";
    let first = format!("{embed} int m(void) {{ return 3; }}");
    let second = format!("{embed} int f(void) {{ return 4; }}");
    let third = format!("{embed} int N(void) {{ return 5; }}");
    let others = [("first", first.as_str()), ("second", &second), ("third", &third)];
    let archive = ["rcs lib.a first.o second.o third.o"];
    let args = ["--no-entry", "a.rcgu.o", "lib.a"];
    let calls = |sum: &str| format!("int m(void), f(void), N(void); {VAL} {{ return {sum}; }}");
    // Another order of requests, and a member the link did not have.
    assert!(edit(&others, &archive, &args, &calls("m() + 2 * f()"), &calls("f() + 3 * m()")));
    assert!(edit(&others, &archive, &args, &calls("m() + f()"), &calls("m() + f() + N()")));
}

/// `--no-gc-sections` keeps all of a member an edit loads, with the imports
/// its unused functions need.
#[test]
fn a_loaded_member_keeps_its_imports_without_collection() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let imports = |path: &Path| {
        let script = "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
            console.log(WebAssembly.Module.imports(m).map(i => i.module + '.' + i.name).sort().join())";
        let out = Command::new("node").args(["-e", script]).arg(path).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    for (flag, kept, placed) in [("--no-gc-sections", "env.host\n", false), ("--gc-sections", "\n", true)] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        std::fs::create_dir(dir.join("scratch")).unwrap();
        compile(dir, "m", "int host(void); int g = 4; int f(void) { return host(); }");
        assert!(Command::new("llvm-ar").current_dir(dir).args(["rcs", "lib.a", "m.o"]).status().unwrap().success());
        let args = ["--no-entry", "--allow-undefined", flag, "a.rcgu.o", "lib.a"];
        let mut log = String::new();
        for unit in [format!("{VAL} {{ return 1; }}"), format!("extern int g; {VAL} {{ return g; }}")] {
            compile(dir, "a.rcgu", &unit);
            let relink = link(dir, "out.wasm", &args);
            log = String::from_utf8_lossy(&relink.stderr).into_owned();
            assert!(relink.status.success() && link(dir, "scratch/out.wasm", &args).status.success(), "{log}");
        }
        assert_eq!(imports(&dir.join("scratch/out.wasm")), kept);
        assert_eq!(imports(&dir.join("out.wasm")), kept, "{log}");
        assert_eq!(log.contains("replace-link"), placed, "{log}");
    }
}

/// A member the edit no longer requests takes the features and producers
/// only it has away from the module's sections, even after an edit took
/// them from a unit.
#[test]
fn a_member_takes_its_features_and_producers_away() {
    if !tools() || Command::new("llvm-objcopy").arg("--version").output().is_err() {
        eprintln!("skipping: needs clang, node, llvm-ar and llvm-objcopy");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let features = [("", "plain"), ("__attribute__((target(\"simd128\"))) ", "simd")];
    let dead = "int N(void); int unused(void) { return N(); } ";
    let calls = [("int N(void); ", "N()", "calls"), (dead, "5", "dead"), ("", "5", "alone")];
    for (target, features) in features {
        compile(dir, &format!("m-{features}"), &format!("{target}int N(void) {{ return 5; }}"));
        for (declares, value, calls) in calls {
            let stem = format!("{calls}-{features}");
            compile(dir, &stem, &format!("{declares}{target}{VAL} {{ return {value}; }}"));
            let mut strip = Command::new("llvm-objcopy");
            strip.current_dir(dir).args([
                "--remove-section=producers",
                &format!("{stem}.o"),
                &format!("{stem}-none.o"),
            ]);
            assert!(strip.status().unwrap().success());
        }
    }
    let archive = |member: &str| {
        std::fs::copy(dir.join(format!("{member}.o")), dir.join("m.o")).unwrap();
        let _ = std::fs::remove_file(dir.join("lib.a"));
        assert!(Command::new("llvm-ar").current_dir(dir).args(["rcs", "lib.a", "m.o"]).status().unwrap().success());
    };
    std::fs::create_dir(dir.join("scratch")).unwrap();
    // Each: the member, the unit of each link, and whether the last link's
    // edit can be re-placed.
    for (member, units, placed) in [
        ("m-simd", &["calls-plain", "alone-plain"][..], false),
        ("m-simd", &["calls-simd", "calls-plain", "alone-plain"], false),
        // The member goes first, and then the unit's own use.
        ("m-simd", &["calls-simd", "alone-simd", "alone-plain"], false),
        // Dead code selects the member too, though it keeps none of it.
        ("m-simd", &["dead-plain", "alone-plain"], false),
        ("m-simd", &["dead-simd", "alone-simd"], true),
        ("m-simd", &["calls-simd", "alone-simd"], true),
        ("m-plain", &["calls-plain-none", "alone-plain-none"], false),
        ("m-plain", &["calls-plain", "calls-plain-none", "alone-plain-none"], false),
        ("m-plain", &["calls-plain", "alone-plain"], true),
    ] {
        archive(member);
        let _ = std::fs::remove_file(dir.join("out.wasm"));
        let mut log = String::new();
        for unit in units {
            std::fs::copy(dir.join(format!("{unit}.o")), dir.join("a.rcgu.o")).unwrap();
            let args = ["--no-entry", "a.rcgu.o", "lib.a"];
            let relink = link(dir, "out.wasm", &args);
            log = String::from_utf8_lossy(&relink.stderr).into_owned();
            assert!(relink.status.success() && link(dir, "scratch/out.wasm", &args).status.success(), "{log}");
            for section in ["target_features", "producers"] {
                let has = |path: &str| custom_section(&std::fs::read(dir.join(path)).unwrap(), section);
                assert_eq!(has("out.wasm"), has("scratch/out.wasm"), "{member} {units:?} {unit} {section}: {log}");
            }
        }
        assert_eq!(log.contains("replace-link"), placed, "{member} {units:?}: {log}");
    }
}

/// Two members use a feature that no unit does, and leave one after the
/// other: the first, already gone, does not keep the feature for the second.
#[test]
fn members_that_leave_in_turn_take_their_shared_feature_away() {
    if !tools() {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    std::fs::create_dir(dir.join("scratch")).unwrap();
    for (stem, name) in [("m", "M"), ("n", "N")] {
        compile(dir, stem, &format!("__attribute__((target(\"simd128\"))) int {name}(void) {{ return 5; }}"));
    }
    assert!(Command::new("llvm-ar").current_dir(dir).args(["rcs", "lib.a", "m.o", "n.o"]).status().unwrap().success());
    let args = ["--no-entry", "a.rcgu.o", "lib.a"];
    for (value, placed) in [("M() + N()", false), ("N()", true), ("5", false)] {
        compile(dir, "a.rcgu", &format!("int M(void), N(void); {VAL} {{ return {value}; }}"));
        let relink = link(dir, "out.wasm", &args);
        let log = String::from_utf8_lossy(&relink.stderr);
        assert!(relink.status.success() && link(dir, "scratch/out.wasm", &args).status.success(), "{log}");
        let has = |path: &str| custom_section(&std::fs::read(dir.join(path)).unwrap(), "target_features");
        assert_eq!(has("out.wasm"), has("scratch/out.wasm"), "{value}: {log}");
        assert_eq!(log.contains("replace-link"), placed, "{value}: {log}");
    }
}

/// An edit can rebuild a member of an rlib and drop the last request for it
/// at once: its exports and custom sections go with it.
#[test]
fn a_rebuilt_member_an_edit_stops_requesting_leaves() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let exports = |n: u32| format!("__attribute__((export_name(\"mm\"))) int mm(void) {{ return {n}; }}");
    let custom = |n: u32| {
        format!(
            "__asm__(\".section .custom_section.foo,\\\"\\\",@\\n.ascii \\\"abc\\\"\\n.text\\n\"); int other(void) {{ return {n}; }}"
        )
    };
    let plain = |n: u32| format!("int other(void) {{ return {n}; }}");
    let builds: [(&dyn Fn(u32) -> String, bool); 3] = [(&exports, false), (&custom, false), (&plain, true)];
    // Whether `a` requests the member from dead code or live, itself or
    // through a member that leaves with it.
    let units = [
        format!("int N(void); int unused(void) {{ return N(); }} {VAL} {{ return 1; }}"),
        format!("int N(void); {VAL} {{ return N(); }}"),
    ];
    for (part, placed) in builds {
        for before in &units {
            // The rebuild may also drop the name that was requested.
            for (chained, renamed) in [(false, false), (true, false), (false, true)] {
                let temp = tempfile::tempdir().unwrap();
                let dir = temp.path();
                std::fs::create_dir(dir.join("scratch")).unwrap();
                let args = ["--no-entry", "a.rcgu.o", "lib.rlib"];
                let mut log = String::new();
                for (n, unit) in [(1, before.clone()), (2, format!("{VAL} {{ return 5; }}"))] {
                    compile(dir, "a.rcgu", &unit);
                    let name = if chained {
                        "M"
                    } else if renamed && n == 2 {
                        "P"
                    } else {
                        "N"
                    };
                    compile(dir, "m.rcgu", &format!("{} int {name}(void) {{ return 7; }}", part(n)));
                    compile(
                        dir,
                        "n.rcgu",
                        if chained { "int M(void); int N(void) { return M(); }" } else { "int L(void) { return 7; }" },
                    );
                    let _ = std::fs::remove_file(dir.join("lib.rlib"));
                    let words = ["rcs", "lib.rlib", "m.rcgu.o", "n.rcgu.o"];
                    assert!(Command::new("llvm-ar").current_dir(dir).args(words).status().unwrap().success());
                    let relink = link(dir, "out.wasm", &args);
                    log = String::from_utf8_lossy(&relink.stderr).into_owned();
                    assert!(relink.status.success() && link(dir, "scratch/out.wasm", &args).status.success(), "{log}");
                    let (out, scratch) = (dir.join("out.wasm"), dir.join("scratch/out.wasm"));
                    assert_eq!(run(&out), run(&scratch), "{before} {chained} {renamed}: {log}");
                    let foo = |path: &Path| custom_section(&std::fs::read(path).unwrap(), "foo");
                    assert_eq!(foo(&out), foo(&scratch), "{before} {chained} {renamed}: {log}");
                }
                assert_eq!(log.contains("replace-link"), placed, "{before} {chained} {renamed}: {log}");
            }
        }
    }
}

/// A name only dead code requests selects the member that defines it. A
/// rebuild of the member that drops the name leaves the member out, and its
/// exports and features with it, whether or not the dead code's unit changes.
#[test]
fn a_rebuilt_member_that_loses_a_name_dead_code_requests_leaves() {
    if !tools() {
        return;
    }
    let parts =
        ["__attribute__((export_name(\"mm\"))) int mm(void) { return 1; }", "__attribute__((target(\"simd128\")))"];
    for part in parts {
        for value in [1, 2] {
            let temp = tempfile::tempdir().unwrap();
            let dir = temp.path();
            std::fs::create_dir(dir.join("scratch")).unwrap();
            let args = ["--no-entry", "a.rcgu.o", "lib.rlib"];
            for (value, name) in [(1, "N"), (value, "P")] {
                let unused = "int N(void); int unused(void) { return N(); }";
                compile(dir, "a.rcgu", &format!("{unused} {VAL} {{ return {value}; }}"));
                compile(dir, "m.rcgu", &format!("{part} int {name}(void) {{ return 7; }}"));
                let _ = std::fs::remove_file(dir.join("lib.rlib"));
                let words = ["rcs", "lib.rlib", "m.rcgu.o"];
                assert!(Command::new("llvm-ar").current_dir(dir).args(words).status().unwrap().success());
                let relink = link(dir, "out.wasm", &args);
                let log = String::from_utf8_lossy(&relink.stderr).into_owned();
                assert!(relink.status.success() && link(dir, "scratch/out.wasm", &args).status.success(), "{log}");
                let (out, scratch) = (dir.join("out.wasm"), dir.join("scratch/out.wasm"));
                assert_eq!(run(&out), run(&scratch), "{part} {name}: {log}");
                let features = |path: &Path| custom_section(&std::fs::read(path).unwrap(), "target_features");
                assert_eq!(features(&out), features(&scratch), "{part} {name}: {log}");
            }
        }
    }
}

/// The first data segment a patch writes into a module of 64-bit addresses
/// has an `i64.const` offset: an `i32.const` there makes the module invalid.
#[test]
fn the_first_data_of_a_64_bit_memory_has_a_64_bit_offset() {
    if !tools() {
        return;
    }
    for (machine, constant) in [("wasm32", 0x41), ("wasm64", 0x42)] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        let mut log = String::new();
        for (stem, source) in [
            ("a.rcgu", format!("{VAL} {{ return 1; }}")),
            ("b.rcgu", "int d = 8;".to_owned()),
            ("b.rcgu", "int d = 8; int e = 9;".to_owned()),
        ] {
            std::fs::write(dir.join("unit.c"), source).unwrap();
            let mut clang = Command::new("clang");
            clang.current_dir(dir).args(["-target", machine, "-O1", "-ffunction-sections", "-fdata-sections", "-c"]);
            assert!(clang.args(["unit.c", "-o", &format!("{stem}.o")]).status().unwrap().success());
            if stem == "b.rcgu" {
                let relink = link(dir, "out.wasm", &["-m", machine, "--no-entry", "a.rcgu.o", "b.rcgu.o"]);
                log = String::from_utf8_lossy(&relink.stderr).into_owned();
                assert!(relink.status.success(), "{log}");
            }
        }
        assert!(log.contains("replace-link"), "{machine}: {log}");
        let parts = bald_test_support_wasm_objects::parts(&dir.join("out.wasm"));
        let (_, data) = parts.iter().find(|&&(id, _)| id == 11).unwrap();
        // The padded count, the segment's flags, and its offset.
        assert_eq!(data[5..7], [0, constant], "{machine}: {log}");
    }
}

/// The contents of the custom section `name`.
fn custom_section(module: &[u8], name: &str) -> Option<Vec<u8>> {
    let leb = |at: &mut usize| {
        let (mut value, mut shift) = (0, 0);
        loop {
            let byte = module[*at];
            *at += 1;
            value |= usize::from(byte & 127) << shift;
            shift += 7;
            if byte < 128 {
                return value;
            }
        }
    };
    let mut at = 8;
    while at < module.len() {
        let id = module[at];
        at += 1;
        let size = leb(&mut at);
        let end = at + size;
        if id == 0 {
            let len = leb(&mut at);
            if &module[at..at + len] == name.as_bytes() {
                return Some(module[at + len..end].to_vec());
            }
        }
        at = end;
    }
    None
}

/// A full link refuses a mergeable string without a null, so a re-placing
/// patch must not write one.
#[test]
fn unterminated_strings_are_refused_in_relinks() {
    if !tools() {
        return;
    }
    let source = |bytes: &str| {
        format!(
            ".section .text.val,\"\",@\n.export_name val, val\n.globl val\n.type val,@function\nval:\n\
             .functype val () -> (i32)\ni32.const 0\ni32.load8_u s\nend_function\n\
             .section .rodata.s,\"S\",@\ns:\n{bytes}.size s, 3\n"
        )
    };
    let (before, after) = (source(".asciz \"ab\"\n"), source(".ascii \"cde\"\n"));
    assert!(!edit(&[], &[], &["--no-entry", "a.rcgu.o"], &before, &after));
    // The same in an archive member the edit loads.
    let member = after.replace("export_name val, val", "globl val").replace("val", "get");
    let member = [("member", member.as_str()), ("start", "int start(void) { return 1; }")];
    let args = ["--no-entry", "a.rcgu.o", "start.o", "lib.a"];
    let (before, after) = (format!("{VAL} {{ return 1; }}"), format!("int get(void);\n{VAL} {{ return get(); }}"));
    assert!(!edit(&member, &["rcs lib.a member.o"], &args, &before, &after));
}

/// `--export` accepts a name the inputs only refer to, but not one they have
/// never heard of: dropping the last reference is an error in a full link.
#[test]
fn exports_of_names_nothing_mentions_are_refused_in_relinks() {
    if !tools() {
        return;
    }
    let refers = format!("extern int gone(void) __attribute__((weak));\n{VAL} {{ return gone ? gone() : 7; }}");
    let drops = format!("{VAL} {{ return 7; }}");
    let args = ["--no-entry", "--export=gone", "a.rcgu.o"];
    assert!(!edit(&[], &[], &args, &refers, &drops));
}

/// An absolute symbol's address is its value. A re-placing patch added the
/// address of its object's first data segment, which the symbol's unused
/// index names; an object without data panicked while the link recorded it.
#[test]
fn absolute_symbols_keep_their_values() {
    if !tools() {
        return;
    }
    // `fixed` at 0x1000, after `v` in `.data.v` or alone; LLVM's assembler
    // makes no absolute symbols.
    let absolute = b"\x01\x80\x04\x05fixed\0\x80\x20\0";
    let with_data = [
        &b"\0asm\x01\0\0\0\x02\x18\x01\x03env\x0f__linear_memory\x02\0\0"[..],
        b"\x0b\x0a\x01\0\x41\0\x0b\x04\x01\x02\x03\x04\0\x2d\x07linking\x02",
        b"\x05\x0b\x01\x07.data.v\x02\0\x08\x15\x02\x01\0\x01v\0\0\x04",
        absolute,
    ];
    let alone = [&b"\0asm\x01\0\0\0\0\x19\x07linking\x02\x08\x0e\x01"[..], absolute];
    let source = |value: &str| format!("extern char fixed[];\n{VAL} {{ return {value}; }}");
    for object in [with_data.concat(), alone.concat()] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        std::fs::write(dir.join("fixed.o"), object).unwrap();
        for value in ["5", "(int)fixed + 1", "(int)fixed"] {
            compile(dir, "a.rcgu", &source(value));
            let out = link(dir, "out.wasm", &["--no-entry", "a.rcgu.o", "fixed.o"]);
            assert!(out.status.success(), "{value}: {}", String::from_utf8_lossy(&out.stderr));
            let expected = value.replace("(int)fixed + 1", "4097").replace("(int)fixed", "4096");
            assert_eq!(run(&dir.join("out.wasm")).trim(), format!("val={expected}"));
        }
    }
}

/// The first function taken by address gives the image its table, which
/// the patch made without the export, import or room to grow asked for.
#[test]
fn a_first_table_is_the_one_the_options_describe() {
    if !tools() {
        return;
    }
    // (Assembly: clang's own objects may import the table regardless.)
    let source = |pointer: &str| {
        format!(
            ".globl three\n.type three,@function\n.section .text.three,\"\",@\nthree:\n.functype three () -> (i32)\n\
             i32.const 3\nend_function\n.globl val\n.type val,@function\n.section .text.val,\"\",@\nval:\n\
             .functype val () -> (i32)\ni32.const 0\ni32.load f\nend_function\n.export_name val, val\n\
             .globl f\n.type f,@object\n.section .data.f,\"\",@\n.p2align 2\nf:\n.int32 {pointer}\n.size f, 4\n"
        )
    };
    for (option, patches) in [("--stack-first", true), ("--export-all", false), ("--growable-table", false)] {
        let args = ["--no-entry", "a.rcgu.o", option];
        assert_eq!(edit(&[], &[], &args, &source("0"), &source("three")), patches, "{option}");
    }
}

/// The initializer of a C++ template's static member is in the COMDAT with
/// it, but for a unit whose compiler found the value a constant. When an edit
/// takes such a unit's copy, which the link kept, an object that changes with
/// it brings its initializer, be it on the command line or in a library.
#[test]
fn a_comdat_copy_left_by_another_edited_object_runs_its_initializer() {
    if !tools() {
        eprintln!("skipping: needs clang, node and llvm-ar");
        return;
    }
    let holder = "inline int seed(int x) { static volatile int k = 1; return x * k; }\n\
                  template <class T> struct S { static int v; };\ntemplate <class T> int S<T>::v = ";
    let first = |copy: bool| match copy {
        true => format!("{holder}7;\nextern \"C\" __attribute__((export_name(\"a\"))) int a() {{ return S<int>::v; }}"),
        false => "inline int none() { return 3; }\n\
                  extern \"C\" __attribute__((export_name(\"a\"))) int a() { return none(); }"
            .to_owned(),
    };
    let second = |add: &str| format!("{holder}seed(7);\nextern \"C\" int b() {{ return S<int>::v{add}; }}");
    let user = "int b(void); __attribute__((export_name(\"c\"))) int c(void) { return b(); }";
    for library in [false, true] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        std::fs::create_dir(dir.join("scratch")).unwrap();
        compile(dir, "c", user);
        let last = if library { "libb.a" } else { "b.o" };
        let args = ["--no-entry", "--export=__wasm_call_ctors", "c.o", "a.o", last];
        for (copy, add) in [(true, ""), (false, " * 2 + seed(5)")] {
            compile(dir, "a", &first(copy));
            compile(dir, "b", &second(add));
            let _ = std::fs::remove_file(dir.join("libb.a"));
            let status = Command::new("llvm-ar").current_dir(dir).args(["rcs", "libb.a", "b.o"]).status().unwrap();
            assert!(status.success());
            let relink = link(dir, "out.wasm", &args);
            let scratch = link(dir, "scratch/out.wasm", &args);
            let log = String::from_utf8_lossy(&relink.stderr).into_owned();
            assert!(relink.status.success() && scratch.status.success(), "{log}");
            let run = |image: &str| {
                let script = "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
                    const e = new WebAssembly.Instance(m, {}).exports; e.__wasm_call_ctors();\
                    console.log(e.a() + ' ' + e.c())";
                let out = Command::new("node").args(["-e", script]).arg(dir.join(image)).output().unwrap();
                assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
                String::from_utf8(out.stdout).unwrap()
            };
            assert_eq!(run("scratch/out.wasm"), if copy { "7 7\n" } else { "3 19\n" });
            assert_eq!(run("out.wasm"), run("scratch/out.wasm"), "library: {library}: {log}");
        }
    }
}

/// A first table starts at `--table-base`: the slots below it are not the
/// module's. A module for a dynamic loader starts with `dylink.0`, before
/// any section a patch makes, and tells the loader of the table and of the
/// alignment its data needs.
#[test]
fn a_patch_describes_its_table_and_data_as_a_full_link_does() {
    if !tools() {
        return;
    }
    let source = |pointer: &str, align: u32| {
        format!(
            ".globl three\n.type three,@function\n.section .text.three,\"\",@\nthree:\n.functype three () -> (i32)\n\
             i32.const 3\nend_function\n.globl val\n.type val,@function\n.section .text.val,\"\",@\nval:\n\
             .functype val () -> (i32)\ni32.const 0\ni32.load f\nend_function\n.export_name val, val\n\
             .globl f\n.type f,@object\n.section .data.f,\"\",@\n.p2align 2\nf:\n.int32 {pointer}\n.size f, 4\n\
             .globl more\n.export_name more, more\n.type more,@function\n.section .text.more,\"\",@\nmore:\n\
             .functype more () -> (i32)\ni32.const 0\ni32.load g{align}\ni32.const {align}\ni32.add\nend_function\n\
             .type g{align},@object\n.section .data.g{align},\"\",@\n.p2align {align}\ng{align}:\n.int32 9\n\
             .size g{align}, 4\n"
        )
    };
    let dynamic = "--unresolved-symbols=import-dynamic";
    for options in [&["--table-base=5"][..], &["--table-base=100"], &[dynamic], &[dynamic, "--table-base=5"]] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        std::fs::create_dir(dir.join("scratch")).unwrap();
        let args = [&["--no-entry", "a.rcgu.o"], options].concat();
        for (pointer, align) in [("0", 2), ("three", 2), ("three", 6)] {
            compile(dir, "a.rcgu", &source(pointer, align));
            let relink = link(dir, "out.wasm", &args);
            let scratch = link(dir, "scratch/out.wasm", &args);
            let log = String::from_utf8_lossy(&relink.stderr).into_owned();
            assert!(relink.status.success() && scratch.status.success(), "{log}");
            assert_eq!(pointer != "0", log.contains("replace-link:"), "{options:?} {pointer} {align}: {log}");
            let section = |name: &str, id: u8| {
                let parts = bald_test_support_wasm_objects::parts(&dir.join(name));
                parts.into_iter().find(|part| part.0 == id).map(|part| part.1)
            };
            let (out, full) = ("out.wasm", "scratch/out.wasm");
            assert_eq!(section(out, 4), section(full, 4), "{options:?} {pointer}: tables");
            // (The function's index may differ.)
            let base = |name: &str| section(name, 9).map(|elements| elements[..elements.len() - 1].to_vec());
            assert_eq!(base(out), base(full), "{options:?} {pointer}: elements");
            let dylink = |name: &str| custom_section(&std::fs::read(dir.join(name)).unwrap(), "dylink.0");
            assert_eq!(dylink(out), dylink(full), "{options:?} {pointer} {align}: dylink.0");
            assert_eq!(run(&dir.join(out)), run(&dir.join(full)), "{options:?} {pointer} {align}");
        }
    }
}
