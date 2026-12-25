use crate::harness::{BALD, LLD, W, execute, p, read, tool, tool_in, width, yaml_values};
use bald_test_support_wasm_objects::{execute_modules, node_runs_wasm64};
use bald_test_support_wasm_reader::sections;
use serde_json::json;
use std::path::PathBuf;
use std::process::Command;

/// The data segment offsets, section bodies and DWARF variable addresses of
/// the object `path`.
fn placement(path: &str) -> (Vec<String>, Vec<String>, Vec<String>) {
    let yaml = tool("obj2yaml", &[path]).stdout;
    let data = &yaml[yaml.find("Type:            DATA").unwrap()..yaml.find("Name:            linking").unwrap()];
    let offsets =
        yaml_values(data, "Value").into_iter().filter(|v| v.chars().all(|c| c.is_ascii_digit())).map(String::from);
    let bodies = yaml_values(&yaml, "Body").into_iter().map(String::from);
    let dwarf = tool("llvm-dwarfdump", &["--debug-info", path]).stdout;
    let locations = dwarf
        .lines()
        .filter_map(|line| line.split_once("DW_AT_location").map(|(_, rest)| rest.trim_start()))
        .filter_map(|rest| rest.strip_prefix("(DW_OP_addr 0x")?.split_once(')').map(|(hex, _)| hex))
        .filter(|hex| !hex.is_empty() && hex.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()))
        .map(|hex| format!("DW_OP_addr 0x{hex}"));
    (offsets.collect(), bodies.collect(), locations.collect())
}

/// wasm-ld -r still lays out its data segments in memory: the segment
/// offsets, the addresses that code, data and DWARF hold, and so the data
/// symbol addresses that llvm-dwarfdump and llvm-nm show, all agree.
/// Relinking either output with either linker gives the same program.
#[test]
fn partial_places_data_segments_like_wasm_ld() {
    let Some(w) = W::with(&["obj2yaml", "llvm-dwarfdump"]) else { return };
    let a = w.obj(
        "place_a",
        "const char *msg = \"hi\"; int pad[5] = {1}; int counter = 7;\
         int *where = &pad[3]; int get(void){ return counter + pad[0] + msg[1] + (where - pad); }",
        &["-g"],
    );
    let b = w.obj(
        "place_b",
        "int other[3] = {4, 5, 6}; int zeros[8];\
         int get(void); int result(void){ return get() * 100 + other[2] + zeros[7]; }",
        &["-g"],
    );
    let partials = [BALD, LLD].map(|linker| w.partial(&[&a, &b], &[], linker));
    let expected = placement(p(&partials[1]));
    let mut unique = expected.0.clone();
    unique.sort();
    unique.dedup();
    assert_eq!(unique.len(), expected.0.len(), "{expected:?}");
    assert_eq!(placement(p(&partials[0])), expected);
    for partial in &partials {
        for linker in [BALD, LLD] {
            let out = w.link(&[partial], &["--export=result"], linker);
            assert_eq!(execute(&out, "e.result()"), json!(11606), "{} {linker:?}", partial.display());
        }
    }
}

fn dwarf_verifies(path: &str) -> bool {
    tool_in(Command::new("llvm-dwarfdump"), &["--verify", path], None).stdout.contains("No errors.")
}

/// Like wasm-ld -r, one output section per custom-section name, with
/// section-relative offsets rebased into it.
#[test]
fn partial_concatenates_debug_sections() {
    let Some(w) = W::with(&["llvm-dwarfdump"]) else { return };
    let a = w.obj("dwarf_a", "int helper(int x){ int y = x + 1; return y; }", &["-g"]);
    let b = w.obj("dwarf_b", "int helper(int); int result(void){ return helper(41); }", &["-g"]);
    for linker in [BALD, LLD] {
        let partial = w.partial(&[&a, &b], &[], linker);
        let data = read(&partial);
        let names: Vec<String> =
            sections(&data).into_iter().filter(|(id, _, _)| *id == 0).map(|(_, name, _)| name).collect();
        for name in [".debug_info", "reloc..debug_info"] {
            assert_eq!(names.iter().filter(|n| *n == name).count(), 1, "{linker:?} {names:?}");
        }
        assert!(dwarf_verifies(p(&partial)), "{linker:?}");
        let units = tool("llvm-dwarfdump", &["--debug-info", p(&partial)]).stdout;
        assert_eq!(units.matches("DW_TAG_compile_unit").count(), 2, "{linker:?}");
        assert!(units.contains("\"result\""));
        let out = w.link(&[&partial], &["--export=result"], linker);
        assert_eq!(execute(&out, "e.result()"), json!(42));
        assert!(dwarf_verifies(p(&out)), "{linker:?}");
    }
}

#[test]
fn partial_link_chains_and_late_resolution() {
    let Some(w) = W::new() else { return };
    let caller =
        w.obj("caller", "extern int helper(int); extern int data; int result(void) { return helper(data); }", &["-g"]);
    let helper = w.obj("helper", "int helper(int n) { return n*2; }", &["-g"]);
    let data = w.obj("data", "int data = 21;", &["-g"]);
    for first in [BALD, LLD] {
        let one = w.partial(&[&caller], &[], first);
        let missing = w.fail(BALD, &["--no-entry", "--export=result", p(&one), "-o", p(&w.path("bad.wasm"))]);
        assert!(missing.stderr.contains("undefined symbol"), "{}", missing.stderr);
        for second in [BALD, LLD] {
            let two = w.partial(&[&one, &helper], &[], second);
            w.compare(&[&two, &data], &["--export=result"], "e.result()", json!(42));
        }
    }
}

#[test]
fn partial_comdat_constructors_and_function_pointers() {
    let Some(w) = W::new() else { return };
    let objects: Vec<PathBuf> = [
        ("a", "extern \"C\" int a(){return twice(10);}"),
        ("b", "extern \"C\" int b(){return twice(11);}"),
        ("c", "extern \"C\" int c(){return twice(21);}"),
    ]
    .iter()
    .map(|(name, source)| {
        let source = format!("template<class T> __attribute__((noinline)) T twice(T x){{return x*2;}} {source}");
        w.compile_with("clang", &format!("{name}.cc"), &source, &["--target=wasm32", "-O1", "-g"])
    })
    .collect();
    let entry = w.obj(
        "entry",
        "extern int a(void), b(void), c(void);
         int (*volatile ptr)(void) = a;
         volatile int initialized;
         __attribute__((constructor)) void init(void) { initialized=ptr()+b(); }
         int result(void) { return initialized+c(); }",
        &["-g"],
    );
    for producer in [BALD, LLD] {
        let combined = w.partial(&[&objects[0], &objects[1], &entry], &[], producer);
        w.compare(&[&combined, &objects[2]], &["--export=result"], "e.result()", json!(84));
    }
}

#[test]
fn partial_pic_weak_and_strong_override() {
    let Some(w) = W::new() else { return };
    let weak = w.cc("weak", "__attribute__((weak)) int helper(void) { return 1; }");
    let caller = w.pic(
        "caller",
        "extern int helper(void); extern int data;
         extern int absent(void) __attribute__((weak));
         int result(void) { return absent ? 0 : helper()+data; }",
    );
    let strong = w.cc("strong", "int helper(void) { return 21; } int data=21;");
    for producer in [BALD, LLD] {
        let combined = w.partial(&[&caller, &weak], &[], producer);
        w.compare(&[&combined, &strong], &["--export=result"], "e.result()", json!(42));
    }
}

#[test]
fn partial_archive_selection_and_forced_symbol() {
    let Some(w) = W::new() else { return };
    let caller = w.cc("caller", "extern int helper(void); int result(void){return helper();}");
    let helper = w.cc("helper", "int helper(void){return 42;}");
    let unused = w.cc("unused", "int force_me(void){return 9;} int should_stay_lazy(void){return 3;}");
    let archive = w.archive("library.a", &[&helper, &unused]);
    let combined = w.partial(&[&caller, &archive], &[], BALD);
    // Adding a definition of the unused member's symbol must not conflict.
    let duplicate = w.cc("duplicate", "int should_stay_lazy(void){return 4;}");
    w.compare(&[&combined, &duplicate], &["--export=result"], "e.result()", json!(42));
    for linker in [BALD, LLD] {
        let rejected =
            w.fail(linker, &["-r", "-u", "force_me", p(&caller), p(&archive), "-o", p(&w.path("invalid.o"))]);
        assert!(rejected.stderr.contains("--undefined may not be used together"), "{linker:?}: {}", rejected.stderr);
    }
    let forced =
        w.partial(&[p(&caller), "--whole-archive", p(&archive), "--no-whole-archive"], &["--export=force_me"], BALD);
    w.compare(&[&forced], &["--export=result", "--export=force_me"], "[e.result(),e.force_me()]", json!([42, 9]));
}

#[test]
fn partial_full_thin_lto() {
    let Some(w) = W::new() else { return };
    for mode in ["-flto", "-flto=thin"] {
        let caller = w.obj("caller", "extern int helper(int); int result(void){return helper(21);}", &[mode]);
        let helper = w.obj("helper", "int helper(int n){return n*2;}", &[mode]);
        let combined = w.partial(&[&caller, &helper], &[], BALD);
        w.compare(&[&combined], &["--export=result"], "e.result()", json!(42));
    }
}

#[test]
fn partial_memory64_and_shared_tls() {
    let Some(w) = W::new() else { return };
    for target in ["wasm32", "wasm64"] {
        if target == "wasm64" && !node_runs_wasm64() {
            continue;
        }
        let obj = w.obj(
            "tls",
            "_Thread_local volatile long value = 42;
             _Thread_local volatile long zero;
             long result(void){return value+zero;}
             void set(long n){value=n;zero=1;}
             extern void __wasm_init_tls(void *);
             void reset(void *p){__wasm_init_tls(p);}",
            &[&format!("--target={target}"), "-matomics", "-mbulk-memory"],
        );
        let n = if target == "wasm64" { "n" } else { "" };
        for producer in [BALD, LLD] {
            let combined = w.partial(&[&obj], &["-m", target], producer);
            w.compare(
                &[&combined],
                &[
                    "-m",
                    target,
                    "--shared-memory",
                    "--max-memory=262144",
                    "--export=result",
                    "--export=set",
                    "--export=reset",
                ],
                &format!("Number((e.set(9{n}),e.reset(80000{n}),e.result()))"),
                json!(42),
            );
        }
    }
}

#[test]
fn partial_export_names_and_strip_debug() {
    let Some(w) = W::new() else { return };
    let obj = w.obj("alias", "__attribute__((export_name(\"answer\"))) int implementation(void){return 42;}", &["-g"]);
    for flags in [&[][..], &["--strip-debug"], &["--strip-all"]] {
        let combined = w.partial(&[&obj], flags, BALD);
        w.compare(&[&combined], &[], "e.answer()", json!(42));
    }
}

#[test]
fn partial_ignores_final_memory_layout_options() {
    let Some(w) = W::new() else { return };
    let lld_help = w.run_ok(LLD, &["--help"]).stdout;
    for wide in crate::harness::widths() {
        let (link64, target64) = width(wide);
        let obj = w.obj("partial_layout", "int data=42; int result(void){return data;}", target64);
        let options = [
            "--import-table",
            "--import-memory",
            "--initial-memory=131072",
            "--max-memory=262144",
            "--stack-first",
            "--initial-heap=65536",
            "--page-size=1",
            "--table-base=5",
            "--no-growable-memory",
            "--global-base=0",
        ];
        let sets: Vec<Vec<&str>> =
            options.iter().map(|flag| vec![*flag]).chain([vec!["--page-size=1", "--import-memory"]]).collect();
        let mut outputs = Vec::new();
        for flags in &sets {
            for linker in [BALD, LLD] {
                if linker == LLD && flags.iter().any(|flag| !lld_help.contains(flag.split('=').next().unwrap())) {
                    continue;
                }
                let partial = w.partial(&[&obj], &[&flags[..], link64].concat(), linker);
                for consumer in [BALD, LLD] {
                    let name = format!("{}-{linker:?}-{consumer:?}.wasm", flags.join("_"));
                    outputs.push(w.link_named(
                        &[&partial],
                        &[&["--export=result"][..], link64].concat(),
                        consumer,
                        &name,
                    ));
                }
            }
        }
        for (out, result) in outputs.iter().zip(execute_modules(&outputs, "e.result()", "{}")) {
            assert_eq!(result, 42, "wide {wide} {out:?}");
        }
    }
}

#[test]
fn partial_retained_data_segment() {
    let Some(w) = W::new() else { return };
    let section = |kind: u8, payload: &[u8]| [&[kind, payload.len() as u8][..], payload].concat();
    let obj = w.path("retained.o");
    let output = [
        &b"\0asm\x01\0\0\0"[..],
        &section(2, &[&[1, 3][..], b"env", &[15], b"__linear_memory", &[2, 0, 0]].concat()),
        &section(11, &[1, 0, 0x41, 0, 0x0b, 4, 0x78, 0x56, 0x34, 0x12]),
        // Linking v2: no symbols; one aligned data segment with RETAIN (bit 2).
        &section(0, &[&[7][..], b"linking", &[2, 8, 1, 0, 5, 5, 1, 1], b"x", &[2, 4]].concat()),
    ]
    .concat();
    std::fs::write(&obj, output).unwrap();
    for inputs in [obj.clone(), w.partial(&[&obj], &[], BALD)] {
        let out = w.link(&[&inputs], &["--gc-sections", "--no-stack-first", "--global-base=1024"], BALD);
        assert_eq!(execute(&out, "new DataView(e.memory.buffer).getUint32(1024,true)"), json!(0x12345678));
    }
}

#[test]
fn partial_table_offsets_survive_a_new_base_in_the_final_link() {
    let Some(w) = W::with(&["obj2yaml"]) else { return };
    let object = w.obj(
        "slots",
        "static int f(void) { return 37; } int plain(void) { return 9; }\n\
         unsigned long slot(void) { return (unsigned long)&f; }",
        &["-fPIC", "-O2"],
    );
    for producer in [BALD, LLD] {
        let partial = w.partial(&[&object], &["--table-base=7"], producer);
        let yaml = tool("obj2yaml", &[p(&partial)]).stdout;
        let table = yaml.split("Field:           __indirect_function_table").nth(1).unwrap();
        assert_eq!(yaml_values(table, "Minimum")[0], "0x8");
        let elem = yaml.split("Type:            ELEM").nth(1).unwrap();
        assert_eq!(yaml_values(elem, "Value")[0], "7");
        for consumer in [BALD, LLD] {
            let out = w.link(&[&partial], &["--export=slot", "--export-table", "--table-base=13"], consumer);
            assert_eq!(execute(&out, "[e.slot(), e.__indirect_function_table.get(e.slot())()]"), json!([13, 37]));
        }
    }
}

/// A partial link keeps the features its inputs disallow: thread-locals
/// lowered to plain globals (no atomics) disallow shared memory, which a
/// final link of the partial object must refuse as a direct link does.
#[test]
fn partial_links_keep_disallowed_features() {
    let Some(t) = W::with(&["obj2yaml"]) else { return };
    let a =
        t.compile("tls_plain.c", "_Thread_local int t = 3; int gt(void) { return t; }", &["--target=wasm32", "-O1"]);
    let b = t.compile(
        "tls_user.c",
        "int gt(void); int run(void) { return gt(); }",
        &["--target=wasm32", "-O1", "-matomics", "-mbulk-memory"],
    );
    let flags = ["--export=run", "--shared-memory", "--import-memory", "--max-memory=1048576"];
    let out = t.path("shared.wasm");
    assert!(!t.try_link(BALD, &[&a, &b], &flags, &out).ok(), "a direct link must refuse shared memory");
    let partial = t.partial(&[&a, &b], &[], BALD);
    let yaml = tool("obj2yaml", &[p(&partial)]).stdout;
    assert!(yaml.contains("DISALLOWED"), "{yaml}");
    for linker in [BALD, LLD] {
        let result = t.try_link(linker, &[&partial], &flags, &out);
        assert!(!result.ok(), "{linker:?} links shared memory into code that disallows it");
        assert!(result.stderr.contains("shared-mem") || result.stderr.contains("shared memory"), "{}", result.stderr);
    }
}

/// As in wasm-ld, a partial link of wasm64 objects needs `-mwasm64`.
#[test]
fn a_partial_link_of_wasm64_objects_needs_mwasm64() {
    let Some(t) = W::new() else { return };
    let object = t.obj("r_wide", "int f(void){return 1;}", &["--target=wasm64-unknown-unknown"]);
    for linker in [BALD, LLD] {
        let out = t.path(&format!("r_wide_{linker:?}.o"));
        let failed = t.fail(linker, &["-r", p(&object), "-o", p(&out)]);
        assert!(failed.stderr.contains("must specify -mwasm64"), "{linker:?}: {}", failed.stderr);
        t.run_ok(linker, &["-r", "-mwasm64", p(&object), "-o", p(&out)]);
    }
}

#[test]
fn partial_export_names_yield_to_the_global_body() {
    let Some(t) = W::new() else { return };
    // Both bodies ask for `ex_f`, as when LLVM copies a function's
    // `export_name` onto the local `.L<f>_bitcast*` wrapper it makes for a
    // call with another signature. A final link exports the global body.
    let obj = t.cc(
        "shared_export_name",
        "__attribute__((export_name(\"ex_f\"),used)) static int g(int x){return x+100;} \
         __attribute__((export_name(\"ex_f\"))) int f(int x){return x+1;}",
    );
    let direct = t.link(&[&obj], &[], BALD);
    assert_eq!(execute(&direct, "e.ex_f(1)"), json!(2));
    // wasm-ld 23 drops `export_name` exports from partial output, so only
    // Bald's partial link is checked.
    let partial = t.partial(&[&obj], &[], BALD);
    let out = t.link(&[&partial], &[], BALD);
    assert_eq!(execute(&out, "e.ex_f(1)"), json!(2));
}

#[test]
fn partial_links_without_data_match_lld() {
    // wasm-ld writes no segment-info subsection when there are no data
    // segments; an empty one makes the output differ. Each linker gets its
    // own directory, since the name section holds the output's file name.
    let source = "int f(int x){return x+1;} int g(int x){return f(x)*2;}";
    let (Some(b), Some(l)) = (W::new(), W::new()) else { return };
    let bald = b.partial(&[b.cc("no_data", source)], &[], BALD);
    let lld = l.partial(&[l.cc("no_data", source)], &[], LLD);
    assert_eq!(std::fs::read(bald).unwrap(), std::fs::read(lld).unwrap());
}

/// A partial link that meets calls of an undefined function with two
/// signatures fails as wasm-ld does, naming the call it met first, then the
/// other.
#[test]
fn partial_signature_mismatches_name_both_calls() {
    let Some(t) = W::new() else { return };
    let caller = t.cc("mismatch_caller", "long long f(long long); long long g(void){return f(1);}");
    let other = t.cc("mismatch_other", "long long f(int); long long h(void){return f(2);}");
    let messages = [BALD, LLD].map(|linker| {
        let out = t.path(&format!("mismatch_{linker:?}.o"));
        let result = t.run(linker, &["-r", p(&caller), p(&other), "-o", p(&out)]);
        assert!(result.failed(), "{linker:?}");
        let start = result.stderr.find("function signature mismatch").expect(&result.stderr);
        // wasm-ld ends its lines with CR LF on Windows.
        result.stderr[start..].trim_end().replace("\r\n", "\n")
    });
    assert_eq!(messages[0], messages[1]);
    assert!(messages[0].contains("(i64) -> i64 in") && messages[0].contains("(i32) -> i64 in"), "{}", messages[0]);
}

/// As in wasm-ld, a partial link's trap stub for a mismatched call is a
/// local symbol, not a hidden one.
#[test]
fn partial_signature_mismatch_stubs_are_local_not_hidden() {
    let Some(t) = W::with(&["obj2yaml"]) else { return };
    let definition = t.cc("stub_definition", "int f(int x){return x+1;}");
    let caller = t.cc("stub_caller", "long long f(long long); long long g(void){return f(3);}");
    let flags = [BALD, LLD].map(|linker| {
        let out = t.path(&format!("stub_{linker:?}.o"));
        t.run_ok(linker, &["-r", p(&caller), p(&definition), "-o", p(&out)]);
        let yaml = tool("obj2yaml", &[p(&out)]).stdout;
        let at = yaml.find("Name:            'signature_mismatch:f'").expect(&yaml);
        yaml[at..].lines().nth(1).unwrap().trim().to_owned()
    });
    assert_eq!(flags[0], flags[1]);
    assert_eq!(flags[0], "Flags:           [ BINDING_LOCAL ]");
}

/// As in wasm-ld, a partial link lists a definition that a mismatched call
/// met first where that call named it: wasm-ld's definition takes over the
/// symbol table slot of the reference it turned into a trap stub.
#[test]
fn partial_mismatched_definition_takes_the_slot_of_its_stubbed_call() {
    let Some(t) = W::with(&["obj2yaml"]) else { return };
    let caller = t.cc("slot_caller", "long long f(long long); long long g(void){return f(3);} int h(void){return 1;}");
    let definition = t.cc("slot_definition", "int f(int x){return x+1;}");
    let names = [BALD, LLD].map(|linker| {
        let out = t.path(&format!("slot_{linker:?}.o"));
        t.run_ok(linker, &["-r", p(&caller), p(&definition), "-o", p(&out)]);
        let yaml = tool("obj2yaml", &[p(&out)]).stdout;
        let table = &yaml[yaml.find("SymbolTable:").expect(&yaml)..];
        let table = &table[..table.find("- Type:").unwrap_or(table.len())];
        yaml_values(table, "Name").into_iter().map(String::from).collect::<Vec<_>>()
    });
    assert_eq!(names[1][..3], ["g", "f", "h"], "{:?}", names[1]);
    assert_eq!(names[0], names[1]);
}

/// As in wasm-ld, a partial link imports the indirect function table before
/// the other imports, and names it in the symbol table where reading the
/// first legacy input (one with no table symbol) created it, even when a
/// later modern input names it too.
#[test]
fn partial_indirect_table_imports_and_symbols_match_lld() {
    let (Some(b), Some(l)) = (W::new(), W::new()) else { return };
    let legacy = "void print(long long); int f(int x){return x+1;} int (*tab[])(int) = {f}; \
                  int main(void){ print(tab[0](1)); return 0; }";
    let caller = "int call(int (*f)(int), int x){ return f(x); }";
    let modern = "int g(int x){return x+2;} void *get(void){ return (void*)g; }";
    let cases: [&[(&str, &str, &[&str])]; 3] = [
        &[("legacy", legacy, &[])],
        &[("caller", caller, &[]), ("modern", modern, &["-mreference-types"])],
        &[("modern", modern, &["-mreference-types"]), ("legacy", legacy, &[]), ("caller", caller, &[])],
    ];
    for inputs in cases {
        let [bald, lld] = [(&b, BALD), (&l, LLD)].map(|(w, linker)| {
            let objects: Vec<_> = inputs.iter().map(|(name, source, flags)| w.obj(name, source, flags)).collect();
            w.partial(&objects, &[], linker)
        });
        let names: Vec<_> = inputs.iter().map(|input| input.0).collect();
        assert!(std::fs::read(bald).unwrap() == std::fs::read(lld).unwrap(), "{names:?}");
    }
}

/// wasm-ld splits mergeable strings under `-r` too, and refuses a segment
/// that does not end in a null, unless `-O0` leaves the strings alone. Bald
/// wrote the segment with its flag, for the final link to refuse.
#[test]
fn unterminated_strings_are_refused_in_partial_links() {
    let Some(t) = W::new() else { return };
    let object = t.asm("unterminated", ".section .rodata.str,\"S\",@\n.globl s\ns:\n.ascii \"abc\"\n.size s, 3\n");
    for linker in [BALD, LLD] {
        let out = t.try_link(linker, std::slice::from_ref(&object), &["-r"], &t.path("unterminated.wasm"));
        assert!(!out.ok(), "{linker:?} linked");
        assert!(out.stderr.contains("terminated"), "{linker:?}: {}", out.stderr);
        t.link(std::slice::from_ref(&object), &["-r", "-O0"], linker);
    }
}

/// A stub library's functions need what it lists for them, whatever the
/// unresolved-symbol policy; `-r` dropped the names nothing defines.
#[test]
fn stub_library_dependencies_are_checked_in_partial_links() {
    let Some(t) = W::new() else { return };
    let object = t.cc("stub_user", "int host(void);\nint here = 1;\nint run(void) { return host(); }");
    let stub = |name: &str, needs: &str| {
        let path = t.path(name);
        std::fs::write(&path, format!("#STUB\nhost: {needs}\n")).unwrap();
        path
    };
    let (missing, present) = (stub("missing.so", "nowhere"), stub("present.so", "here"));
    for linker in [BALD, LLD] {
        for flags in [&["-r"][..], &["-r", "--allow-undefined"]] {
            let out = t.try_link(linker, &[&object, &missing], flags, &t.path("stub.wasm"));
            assert!(!out.ok(), "{linker:?} {flags:?} linked");
            assert!(out.stderr.contains("undefined symbol: nowhere. Required by"), "{linker:?}: {}", out.stderr);
            t.link(&[&object, &present], flags, linker);
        }
    }
}

/// `__real_` of a wrapped name that an input defines is that definition. The
/// dependencies a stub library lists for the name do not apply.
#[test]
fn a_wrapped_definition_needs_no_stub_dependencies() {
    let Some(t) = W::new() else { return };
    let caller = t.cc(
        "wrap_caller",
        "int host(int);\nint __real_host(int);\nint __wrap_host(int x) { return __real_host(x) + 1; }\n\
         int run(void) { return host(4); }",
    );
    let host = t.cc("wrap_host", "int host(int x) { return x * 2; }");
    let stub = t.path("wrap_stub.so");
    std::fs::write(&stub, "#STUB\nhost: nowhere\n").unwrap();
    for linker in [BALD, LLD] {
        for flags in [&["-r", "--wrap=host"][..], &["--no-entry", "--export=run", "--wrap=host"]] {
            t.link(&[&caller, &host, &stub], flags, linker);
            // Without the definition they do.
            let out = t.try_link(linker, &[&caller, &stub], flags, &t.path("wrap_stub.wasm"));
            assert!(out.stderr.contains("undefined symbol: nowhere. Required by"), "{linker:?}: {}", out.stderr);
        }
    }
}

/// Every missing dependency is named, with its library and what needs it.
#[test]
fn partial_links_name_each_missing_stub_dependency() {
    let Some(t) = W::new() else { return };
    let object = t.cc("stub_users", "int one(void), two(void);\nint run(void) { return one() + two(); }");
    let stub = t.path("several.so");
    std::fs::write(&stub, "#STUB\none: nowhere, gone\ntwo: absent\n").unwrap();
    for linker in [BALD, LLD] {
        let out = t.try_link(linker, &[&object, &stub], &["-r"], &t.path("several.wasm"));
        assert!(!out.ok(), "{linker:?} linked");
        for (name, by) in [("nowhere", "one"), ("gone", "one"), ("absent", "two")] {
            let message = format!("several.so: undefined symbol: {name}. Required by {by}");
            assert!(out.stderr.contains(&message), "{linker:?}: {}", out.stderr);
        }
    }
}
