use crate::harness::{
    BALD, LLD, W, clang_at_least, clang_major, differential_linkers, execute, execute_with, p, payload, read, tool,
    uleb, width,
};
use bald_test_support_drivers::write_fixture;
use bald_test_support_wasm_objects::{LINKERS, Linker, Scratch};
use serde_json::json;
use std::path::PathBuf;

/// Objects as `(name, source)`, link flags, a JS expression, its imports
/// and its value.
type Case<'a> = (&'a [(&'a str, &'a str)], &'a [&'a str], &'a str, &'a str, serde_json::Value);

/// Small programs that call, read and export across objects, run the same
/// when linked by either linker.
#[test]
fn cross_object_programs_run_alike() {
    let Some(w) = W::new() else { return };
    let cases: &[Case] = &[
        (
            &[
                (
                    "calls_a",
                    "extern int value; extern int twice(int); int zero; int result(void) { zero = twice(value); return zero; }",
                ),
                ("calls_b", "int value = 21; int twice(int x) { return x * 2; }"),
            ],
            &["--export=result"],
            "e.result()",
            "{}",
            json!(42),
        ),
        (
            &[
                ("pointer_a", "extern int twice(int); int (*ptr)(int) = twice; int result(int x) { return ptr(x); }"),
                ("pointer_b", "int twice(int x) { return x*2; }"),
            ],
            &["--export=result"],
            "e.result(21)",
            "{}",
            json!(42),
        ),
        (
            &[
                ("stack_a", "extern int sum(int*); int result(void) { int x[3] = {10,20,12}; return sum(x); }"),
                ("stack_b", "int sum(int *x) { return x[0]+x[1]+x[2]; }"),
            ],
            &["--export=result"],
            "e.result()",
            "{}",
            json!(42),
        ),
        (
            &[("host_import", "extern int host(int); int result(void) { return host(21); }")],
            &["--export=result", "--allow-undefined"],
            "e.result()",
            "{env: {host: x => x*2}}",
            json!(42),
        ),
        (
            &[("export_attribute", "__attribute__((export_name(\"answer\"))) int result(void) { return 42; }")],
            &[],
            "e.answer()",
            "{}",
            json!(42),
        ),
        (
            &[
                ("weak_a", "__attribute__((weak)) int value(void) { return 1; } int result(void) { return value(); }"),
                ("weak_b", "int value(void) { return 42; }"),
            ],
            &["--export=result"],
            "e.result()",
            "{}",
            json!(42),
        ),
        (
            &[(
                "ctor_dispatch",
                "volatile int x; __attribute__((constructor)) void init(void) { x+=42; } int result(void) { return x; }",
            )],
            &["--export=result", "--export=__wasm_call_ctors"],
            "(e.__wasm_call_ctors(), e.result())",
            "{}",
            json!(42),
        ),
        (
            &[("data_export", "int value = 42;")],
            &["--export=value", "--initial-memory=196608"],
            "[new Int32Array(e.memory.buffer)[e.value.value/4], e.memory.buffer.byteLength]",
            "{}",
            json!([42, 196608]),
        ),
    ];
    for (sources, flags, expression, imports, expected) in cases {
        let objects: Vec<PathBuf> = sources.iter().map(|(name, source)| w.cc(name, source)).collect();
        w.compare_with(&objects, flags, expression, expected.clone(), imports);
    }
}

/// LLVM's reader bounds a data symbol's offset, not its size, and assembly
/// can declare a size its segment does not hold.
#[test]
fn data_symbol_size_may_pass_its_segment() {
    let Some(w) = W::new() else { return };
    let obj = w.asm(
        "sized",
        ".globl first,second\n.section .data,\"\",@\nfirst:\n.int32 7\n.size first,8\nsecond:\n.size second,4\n",
    );
    w.compare(&[&obj], &["--export=first", "--export=second"], "e.second.value - e.first.value", json!(4));
}

#[test]
fn imported_memory_bss_fill() {
    let Some(w) = W::new() else { return };
    for wide in crate::harness::widths() {
        let (link64, target64) = width(wide);
        for bulk in [false, true] {
            let obj = w.obj(
                "imported_bss",
                "int zeros[16384]; int data=42; int result(void){return data+zeros[0]+zeros[16383];}",
                &[target64, &[if bulk { "-mbulk-memory" } else { "-mno-bulk-memory" }]].concat(),
            );
            for linker in [BALD, LLD] {
                let out = w.link(&[&obj], &[&["--export=result", "--import-memory"][..], link64].concat(), linker);
                let limits = if wide { "initial:4n,address:'i64'" } else { "initial:4" };
                let imports = format!(
                    "(()=>{{const memory=new WebAssembly.Memory({{{limits}}});\
                     new Uint8Array(memory.buffer).fill(0x55);return {{env:{{memory}}}}}})()"
                );
                assert_eq!(execute_with(&out, "e.result()", &imports), json!(42), "{wide} {bulk} {linker:?}");
                let size = read(&out).len();
                if bulk {
                    assert!(size < 2000, "{size}");
                } else {
                    assert!(size > 65536, "{size}");
                }
            }
        }
    }
}

#[test]
fn repeated_indirect_type_relocations_drop_dead_signatures() {
    let Some(w) = W::with(&["llvm-readobj"]) else { return };
    let mut source = String::from(
        "int inc(int x){return x+1;} \
         long long wide(long long x,long long y){return x+y+2;} \
         double unused(double x){return x+3;} \
         int (*volatile p)(int)=inc; \
         long long (*volatile q)(long long,long long)=wide; \
         double (*volatile r)(double)=unused; volatile int flag; ",
    );
    for i in 0..64 {
        let call = if i >= 32 {
            "r(1)"
        } else if i % 2 == 1 {
            "q(1,2)"
        } else {
            "p(0)"
        };
        let guard = if i < 32 { "if(flag) return (int)((float (*)(float,float))p)(1,2);" } else { "" };
        let sum = vec![format!("(int){call}"); 8].join("+");
        source += &format!("__attribute__((noinline)) int fn{i}(void){{{guard}return {sum}+{i};}}");
    }
    let calls: Vec<String> = (0..32).map(|i| format!("fn{i}()")).collect();
    source += &format!("int result(void){{return {};}}", calls.join("+"));
    for wide in crate::harness::widths() {
        let (link64, target64) = width(wide);
        let mut producers = vec![("clang".to_owned(), differential_linkers(wide))];
        if wide && clang_major() < 19 {
            // Keep the legacy fixture for bald and add a modern one for both
            // linkers: LLD cannot link old table32 indices as table64.
            if let Some(newer) = clang_at_least(19) {
                producers.push((newer, vec![BALD, LLD]));
            }
        }
        for (compiler, linkers) in producers {
            let obj = w.obj_with(&compiler, "dense-type-owners", &source, target64);
            let relocs = tool("llvm-readobj", &["--relocations", p(&obj)]).stdout;
            assert!(relocs.matches("R_WASM_TYPE_INDEX_LEB").count() >= 544);
            let partial = w.partial(&[&obj], link64, BALD);
            for inputs in [&obj, &partial] {
                for compression in [&[][..], &["--strip-all", "--compress-relocations"]] {
                    for &linker in &linkers {
                        let out = w.link(&[inputs], &[link64, compression, &["--export=result"]].concat(), linker);
                        assert_eq!(execute(&out, "e.result()"), json!(1264), "{compiler} {wide} {linker:?}");
                        let types = payload(&out, 1);
                        assert_eq!(uleb(&types, 0).0, 4, "{compiler} {wide} {linker:?}");
                    }
                }
            }
        }
    }
}

/// LLVM 23 writes R_WASM_MEMORY_ADDR_LOCREL_I64 (27) for `.int64 x-d`.
/// Older assemblers cannot, so retype a LOCREL_I32 over 8 bytes. The field
/// is the 64-bit distance to the target, negative here.
#[test]
fn local_relative_64_bit_data_relocation() {
    let Some(w) = W::new() else { return };
    for wide in crate::harness::widths() {
        let (link64, _) = width(wide);
        let target = format!("--target=wasm{}-unknown-unknown", if wide { 64 } else { 32 });
        let source = write_fixture(
            w.path("locrel.s"),
            "\t.section .data.x,\"\",@\n\t.globl x\n\t.p2align 2\nx:\n\t.int32 5\n\t.size x, 4\n\
             \t.section .data.d,\"\",@\n\t.globl d\n\t.p2align 3\nd:\n\t.int32 x-d+4\n\t.int32 0\n\t.size d, 8\n",
        );
        let obj = w.path("locrel.o");
        tool("clang", &[&target, "-c", p(&source), "-o", p(&obj)]);
        let mut data = read(&obj);
        let record = data.windows(10).position(|window| window == b"reloc.DATA").unwrap() + 10 + 2;
        assert_eq!(data[record], 23);
        data[record] = 27;
        std::fs::write(&obj, data).unwrap();
        let reader = w.obj(
            "locrel-reader",
            "extern long long d; extern int x; \
             long long distance(void){return d;} \
             int follow(void){return *(int*)((char*)&d+d-4);}",
            &[&target],
        );
        for linker in differential_linkers(wide) {
            for first in [obj.clone(), w.partial(&[&obj], link64, BALD)] {
                let out = w.link(
                    &[&first, &reader],
                    &[&["--export=distance", "--export=follow"][..], link64].concat(),
                    linker,
                );
                assert_eq!(execute(&out, "[String(e.distance()),e.follow()]"), json!(["-4", 5]), "{linker:?} {wide}");
            }
        }
    }
}

/// A 32-bit field of a memory64 object has to hold the number itself. For a
/// thread-local variable that is its offset, however high the block is.
/// Clang always writes the 64-bit types here, so the objects are changed.
#[test]
fn narrow_fields_above_4_gib() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let long = [&[0x80; 9][..], &[0]].concat();
    let short = [0x80, 0x80, 0x80, 0x80, 0];
    let options = ["-O1", "--target=wasm64-unknown-unknown", "-matomics", "-mbulk-memory"];
    let narrow = |name: &str, source: &str, kinds: [u8; 2], before: &[u8], after: &[u8]| {
        let object = t.compile(name, source, &options);
        let mut data = read(&object);
        let before = [before, &long].concat();
        // Fill the rest of the longer field with `nop`.
        let mut code = after.to_vec();
        code.resize(before.len(), 1);
        let at = data.windows(before.len()).position(|window| window == before).unwrap();
        data[at..at + code.len()].copy_from_slice(&code);
        let records = data.windows(10).position(|window| window == b"reloc.CODE").unwrap() + 12;
        let kind = records + data[records..].iter().position(|&byte| byte == kinds[0]).unwrap();
        data[kind] = kinds[1];
        std::fs::write(&object, data).unwrap();
        object
    };
    let high = ["-mwasm64", "--no-entry", "--export=run", "--global-base=5368709120", "--max-memory=8589934592"];

    // i32.const and i64.extend_i32_u in place of i64.const.
    let constant = [&[0x41][..], &short, &[0xad]].concat();
    let source = "_Thread_local int x=5; int *run(void){return &x;}";
    let thread = narrow("thread", source, [25, 21], &[0x42], &constant);
    let before = t.compile("before", "_Thread_local int y=4;", &options);
    let flags = [&high[..], &["--shared-memory", "--no-gc-sections"]].concat();
    for linker in LINKERS {
        let out = t.link_with(linker, &[before.clone(), thread.clone()], &flags, "thread.wasm");
        let filled = [0x41, 0x84, 0x80, 0x80, 0x80, 0, 0xad];
        assert!(read(&out).windows(7).any(|window| window == filled), "{linker:?}");
    }

    let load = [&[0x28, 2][..], &short].concat();
    let plain = narrow("plain", "int x=6; int run(void){return x;}", [14, 3], &[0x28, 2], &load);
    let error = t.link_error_with(Linker::Bald, &[plain], &high);
    assert!(error.contains("memory relocation overflow"), "{error}");
}

#[test]
fn mergeable_strings_and_suffixes() {
    let Some(w) = W::new() else { return };
    for wide in crate::harness::widths() {
        let (link64, target64) = width(wide);
        let a = w.obj("string_a", "const char *a(void){return \"prefixsuffix\";}", target64);
        let b = w.obj("string_b", "const char *b(void){return \"prefixsuffix\";}", target64);
        let c = w.obj("string_c", "const char *c(void){return \"suffix\";}", target64);
        let d = w.obj("string_d", "const char *d(void){return \"prefixsuffix\"+6;}", target64);
        let exports = ["--export=a", "--export=b", "--export=c", "--export=d"];
        let n = if wide { "n" } else { "" };
        for partial in [false, true] {
            let inputs = if partial {
                vec![w.partial(&[&a, &b, &c, &d], &[&["-O0"][..], link64].concat(), BALD)]
            } else {
                vec![a.clone(), b.clone(), c.clone(), d.clone()]
            };
            for level in 0..3 {
                let optimize = format!("-O{level}");
                let flags = [&exports[..], &[optimize.as_str()], link64].concat();
                let merged = level > 0;
                w.compare(
                    &inputs,
                    &flags,
                    &format!("[e.a()==e.b(),e.c()==e.a()+6{n},e.d()==e.a()+6{n}]"),
                    json!([merged, merged, merged]),
                );
            }
        }
        let combined = w.partial(&[&a, &b, &c, &d], &[&["-O1"][..], link64].concat(), LLD);
        w.compare(&[&combined], &[&exports[..], link64].concat(), "[e.a()==e.b(),e.c()==e.d()]", json!([true, true]));
    }
}

#[test]
fn data_merging_and_zero_fill() {
    let Some(w) = W::new() else { return };
    let obj = w.cc("segments", "int a=20,b=22; int zeros[16384]; int result(void){return a+b+zeros[0]+zeros[16383];}");
    for linker in [BALD, LLD] {
        let sizes: Vec<usize> = ["--no-merge-data-segments", "--merge-data-segments"]
            .iter()
            .map(|merge| {
                let out = w.link(&[&obj], &["--export=result", merge], linker);
                assert_eq!(execute(&out, "e.result()"), json!(42));
                read(&out).len()
            })
            .collect();
        assert!(sizes[1] < sizes[0], "{linker:?} {sizes:?}");
        assert!(sizes.iter().all(|&size| size < 2000), "{linker:?} {sizes:?}");
    }
}
