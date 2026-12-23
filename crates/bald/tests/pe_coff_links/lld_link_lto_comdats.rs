use crate::support::cc_for;
use crate::support::{assert_lto_exit, lto_link_both, lto_tools};
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, pe_section_bytes};
use std::path::Path;
use std::path::PathBuf;

fn compile(t: &P, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    cc_for(t, "x86_64-pc-windows-msvc", name, source, flags)
}

/// A tiny CRT: runs the `.CRT$XCU` initializers, then exits with `pmain()`.
/// It also defines `type_info`'s vftable, which MSVC RTTI descriptors name.
const RUNTIME: &str = r#"
#pragma section(".CRT$XCA",read)
#pragma section(".CRT$XCZ",read)
typedef void (*fp)(void);
__declspec(allocate(".CRT$XCA")) fp xc_a[1] = {0};
__declspec(allocate(".CRT$XCZ")) fp xc_z[1] = {0};
__declspec(dllimport) void __stdcall ExitProcess(unsigned);
const void *type_info_vftable[1] __asm__("??_7type_info@@6B@") = {0};
int pmain(void);
void mainCRTStartup(void){char*volatile a=(char*)(xc_a+1);char*volatile z=(char*)xc_z;for(;a<z;a+=sizeof(fp)){fp f=*(fp*)a;if(f)f();}ExitProcess(pmain());}
"#;

/// clang puts the variable in an ANY COMDAT and its initializer pointer in a
/// `.CRT$XCU` section associative to it. When the native copy comes first it
/// prevails, and lld-link keeps its associative `.CRT$XCU` contribution alive
/// with the variable under `/OPT:REF` (the default without `/DEBUG`), so the
/// initializer runs and the program exits 42.
#[test]
fn lld_native_inline_variable_initializer_survives_opt_ref_next_to_its_bitcode_copy() {
    skip_unless!(lto_tools(), "skipping: clang, clang++ or llvm-dlltool missing");
    let t = P::new();
    let runtime = compile(&t, "rt.c", RUNTIME, &[]);
    let kernel32 = t.import_lib("kernel32", &["ExitProcess"]).unwrap();
    let header = "int next_value();\ninline int shared_value = next_value();\n";
    let native = compile(
        &t,
        "a.cpp",
        &format!(
            "{header}static int calls;\nint next_value() {{ return 40 + ++calls; }}\nint other();\n\
             extern \"C\" int pmain() {{ return shared_value + other(); }}\n"
        ),
        &["-std=c++17"],
    );
    for mode in ["-flto", "-flto=thin"] {
        let bitcode = compile(
            &t,
            "b.cpp",
            &format!("{header}int other() {{ return shared_value - 40; }}\n"),
            &["-std=c++17", mode],
        );
        let [expected, actual] = lto_link_both(
            &t,
            mode.trim_start_matches('-'),
            &[&runtime, &native, &bitcode, &kernel32],
            format_args!("bald {mode}"),
        );
        let initializers = |image: &Path| {
            pe_section_bytes(image, b".CRT").as_chunks::<8>().0.iter().filter(|chunk| **chunk != [0; 8]).count()
        };
        assert_eq!(initializers(&expected), 1, "reference keeps one initializer pointer");
        assert_eq!(
            initializers(&actual),
            initializers(&expected),
            "{mode}: the prevailing native copy's associative .CRT$XCU initializer is kept"
        );
        assert_lto_exit(&expected, &actual, 42, format_args!("{mode}: shared_value is initialized before pmain"));
    }
}

/// With RTTI, clang emits the vftable `??_7Shape@@6B@` as an alias at offset 8
/// of a private array `{ complete-object-locator, slots... }` in a LARGEST
/// COMDAT, in bitcode and in the native object alike. lld-link treats the
/// bitcode copy as another member of the same COMDAT group and keeps one copy,
/// so the link succeeds (and the program exits 42).
#[test]
fn lld_bitcode_rtti_vftable_alias_and_native_copy_share_one_comdat() {
    skip_unless!(lto_tools(), "skipping: clang, clang++ or llvm-dlltool missing");
    let t = P::new();
    let runtime = compile(&t, "rt.c", RUNTIME, &[]);
    let kernel32 = t.import_lib("kernel32", &["ExitProcess"]).unwrap();
    let header = "struct Shape { virtual int sides() { return 4; } virtual int scale() { return 10; } };\n";
    let user = format!(
        "{header}Shape *make_shape();\nextern \"C\" int pmain() {{ Shape local; return local.sides() * make_shape()->scale() + 2; }}\n"
    );
    let maker = format!("{header}Shape *make_shape() {{ static Shape s; return &s; }}\n");
    for mode in ["-flto", "-flto=thin"] {
        let label = mode.trim_start_matches('-');
        let native = compile(&t, "c.cpp", &user, &[]);
        let bitcode = compile(&t, &format!("d-{label}.cpp"), &maker, &[mode]);
        for (order, first, second) in [("native-first", &native, &bitcode), ("bitcode-first", &bitcode, &native)] {
            let inputs = [runtime.as_path(), first.as_path(), second.as_path(), kernel32.as_path()];
            let [expected, actual] = lto_link_both(
                &t,
                &format!("{label}-{order}"),
                &inputs,
                format_args!("{mode} {order}: bald refuses the shared vftable COMDAT"),
            );
            assert_lto_exit(&expected, &actual, 42, format_args!("{mode} {order}"));
        }
    }
}

/// lld-link resolves bitcode symbols when it reads the bitcode file, so the
/// strong bitcode `hook` is already defined when the two native weak externals
/// arrive; they lose, the link succeeds and `pmain` returns the strong 42.
/// `/OPT:NOREF`, native objects that also call `hook`, a native strong object
/// first, or one native weak copy link as LLD does.
#[test]
fn lld_strong_bitcode_definition_read_first_beats_two_native_weak_definitions() {
    skip_unless!(lto_tools(), "skipping: clang, clang++ or llvm-dlltool missing");
    let t = P::new();
    let runtime = compile(&t, "rt.c", RUNTIME, &[]);
    let kernel32 = t.import_lib("kernel32", &["ExitProcess"]).unwrap();
    let weak = "__attribute__((weak)) int hook(void) { return 7; }\n";
    let first = compile(&t, "w1.c", &format!("{weak}int tool1(void) {{ return 1; }}\n"), &[]);
    let second = compile(&t, "w2.c", &format!("{weak}int tool2(void) {{ return 2; }}\n"), &[]);
    for mode in ["-flto", "-flto=thin"] {
        let label = mode.trim_start_matches('-');
        let strong = compile(
            &t,
            &format!("s-{label}.c"),
            "int hook(void) { return 42; }\nint pmain(void) { return hook(); }\n",
            &[mode],
        );
        let inputs = [runtime.as_path(), strong.as_path(), first.as_path(), second.as_path(), kernel32.as_path()];
        let [expected, actual] =
            lto_link_both(&t, label, &inputs, format_args!("{mode}: bald refuses the strong bitcode definition"));
        assert_lto_exit(&expected, &actual, 42, format_args!("{mode}: the strong definition prevails"));
    }
}

/// lld-link reads `l.lib` first, so `hook` is lazy when `main.obj`'s weak
/// external arrives; a weak external replaces a lazy symbol without loading its
/// member, and the later reference from `helper.obj` (loaded for `helper`) does
/// not load it either, so the weak default stays and the program exits 7.
#[test]
fn lld_unrelated_bitcode_does_not_make_a_weak_external_load_a_lazy_member() {
    skip_unless!(
        lto_tools() && bald_test_support_pe::pe::has("llvm-lib"),
        "skipping: clang, clang++, llvm-lib or llvm-dlltool missing"
    );
    let t = P::new();
    let runtime = compile(&t, "rt.c", RUNTIME, &[]);
    let kernel32 = t.import_lib("kernel32", &["ExitProcess"]).unwrap();
    let strong = compile(&t, "strong.c", "int hook(void) { return 42; }\n", &[]);
    let helper = compile(&t, "helper.c", "int hook(void);\nint helper(void) { return hook(); }\n", &[]);
    let library = t.llvm_lib("l.lib", &[&strong, &helper]);
    let main = compile(
        &t,
        "main.c",
        "int helper(void);\n__attribute__((weak)) int hook(void) { return 7; }\n\
         int pmain(void) { return helper(); }\n",
        &[],
    );
    for mode in ["-flto", "-flto=thin"] {
        let label = mode.trim_start_matches('-');
        let bitcode = compile(&t, &format!("bc-{label}.c"), "int bc_value(void) { return 1; }\n", &[mode]);
        let inputs = [library.as_path(), runtime.as_path(), main.as_path(), bitcode.as_path(), kernel32.as_path()];
        let [expected, actual] = lto_link_both(&t, label, &inputs, format_args!("bald {mode}"));
        let bytes = |image: &Path| pe_section_bytes(image, b".text");
        let strong_body = |image: &Path| {
            // `mov eax, 42; ret` exists only where the strong member was loaded.
            bytes(image).windows(6).any(|w| w == [0xb8, 42, 0, 0, 0, 0xc3])
        };
        assert!(!strong_body(&expected), "reference keeps the strong member out");
        assert_eq!(strong_body(&actual), strong_body(&expected), "{mode}: l.lib(strong.obj) stays unloaded");
        assert_lto_exit(&expected, &actual, 7, format_args!("{mode}: hook stays the weak default"));
    }
}

/// The regular LTO output refers to an inline function whose kept copy a
/// ThinLTO module's output defines. Bitcode defined that name before code
/// generation, so a library member defining it too, and needing what nothing
/// provides, stays out.
#[test]
fn lto_outputs_reference_to_another_output_loads_no_library_member() {
    skip_unless!(lto_tools(), "skipping: clang, clang++ or llvm-dlltool missing");
    let t = P::new();
    let runtime = compile(&t, "rt.c", RUNTIME, &[]);
    let kernel32 = t.import_lib("kernel32", &["ExitProcess"]).unwrap();
    let shared = "__declspec(noinline) inline int shared(int x) { static int calls; return x * 3 + calls++; }\n";
    let unneeded = compile(
        &t,
        "unneeded.cpp",
        &format!("{shared}int missing(int);\nint unneeded(int x) {{ return missing(shared(x)); }}\n"),
        &[],
    );
    let user = compile(
        &t,
        "user.cpp",
        "extern \"C\" int first(int), second(int);\nextern \"C\" int pmain() { return first(6) + second(7); }\n",
        &[],
    );
    let modes = ["-flto", "-flto=thin"];
    for first_mode in modes {
        for second_mode in modes {
            let label = format!("{}{}", first_mode.trim_start_matches('-'), second_mode.trim_start_matches('-'));
            let first = format!("{shared}extern \"C\" int first(int x) {{ return shared(x) + 1; }}\n");
            let second = format!("{shared}extern \"C\" int second(int x) {{ return shared(x) + 1; }}\n");
            let first = compile(&t, &format!("first-{label}.cpp"), &first, &[first_mode]);
            let second = compile(&t, &format!("second-{label}.cpp"), &second, &[second_mode]);
            let library = t.llvm_ar(&format!("{label}.lib"), &[&unneeded, &first, &second]);
            let [expected, actual] = lto_link_both(
                &t,
                &label,
                &[&runtime, &user, &library, &kernel32],
                format_args!("{label}: bald loads the unneeded member"),
            );
            assert_lto_exit(&expected, &actual, 42, format_args!("{label}"));
        }
    }
}
