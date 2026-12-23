//! `--wrap` of a call from full or thin LTO IR to IR or native providers,
//! direct or archived, against GNU ld 2.44 with LLVMgold and LLD.

use bald_test_support_dynamic::elf_dynamic::clang_llvmgold_path;
use bald_test_support_host_tools::asm_links::AsmLinks;

/// LLVMgold supplies the GNU reference ABI; bald discovers its installed
/// plugin normally, and LLD reads IR itself. A full-LTO IR provider makes
/// GNU ld resolve the wrapped call to the real definition.
#[test]
fn wrapped_ir_calls_reach_the_wrapper_from_ir_and_native_providers() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-ar"], true) else { return };
    let Some(plugin) = clang_llvmgold_path() else {
        eprintln!("skipping: clang has no LLVMgold.so");
        return;
    };
    let plugin = plugin.to_str().unwrap();
    let compile = |file: &str, mode: Option<&str>, text: &str| {
        t.compile("clang", file, &[&["-O0", "-fno-pic", "-fno-pie"], mode.as_slice()].concat(), text)
    };
    let entry =
        compile("entry.s", None, ".text\n.globl _start\n_start: call callfoo\nmov %eax,%edi\nmov $60,%eax\nsyscall\n");
    for mode in ["-flto=full", "-flto=thin"] {
        for ir_provider in [false, true] {
            let caller = compile("caller.c", Some(mode), "int foo(void); int callfoo(void){return foo();}\n");
            let real = compile("real.c", ir_provider.then_some(mode), "int foo(void){return 3;}\n");
            let wrapper = compile(
                "wrapper.c",
                Some(mode),
                "int __real_foo(void); int __wrap_foo(void){return __real_foo()+10;}\n",
            );
            std::fs::remove_file(t.path("ir.a")).ok();
            t.tool("llvm-ar", &["rcs", "ir.a", &wrapper, &real]);
            for (lld, [reference, candidate]) in t.pairs().into_iter().enumerate() {
                let lld = lld == 1;
                let plugin_flags: &[&str] = if lld { &[] } else { &["-plugin", plugin, "-plugin-opt=O0"] };
                for archived in [false, true] {
                    let providers = if archived {
                        ["--start-group", "ir.a", "--end-group"].to_vec()
                    } else {
                        vec![wrapper.as_str(), real.as_str()]
                    };
                    let inputs = [&[entry.as_str(), &caller][..], &providers].concat();
                    let flags = ["--wrap=foo", "--gc-sections"];
                    let why = format!("{mode} lld {lld} ir provider {ir_provider} archived {archived}");
                    t.link_to_ok(&reference, "image", &[plugin_flags, &flags, &inputs].concat(), false);
                    let expected = if !lld && ir_provider && mode == "-flto=full" { 3 } else { 13 };
                    assert_eq!(t.exit_code("image"), Some(expected), "{why}");
                    t.link_to_ok(&candidate, "image", &[&flags[..], &inputs].concat(), false);
                    assert_eq!(t.exit_code("image"), Some(13), "{why}");
                }
            }
        }
    }
}

/// A wrapper may test a weak `__real_foo`, and nothing may define `foo`.
/// GNU ld binds the IR's strong call of `foo` to `__wrap_foo` and leaves the
/// weak reference zero; Bald reported `foo` undefined. (LLD does too.)
#[test]
fn gnu_wrapped_ir_call_does_not_need_the_undefined_original() {
    let Some(t) = AsmLinks::ready(&["clang"], true) else { return };
    let Some(plugin) = clang_llvmgold_path() else {
        eprintln!("skipping: clang has no LLVMgold.so");
        return;
    };
    let source = "__attribute__((weak)) int __real_foo(void);\n\
                  int __wrap_foo(void){return __real_foo ? __real_foo() : 7;}\n\
                  int foo(void); __attribute__((used)) int callfoo(void){return foo();}\n\
                  __asm__(\".text\\n.globl _start\\n_start: call callfoo\\nmov %eax,%edi\\nmov $60,%eax\\nsyscall\\n\");\n";
    let [[reference, candidate], _] = t.pairs();
    let plugin = ["-plugin", plugin.to_str().unwrap()];
    // In a PIE the weak reference must also stay one the linker can leave zero.
    for (compile, link) in [("-fno-pic", &[][..]), ("-fPIE", &["-pie", "--no-dynamic-linker"][..])] {
        let input = t.compile("clang", "wrap.c", &["-O2", compile, "-flto=full"], source);
        for (linker, flags) in [(&reference, &plugin[..]), (&candidate, &[])] {
            t.link_to_ok(linker, "image", &[flags, link, &["--wrap=foo", &input]].concat(), false);
            assert_eq!(t.exit_code("image"), Some(7), "{compile}");
        }
    }
}

/// LLD wraps a native object's call to its own definition, so LTO must keep a
/// bitcode `__wrap_foo` that only such a call uses. GNU ld leaves the call
/// alone. A native definition nothing calls needs no wrapper.
#[test]
fn a_native_objects_call_to_its_own_definition_keeps_the_bitcode_wrapper() {
    let Some(t) = AsmLinks::ready(&["clang"], true) else { return };
    let Some(plugin) = clang_llvmgold_path() else {
        eprintln!("skipping: clang has no LLVMgold.so");
        return;
    };
    let plugin = plugin.to_str().unwrap();
    let native = |file: &str, called: &str| {
        let text = format!(
            ".text\n.globl foo\n.type foo,@function\nfoo: mov $3,%eax\nret\n\
             .globl _start\n_start: call {called}\nmov %eax,%edi\nmov $60,%eax\nsyscall\n"
        );
        t.compile("clang", file, &[], &text)
    };
    let caller = native("caller.s", "foo");
    let idle = native("idle.s", "bar");
    for mode in ["-flto=full", "-flto=thin"] {
        let compile = |file: &str, text: &str| t.compile("clang", file, &["-O2", mode], text);
        let wrapper = compile("wrapper.c", "int __real_foo(void); int __wrap_foo(void){return __real_foo()+10;}\n");
        let bar = compile("bar.c", "int bar(void){return 5;}\n");
        for (lld, [reference, candidate]) in t.pairs().into_iter().enumerate() {
            let plugin_flags: &[&str] = if lld == 1 { &[] } else { &["-plugin", plugin] };
            let expected = if lld == 1 { 13 } else { 3 };
            for (inputs, expected) in [([&*caller, &wrapper], expected), ([&*idle, &bar], 5)] {
                for linker in [&reference, &candidate] {
                    t.link_to_ok(linker, "image", &[plugin_flags, &["--wrap=foo"], &inputs].concat(), false);
                    assert_eq!(t.exit_code("image"), Some(expected), "{mode} lld {lld} {inputs:?}");
                }
            }
        }
    }
}
