use crate::{asm, asm_for, console, ready, stderr_of};
use bald_test_support_pe::pe::{bald_as_lld_link, has, readobj, run};
use std::process::Command;

/// LLD #28927: a file that is not a COFF object was reported as "Failed to
/// parse object file" without naming the file.
#[test]
fn lld_28927_unparsable_object_error_names_the_file() {
    let Some(t) = ready() else { return };
    let main = asm(&t, "main", ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n");
    let garbage = t.path("garbage_input.obj");
    std::fs::write(&garbage, b"this is not a COFF object file\n").unwrap();
    let output = console(&t, &t.path("a.exe")).arg(&main).arg(&garbage).output().unwrap();
    assert!(!output.status.success());
    let error = stderr_of(&output);
    assert!(error.contains("garbage_input.obj"), "{error}");
}

/// LLD #35449: an undefined symbol forced by an object's `/include:`
/// directive is reported as coming from `<root>` instead of naming the
/// object whose directive asked for it.
#[test]
#[ignore = "Bald shares LLD #35449: the /INCLUDE undefined-symbol error does not name the object with the directive"]
fn lld_35449_directive_include_error_names_the_object() {
    let Some(t) = ready() else { return };
    let object = asm(
        &t,
        "using_include",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n\
         .section .drectve,\"yn\"\n.ascii \" /include:missing_sym\"\n",
    );
    let output = console(&t, &t.path("a.exe")).arg(&object).output().unwrap();
    assert!(!output.status.success());
    let error = stderr_of(&output);
    assert!(error.contains("missing_sym"), "{error}");
    assert!(error.contains("using_include.obj"), "{error}");
}

/// LLD #38313: linking an x86 image against an x64 import library gives only
/// a cryptic undefined-symbol error; link.exe warns that the library's
/// machine type conflicts with the target (LNK4272).
#[test]
#[ignore = "Bald shares LLD #38313: no diagnostic names the x64 library whose machine conflicts with x86"]
fn lld_38313_wrong_machine_library_is_diagnosed() {
    let Some(t) = ready() else { return };
    if !has("llvm-dlltool") {
        eprintln!("skipping: llvm-dlltool unavailable");
        return;
    }
    let def = t.path("adv.def");
    std::fs::write(&def, "LIBRARY adv.dll\nEXPORTS\n  RegFoo\n").unwrap();
    let library = t.path("adv64.lib");
    run(Command::new("llvm-dlltool").args(["-m", "i386:x86-64", "-d"]).arg(&def).arg("-l").arg(&library));
    let object =
        asm_for(&t, "i686-windows-msvc", "m32", ".text\n.globl _mainCRTStartup\n_mainCRTStartup: call _RegFoo\n ret\n");
    let output = bald_as_lld_link(t.dir.path())
        .args(["/machine:x86", "/safeseh:no", "/subsystem:console", "/nodefaultlib", "/entry:mainCRTStartup"])
        .arg(format!("/out:{}", t.path("x.exe").display()))
        .arg(&object)
        .arg(&library)
        .output()
        .unwrap();
    let error = stderr_of(&output);
    assert!(error.contains("adv64.lib"), "{error}");
    let lower = error.to_lowercase();
    assert!(lower.contains("x64") || lower.contains("amd64") || lower.contains("machine"), "{error}");
}

/// LLD #39576: two `.rodata` input sections with different characteristics
/// are silently written as two output sections; link.exe warns (LNK4078)
/// about multiple sections of one name with different attributes.
#[test]
#[ignore = "Bald shares LLD #39576: same-named sections with different attributes are not diagnosed"]
fn lld_39576_same_name_sections_with_different_attributes_warn() {
    let Some(t) = ready() else { return };
    let first = asm(
        &t,
        "ro1",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: movl x(%rip), %eax\n addl y(%rip), %eax\n ret\n\
         .section .rodata,\"dr\"\nx: .long 40\n",
    );
    let second = asm(&t, "ro2", ".section .rodata,\"dw\"\n.globl y\ny: .long 2\n");
    let output = console(&t, &t.path("ro.exe")).args([&first, &second]).output().unwrap();
    let error = stderr_of(&output);
    assert!(error.contains(".rodata"), "no diagnostic for the conflicting .rodata sections: {error}");
}

/// LLD #35819: `/debug:fastlink` is not supported and was silently treated
/// as `/debug`; the linker should say so.
#[test]
fn lld_35819_debug_fastlink_is_diagnosed() {
    let Some(t) = ready() else { return };
    let main = asm(&t, "main", ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n");
    let output = console(&t, &t.path("fl.exe")).arg("/debug:fastlink").arg(&main).output().unwrap();
    let error = stderr_of(&output);
    assert!(error.to_lowercase().contains("fastlink"), "{error}");
}

/// LLD #40927: `/delay:` was accepted and silently ignored. With
/// `/delay:unload` link.exe writes an unload copy of the delay IAT; the
/// option must be honoured or diagnosed.
#[test]
#[ignore = "Bald shares LLD #40927: /delay:unload is silently ignored (no unload IAT, no diagnostic)"]
fn lld_40927_delay_unload_is_honoured_or_diagnosed() {
    let Some(t) = ready() else { return };
    let Some(library) = t.import_lib("dd", &["dfunc"]) else {
        eprintln!("skipping: llvm-dlltool unavailable");
        return;
    };
    let main = asm(
        &t,
        "dl",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: call dfunc\n ret\n\
         .globl __delayLoadHelper2\n__delayLoadHelper2: ret\n",
    );
    let image = t.path("dl.exe");
    let output =
        console(&t, &image).args(["/delayload:dd.dll", "/delay:unload"]).arg(&main).arg(&library).output().unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    let imports = readobj(&["--coff-imports"], &image);
    let honoured = imports
        .lines()
        .any(|line| line.trim().strip_prefix("UnloadDelayImportTable:").is_some_and(|value| value.trim() != "0x0"));
    let error = stderr_of(&output);
    assert!(honoured || error.to_lowercase().contains("delay"), "{imports}\n{error}");
}

/// LLD #32016: an x86-64 IMAGE_REL_AMD64_ADDR32 relocation in a DLL (based
/// above 4 GiB) was silently truncated; link.exe rejects it.
#[test]
fn lld_32016_amd64_addr32_in_dll_is_rejected() {
    let Some(t) = ready() else { return };
    let object = asm(&t, "a32", ".text\n.globl f\nf: movl x, %eax\n ret\n.data\n.globl x\nx: .long 5\n");
    let output = bald_as_lld_link(t.dir.path())
        .args(["/dll", "/noentry", "/nodefaultlib", "/export:f"])
        .arg(format!("/out:{}", t.path("a32.dll").display()))
        .arg(&object)
        .output()
        .unwrap();
    assert!(!output.status.success(), "ADDR32 relocation silently accepted");
    assert!(stderr_of(&output).contains("ADDR32"), "{}", stderr_of(&output));
}

/// LLD #36947: a RIP-relative (REL32) reference to an undefined weak symbol,
/// whose fallback is the absolute 0, was silently accepted and resolved to a
/// garbage address; link.exe reports LNK2016.
#[test]
fn lld_36947_rel32_to_absolute_weak_fallback_is_rejected() {
    let Some(t) = ready() else { return };
    let object = asm(&t, "reduced", "\t.weak\tweak\n\t.globl\tmain\nmain:\n\tleaq\tweak(%rip), %rax\n\tretq\n");
    let output = bald_as_lld_link(t.dir.path())
        .args(["/entry:main", "/subsystem:console", "/nodefaultlib"])
        .arg(format!("/out:{}", t.path("reduced.exe").display()))
        .arg(&object)
        .output()
        .unwrap();
    assert!(!output.status.success(), "REL32 against an absolute symbol silently accepted");
    assert!(stderr_of(&output).contains("REL32"), "{}", stderr_of(&output));
}
