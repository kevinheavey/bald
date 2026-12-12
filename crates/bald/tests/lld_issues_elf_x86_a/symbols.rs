//! Symbol resolution, TLS, input and driver issues.

use super::*;
use bald_test_support_drivers::CheckedCommand;

/// LLD #35397: for a TLS definition referenced as a non-TLS symbol, LLD's
/// "TLS attribute mismatch" error said "defined in" for the object that only
/// references the symbol. The diagnostic must tell the definition from the
/// reference.
#[test]
fn lld_35397_tls_mismatch_names_the_referencing_file_as_a_reference() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let def = f.asm("tlsdef", ".section .tbss,\"awT\",@nobits\n.globl foo\nfoo: .long 0\n");
    let reference = f.asm("plainref", ".globl _start\n_start: movl foo(%rip), %eax\n.type foo,@object\n");
    let out = f.link(&[def.as_os_str(), reference.as_os_str(), "-o".as_ref(), f.path("out").as_os_str()]);
    assert_clean_failure(&out, "TLS mismatch");
    let text = stderr(&out);
    let line = text.lines().find(|line| line.contains("plainref.o")).unwrap_or_else(|| panic!("no file named: {text}"));
    assert!(text.contains("tlsdef.o"), "the defining file is not named: {text}");
    assert!(
        line.to_lowercase().contains("referenc") && !line.contains("defined in plainref.o"),
        "plainref.o is not described as the reference: {text}"
    );
}

/// LLD #36084: `--just-symbols` takes absolute addresses from the file's
/// symbol table, which a shared library does not have (its values move at
/// run time). GNU ld refuses it ("--just-symbols may not be used on DSO");
/// LLD silently imports the values.
#[test]
fn lld_36084_just_symbols_rejects_shared_library() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let bar = f.asm("bar", ".text\nnop\n.globl bar\nbar: ret\n");
    let so = f.path("libbar.so");
    f.link_ok(&["-shared".as_ref(), bar.as_os_str(), "-o".as_ref(), so.as_os_str()]);
    let main = f.asm("main", ".globl _start\n_start: call bar\n");
    let mut arg = std::ffi::OsString::from("--just-symbols=");
    arg.push(&so);
    let out = f.link(&[main.as_os_str(), &arg, "-o".as_ref(), f.path("out").as_os_str()]);
    assert_clean_failure(&out, "--just-symbols on a DSO");
    assert!(stderr(&out).contains("libbar.so"), "{}", stderr(&out));
}

/// LLD #40572: `PROVIDE(sym = .)` inside the `.tdata` output section made a
/// non-TLS symbol, so a TLS (`@tpoff`) reference to it failed with "TLS
/// attribute mismatch" (newer LLD links it but resolves the TP offset from
/// the absolute address). It must resolve like a TLS symbol at that point.
#[test]
fn lld_40572_provide_in_tdata_is_usable_as_tls_symbol() {
    let Some(f) = Fixture::new(&["llvm-mc", "llvm-nm"]) else { return };
    let obj = f.asm(
        "tl",
        ".globl _start\n_start: movl %fs:FlsDataStart@tpoff, %eax\n.section .tdata,\"awT\",@progbits\n.long 7\n.long 8\n",
    );
    let script = f
        .write("tl.ld", "SECTIONS {\n  .text : { *(.text) }\n  .tdata : { PROVIDE(FlsDataStart = .); *(.tdata) }\n}\n");
    let out = f.path("tl.out");
    f.link_ok(&[obj.as_os_str(), "-T".as_ref(), script.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    // Variant II: the 8-byte TLS block ends at the thread pointer, so its
    // start is at -8.
    let start = symbol(&out, "_start").unwrap();
    let field = read_at_va(&out, start + 4, 4);
    assert_eq!(i32::from_le_bytes(field.try_into().unwrap()), -8);
}

/// LLD #41805: an object whose `.deplibs` (SHT_LLVM_DEPENDENT_LIBRARIES)
/// names itself, or two objects naming each other, made LLD load them over
/// and over and never finish.
#[test]
fn lld_41805_self_referencing_dependent_library_terminates() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let deplib = |name: &str| format!(".section \".deplibs\",\"MS\",@llvm_dependent_libraries,1\n.asciz \"{name}\"\n");
    let own = f.asm("self", &format!(".globl _start\n_start: ret\n{}", deplib("self.o")));
    f.asm("a", &format!(".globl f1\nf1: ret\n{}", deplib("b.o")));
    let b = f.asm("b", &format!(".globl _start\n_start: ret\n{}", deplib("a.o")));
    for (label, input) in [("self", own), ("cycle", b)] {
        let dir = f.t.dir.path().as_os_str();
        let out = f.path("out");
        let args = [input.as_os_str(), "-L".as_ref(), dir, "-o".as_ref(), out.as_os_str()];
        let (ok, text) =
            f.link_within(&args, Duration::from_secs(60)).unwrap_or_else(|| panic!("{label}: the link did not finish"));
        assert!(ok, "{label}: {text}");
    }
    assert!(symbol(&f.path("out"), "f1").is_some(), "the cycle's a.o was not loaded");
}

/// LLD #44945: a TLS relocation against a non-STT_TLS symbol (here a
/// STT_SECTION `.tdata + 4` and a STT_NOTYPE label) resolved to the
/// symbol's address instead of its TP offset. GNU ld and gold give %fs:-4.
#[test]
fn lld_44945_tls_relocation_against_section_and_notype_symbols() {
    let Some(f) = Fixture::new(&["yaml2obj", "llvm-nm"]) else { return };
    let obj = f.yaml(
        "ts",
        "--- !ELF\nFileHeader:\n  Class: ELFCLASS64\n  Data: ELFDATA2LSB\n  Type: ET_REL\n  Machine: EM_X86_64\n\
         Sections:\n  - Name: .text\n    Type: SHT_PROGBITS\n    Flags: [ SHF_ALLOC, SHF_EXECINSTR ]\n    \
         AddressAlign: 0x4\n    Content: 648B042500000000648B042500000000\n  - Name: .tdata\n    \
         Type: SHT_PROGBITS\n    Flags: [ SHF_WRITE, SHF_ALLOC, SHF_TLS ]\n    AddressAlign: 0x1\n    \
         Content: '0000000000000000'\n  - Name: .rela.text\n    Type: SHT_RELA\n    Info: .text\n    \
         Relocations:\n      - Offset: 0x4\n        Symbol: .tdata\n        Type: R_X86_64_TPOFF32\n        \
         Addend: 4\n      - Offset: 0xC\n        Symbol: a\n        Type: R_X86_64_TPOFF32\n\
         Symbols:\n  - Name: .tdata\n    Type: STT_SECTION\n    Section: .tdata\n  - Name: a\n    \
         Section: .tdata\n    Value: 0x4\n  - Name: _start\n    Section: .text\n    Binding: STB_GLOBAL\n",
    );
    let out = f.path("ts.out");
    f.link_ok(&[obj.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    let start = symbol(&out, "_start").unwrap();
    for at in [4, 12] {
        let field = read_at_va(&out, start + at, 4);
        assert_eq!(i32::from_le_bytes(field.try_into().unwrap()), -4, "TPOFF32 at _start+{at}");
    }
}

/// LLD #45142: a shared library's undefined reference extracted an archive
/// member whose definition is STV_HIDDEN, which can never satisfy a DSO's
/// reference, so the member is dead code (gold leaves it out). Bald keeps
/// the extraction: GNU ld 2.42 extracts the member too, since an archive
/// index names symbols without their visibility, and leaving a member out
/// that GNU ld selects would change which other definitions a link gets.
/// The hidden definition must stay local, though: it is not exported.
#[test]
fn lld_45142_hidden_archive_definition_extracted_for_dso_reference_stays_local() {
    let Some(f) = Fixture::new(&["cc", "llvm-ar", "llvm-nm"]) else { return };
    let libimpl = f.cc("cc", "libimpl.c", "void impl_symbol(void) {}\n", &["-fPIC"]);
    let impl_so = f.path("libimpl.so");
    f.link_ok(&[
        "-shared".as_ref(),
        "-soname".as_ref(),
        "libimpl.so".as_ref(),
        libimpl.as_os_str(),
        "-o".as_ref(),
        impl_so.as_os_str(),
    ]);
    let libapi =
        f.cc("cc", "libapi.c", "void impl_symbol(void);\nvoid api_symbol(void) { impl_symbol(); }\n", &["-fPIC"]);
    let api_so = f.path("libapi.so");
    f.link_ok(&[
        "-shared".as_ref(),
        "-soname".as_ref(),
        "libapi.so".as_ref(),
        libapi.as_os_str(),
        impl_so.as_os_str(),
        "-o".as_ref(),
        api_so.as_os_str(),
    ]);
    let hermetic = f.cc("cc", "hermetic.c", "void impl_symbol(void) {}\n", &["-fPIC", "-fvisibility=hidden"]);
    let archive = f.path("libimpl-hermetic.a");
    Command::new("llvm-ar").arg("cq").arg(&archive).arg(&hermetic).checked_output();
    let plugin =
        f.cc("cc", "plugin.c", "void api_symbol(void);\nvoid plugin_symbol(void) { api_symbol(); }\n", &["-fPIC"]);
    let out = f.path("plugin.so");
    f.link_ok(&[
        "-shared".as_ref(),
        plugin.as_os_str(),
        "--start-group".as_ref(),
        archive.as_os_str(),
        api_so.as_os_str(),
        "--end-group".as_ref(),
        "-o".as_ref(),
        out.as_os_str(),
    ]);
    let symtab = readelf_stdout(&["-sW"], &out);
    let defined: Vec<&str> =
        symtab.lines().filter(|line| line.ends_with(" impl_symbol") && !line.contains(" UND ")).collect();
    assert!(!defined.is_empty(), "GNU ld extracts the hidden impl_symbol:\n{symtab}");
    assert!(defined.iter().all(|line| line.contains(" LOCAL ")), "the hidden impl_symbol is exported:\n{symtab}");
}

/// LLD #46325: a relocation whose r_offset lies outside its section (far
/// past it, just past it, or overlapping its end) crashed LLD or was
/// silently applied out of bounds. It must be a clean error.
#[test]
fn lld_46325_relocation_offset_outside_section_is_an_error() {
    let Some(f) = Fixture::new(&["yaml2obj"]) else { return };
    for offset in ["0xffffffff", "0x101", "0xf9"] {
        let obj = f.yaml(
            "ro",
            &format!(
                "--- !ELF\nFileHeader:\n  Class: ELFCLASS64\n  Data: ELFDATA2LSB\n  Type: ET_REL\n  Machine: EM_X86_64\n\
                 Sections:\n  - Name: .foo\n    Type: SHT_PROGBITS\n    Flags: [ SHF_ALLOC ]\n    Size: 0x100\n  \
                 - Name: .rela.foo\n    Type: SHT_RELA\n    Info: .foo\n    Relocations:\n      - Type: R_X86_64_64\n        \
                 Offset: {offset}\n        Symbol: .foo\nSymbols:\n  - Name: .foo\n    Type: STT_SECTION\n    Section: .foo\n"
            ),
        );
        let out = f.link(&[obj.as_os_str(), "-o".as_ref(), f.path("ro.out").as_os_str()]);
        assert_clean_failure(&out, offset);
        assert!(stderr(&out).contains("ro.o"), "{offset}: {}", stderr(&out));
    }
}

/// LLD #46871: GCC's collect2 writes response files in GNU style, escaping
/// spaces in a path with backslashes (`-L/dir\ with\ spaces`); the path
/// must be read as one argument.
#[test]
fn lld_46871_response_file_backslash_escaped_spaces() {
    let Some(f) = Fixture::new(&["llvm-mc", "llvm-ar"]) else { return };
    let dir = f.path("dir with spaces");
    std::fs::create_dir(&dir).unwrap();
    let foo = f.asm("foo", ".globl foo\nfoo: ret\n");
    Command::new("llvm-ar").arg("rc").arg(dir.join("libfoo.a")).arg(&foo).checked_output();
    let main = f.asm("main", ".globl _start\n_start: call foo\n");
    let escaped = dir.to_str().unwrap().replace(' ', "\\ ");
    let out = f.path("r.out");
    let rsp = f.write("args.rsp", &format!("-o\n{}\n{}\n-L{escaped}\n-lfoo\n", out.display(), main.display()));
    let mut arg = std::ffi::OsString::from("@");
    arg.push(&rsp);
    f.link_ok(&[arg]);
    assert!(symbol(&out, "foo").is_some());
}

/// LLD #48161: a general-dynamic `R_X86_64_TLSGD` without the call
/// relocation that must follow it made LLD read past the end of the
/// relocation section ("unknown relocation (31)", "invalid symbol index").
/// The link must fail cleanly, naming the symbol.
#[test]
fn lld_48161_lone_tlsgd_relocation_is_diagnosed_cleanly() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let obj = f.asm("gd", ".globl _start\n_start:\n.weak gd\nleaq gd@tlsgd+64(%rip), %rdi\n");
    let out = f.link(&[obj.as_os_str(), "-o".as_ref(), f.path("gd.out").as_os_str()]);
    assert_clean_failure(&out, "lone TLSGD");
    let text = stderr(&out);
    assert!(text.to_lowercase().contains("tlsgd") && text.contains("gd"), "{text}");
    assert!(!text.contains("invalid symbol index") && !text.contains("unknown relocation"), "{text}");
}
