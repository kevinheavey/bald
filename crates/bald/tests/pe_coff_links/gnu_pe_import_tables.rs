//! GNU ld 2.44 PE import tables and SizeOfInitializedData:
//! - a script's own `.idata`, holding only its null descriptor, is an
//!   import-less image's whole import table: no second `.idata`, no empty
//!   `.reloc` header, and no IAT directory entry;
//! - the default layout aligns a dlltool library's lookup table once, after
//!   the null descriptor it adds;
//! - SizeOfInitializedData counts only SEC_DATA output, which script data
//!   statements alone (the ctor lists in `.rdata`) do not give;
//! - a script's `.text` has room for the thunks of a DLL linked directly.

use crate::lld_link_fixture::{Image, u32_at};
use crate::support::{exit_code, gnu_pe_link};
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::P;

const SCRIPT: &str = "SECTIONS
{
  . = SIZEOF_HEADERS;
  . = ALIGN(__section_alignment__);
  .text __image_base__ + __section_alignment__ : { *(.text) }
  .rdata BLOCK(__section_alignment__) : { *(.rdata) LONG (-1); LONG (0); }
  .idata BLOCK(__section_alignment__) :
  {
    KEEP (SORT(*)(.idata$2))
    KEEP (SORT(*)(.idata$3))
    LONG (0); LONG (0); LONG (0); LONG (0); LONG (0);
    . = ALIGN(8);
    KEEP (SORT(*)(.idata$4))
    SORT(*)(.idata$5)
    KEEP (SORT(*)(.idata$6))
    KEEP (SORT(*)(.idata$7))
  }
  .reloc BLOCK(__section_alignment__) : { *(.reloc) }
}
";

fn run(t: &P, program: &str, args: &[&str]) {
    let output = command_in(program, t.dir.path()).args(args).output().unwrap();
    assert!(output.status.success(), "{program} {args:?}: {}", String::from_utf8_lossy(&output.stderr));
}

fn assemble(t: &P, name: &str, source: &str) {
    std::fs::write(t.path(&format!("{name}.s")), source).unwrap();
    run(t, "x86_64-w64-mingw32-as", &[&format!("{name}.s"), "-o", &format!("{name}.o")]);
}

/// SizeOfInitializedData.
fn size_of_initialized_data(image: &Image) -> u32 {
    u32_at(&image.data, image.optional + 8)
}

#[test]
fn gnu_pe_script_idata_is_an_import_less_images_import_table() {
    let Some(t) = P::with_extra_tools(&["x86_64-w64-mingw32-as", "x86_64-w64-mingw32-dlltool"]) else { return };
    std::fs::write(t.path("mini.x"), SCRIPT).unwrap();
    assemble(&t, "s", ".text\n.globl start\nstart: ret\n");
    gnu_pe_link(&t, &["-m", "i386pep", "-e", "start", "-T", "mini.x", "s.o", "-o", "s.exe"]);
    let image = Image::read(&t.path("s.exe"));
    let names: Vec<&[u8]> = image.sections.iter().map(|section| &section.name[..]).collect();
    assert_eq!(names, [&b".text"[..], b".rdata", b".idata"]);
    let idata = image.sections[2].rva;
    assert_eq!(image.directory(1), (idata, 0x18), "import directory");
    assert_eq!(image.directory(12), (0, 0), "IAT directory");
    // `.rdata` holds only data statements; `.idata` counts even so.
    assert_eq!(size_of_initialized_data(&image), 0x200);
}

#[test]
fn gnu_pe_default_layout_aligns_the_lookup_table_once() {
    let Some(t) = P::with_extra_tools(&["x86_64-w64-mingw32-as", "x86_64-w64-mingw32-dlltool"]) else { return };
    std::fs::write(t.path("k.def"), "LIBRARY k.dll\nEXPORTS\nfoo\nbar\n").unwrap();
    run(&t, "x86_64-w64-mingw32-dlltool", &["-d", "k.def", "-l", "libk.a"]);
    assemble(&t, "m", ".text\n.globl start\nstart: call foo\ncall bar\nret\n.data\n.quad start\n");
    gnu_pe_link(&t, &["-m", "i386pep", "-e", "start", "m.o", "libk.a", "-o", "m.exe"]);
    let image = Image::read(&t.path("m.exe"));
    let (size, idata) = image.find(b".idata").map(|section| (section.size, section.rva)).unwrap();
    // ld 2.44: descriptor, null descriptor, lookup table at 0x28, IAT at 0x40.
    assert_eq!(size, 0x74);
    assert_eq!(image.directory(12), (idata + 0x40, 0x18));
    // .data, .idata and .reloc; `.rdata`'s ctor lists are data statements.
    assert_eq!(size_of_initialized_data(&image), 0x600);
}

/// Bald makes the import thunks of a DLL given as an input. They follow a
/// script's `.text` and must count in its size: past a page they ran over
/// `.data`. The script skips the first `.rdata`, whose pseudo relocations
/// then belong to the second.
#[test]
fn gnu_pe_script_text_holds_the_import_thunks() {
    let Some(t) = P::with_extra_tools(&["x86_64-w64-mingw32-gcc"]) else { return };
    const COUNT: usize = 700;
    let each = |line: &dyn Fn(usize) -> String| (0..COUNT).map(line).collect::<String>();
    let dll = each(&|i| format!("int f{i}(void) {{ return {i} & 1; }}\n"));
    std::fs::write(t.path("dll.c"), dll).unwrap();
    let calls = each(&|i| format!(" sum += f{i}();\n"));
    let declarations = each(&|i| format!("int f{i}(void);\n"));
    let user =
        format!("{declarations}int kept = 5;\nint start(void) {{ int sum = 0;\n{calls} return sum / 10 + kept; }}\n");
    std::fs::write(t.path("user.c"), user).unwrap();
    for name in ["dll", "user"] {
        run(&t, "x86_64-w64-mingw32-gcc", &["-O1", "-c", &format!("{name}.c"), "-o", &format!("{name}.o")]);
    }
    let rdata = |only: &str| {
        format!("  .rdata BLOCK(__section_alignment__) : {only} {{ *(.rdata) *(.rdata_runtime_pseudo_reloc) }}\n")
    };
    let data = "  .data BLOCK(__section_alignment__) : { *(.data) }\n";
    let script = SCRIPT.replace("  .rdata ", &format!("{data}{}  .rdata ", rdata("ONLY_IF_RW")));
    std::fs::write(t.path("thunks.x"), script).unwrap();
    gnu_pe_link(&t, &["-m", "i386pep", "-shared", "-e", "0", "dll.o", "-o", "dll.dll"]);
    gnu_pe_link(&t, &["-m", "i386pep", "-e", "start", "-T", "thunks.x", "user.o", "dll.dll", "-o", "user.exe"]);
    if let Some(code) = exit_code(&t.path("user.exe")) {
        assert_eq!(code, 40);
    }
}
