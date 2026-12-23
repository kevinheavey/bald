//! What an ARM64 branch-extension island must keep clear of: slots a patch
//! grows into, a linker script's packing, merged sections' raw sizes, common
//! symbols, and an ARM64EC image's code map.

use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, PeCommand, arm64_veneer_target, pe_section, read_at_rva, readobj, run};
use std::path::{Path, PathBuf};
use std::process::Command;

const TARGET: &str = "aarch64-pc-windows-msvc";
/// Past a conditional branch's 1 MiB reach.
const FAR: &str = ".space 0x110000\n";

fn link(t: &P, image: &Path, inputs: &[&PathBuf]) -> Command {
    let mut command = t.as_lld_link();
    command
        .args(["/entry:start", "/subsystem:console", "/nodefaultlib"])
        .path_arg("/out", image)
        .args(inputs)
        .env("BALD_CACHE", "0");
    command
}

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

/// The first word a B.cond, CBZ, CBNZ or TBZ in `section` reaches, through its
/// thunk if it has one. The branch is the word after `marker`.
fn reached(image: &Path, section: &[u8], marker: u32) -> u32 {
    let (rva, code) = pe_section(image, section);
    let at = (0..code.len() - 4).step_by(4).find(|&at| word(&code, at) == marker).expect("marker") + 4;
    let branch = word(&code, at);
    let short = branch & 0x7e00_0000 == 0x3600_0000;
    let offset = i64::from(if short { (branch << 13) as i32 >> 18 } else { (branch << 8) as i32 >> 13 }) * 4;
    let to = usize::try_from(at as i64 + offset).unwrap();
    if word(&code, to) & 0x9f00_001f != 0x9000_0010 {
        return word(&code, to);
    }
    assert_eq!(word(&code, to + 8), 0xd61f_0200, "a whole thunk: br x16");
    word(&read_at_rva(image, arm64_veneer_target(rva, &code, to), 4), 0)
}

/// `movz x18, #id`, ahead of each branch, and `movz x17, #id`, at its target.
const fn marker(id: u32) -> u32 {
    0xd280_0012 | id << 5
}
const fn target(id: u32) -> u32 {
    0xd280_0011 | id << 5
}

/// A patch may grow a section over its slot, so a thunk other objects share
/// lies past the slot.
#[test]
fn a_patched_section_does_not_grow_over_a_shared_thunk() {
    let Some(t) = P::with_tools() else { return };
    let owner =
        |name: &str, body: &str| t.assemble(name, TARGET, &format!(".text\n.globl owner\nowner:\n{body} ret\n"));
    let before = owner("before", " cmp w0, #99\n b.eq far\n add w0, w0, #1\n");
    let after = owner("after", &format!(" add w0, w0, #1\n{}", " nop\n".repeat(6)));
    let user = t.assemble("user", TARGET, ".text\n.globl start\nstart: bl owner\n movz x18, #1\n b.eq far\n ret\n");
    let far = t.assemble("far", TARGET, &format!(".text\n{FAR}.globl far\nfar: movz x17, #1\n ret\n"));
    let (input, image) = (t.path("owner.obj"), t.path("patched.exe"));
    let mut log = String::new();
    for object in [&before, &after] {
        std::fs::copy(object, &input).unwrap();
        let mut command = link(&t, &image, &[&input, &user, &far]);
        let output = command.args(["/incremental", "--stats"]).env("BALD_CACHE", t.path("cache")).output().unwrap();
        log = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(output.status.success(), "{log}");
        assert_eq!(reached(&image, b".text", marker(1)), target(1));
    }
    assert!(log.contains("patch-link:"), "the edit is patched in place: {log}");
}

/// TBZ reaches 32 KiB. A thunk past a large section's slot would be too far:
/// it follows the section itself, and an edit then links in full.
#[test]
fn a_short_branch_reaches_its_thunk_in_a_large_section() {
    let Some(t) = P::with_tools() else { return };
    let owner = |name: &str, size: u32| {
        t.assemble(
            name,
            TARGET,
            &format!(".text\n.globl start\nstart: movz x18, #1\n tbz w0, #0, far\n.space {size}\n ret\n"),
        )
    };
    let (before, after) = (owner("before", 0x7800), owner("after", 0x7900));
    let far = t.assemble("far", TARGET, &format!(".text\n{FAR}.globl far\nfar: movz x17, #1\n ret\n"));
    let (input, image) = (t.path("owner.obj"), t.path("large.exe"));
    for object in [&before, &after] {
        std::fs::copy(object, &input).unwrap();
        run(link(&t, &image, &[&input, &far]).arg("/incremental").env("BALD_CACHE", t.path("cache")));
        assert_eq!(reached(&image, b".text", marker(1)), target(1));
    }
}

/// A script packs its inputs again after the islands are placed.
#[test]
fn a_linker_script_keeps_the_islands_room() {
    let Some(t) = P::with_tools() else { return };
    let triple = "aarch64-w64-windows-gnu";
    let first = t.assemble("first", triple, ".text\n.globl start\nstart: movz x18, #1\n cbz x0, far\n ret\n");
    let next = t.assemble("next", triple, &format!(".text\n movz x18, #2\n cbz x0, near\nnear: movz x17, #2\n{FAR}"));
    let far = t.assemble("far", triple, ".text\n.globl far\nfar: movz x17, #1\n ret\n");
    let script = t.path("pack.ld");
    std::fs::write(
        &script,
        "SECTIONS { . = __image_base__ + __section_alignment__; .text : { *(.text*) } .reloc : { *(.reloc) } }",
    )
    .unwrap();
    let image = t.path("script.exe");
    run(Command::new(bald_as(t.dir.path(), "aarch64-w64-mingw32-ld"))
        .args(["--no-fork", "-m", "arm64pe", "-e", "start", "-T"])
        .arg(&script)
        .arg("-o")
        .arg(&image)
        .args([&first, &next, &far])
        .env("BALD_CACHE", "0"));
    for id in [1, 2] {
        assert_eq!(reached(&image, b".text", marker(id)), target(id));
    }
}

/// Islands grow the raw data of a section `/merge` filled, not only its size.
#[test]
fn a_merged_section_stays_whole_in_the_file() {
    let Some(t) = P::with_tools() else { return };
    let source = format!(
        ".text\n.globl start\nstart: ret\n.section foo$0,\"xr\"\n movz x18, #1\n cbz x0, far\n ret\n\
         .section foo$5,\"xr\"\n{FAR}far: movz x17, #1\n ret\n.section bar,\"xr\"\n.space 0x3e0\n movz x17, #9\n"
    );
    let object = t.assemble("merged", TARGET, &source);
    let image = t.path("merged.exe");
    run(link(&t, &image, &[&object]).args(["/merge:bar=foo", "/opt:noref"]));
    assert_eq!(reached(&image, b"foo", marker(1)), target(1));
    let (_, code) = pe_section(&image, b"foo");
    let last = (0..code.len() - 3).step_by(4).rev().map(|at| word(&code, at)).find(|&word| word != 0);
    assert_eq!(last, Some(target(9)), "bar's last word is in the file");
}

/// Commons in the output section that gets the islands move with the rest.
#[test]
fn commons_move_with_the_data_before_them() {
    let Some(t) = P::with_tools() else { return };
    let source = format!(
        ".section .text$a,\"xr\"\n.globl start\nstart: cbz x0, far\n adrp x8, common\n adrp x9, last\n ret\n\
         .section .text$z,\"xr\"\n{FAR}far: ret\n.data\n.long 1, 2, 3\n.globl last\nlast: .long 4\n.comm common, 4, 2\n"
    );
    let object = t.assemble("commons", TARGET, &source);
    let (image, map) = (t.path("commons.exe"), t.path("commons.map"));
    run(link(&t, &image, &[&object]).args(["/merge:.data=.text", "/section:.text,erw"]).path_arg("/map", &map));
    let map = std::fs::read_to_string(&map).unwrap();
    let address = |name: &str| {
        let line = map.lines().find(|line| line.split_whitespace().nth(1) == Some(name)).expect("in the map");
        u64::from_str_radix(line.split_whitespace().nth(2).unwrap(), 16).unwrap()
    };
    assert!(address("common") >= address("last") + 4, "{map}");
}

/// Every island takes the code range of the code it follows, however many
/// there are: this code is ARM64EC throughout.
#[test]
fn arm64ec_islands_belong_to_the_code_they_follow() {
    let Some(t) = P::with_tools() else { return };
    let source = "\
.section .text$000,\"xr\"\n.globl start\nstart: tbz w0, #0, e0\nret\n\
.section foo$6050,\"xr\"\n.p2align 2\n.globl e0\ne0: tbz w0, #0, start\nret\n.space 20480\n\
.section .text$7441,\"xr\"\n.p2align 2\n.globl e1\ne1: tbz w0, #0, start\nret\n.space 28672\n";
    let object = t.assemble("ec", "arm64ec-pc-windows-msvc", source);
    let config = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/pe_upstream/lld/fixtures/lld/test/COFF/Inputs/loadconfig-arm64ec.s"),
    )
    .unwrap();
    let config = t.assemble("config", "arm64ec-pc-windows-msvc", &config);
    let image = t.path("ec.exe");
    run(link(&t, &image, &[&object, &config]).args(["/machine:arm64ec", "/opt:noref,noicf"]));
    let config = readobj(&["--coff-load-config"], &image);
    let map = config.split("CodeMap [").nth(1).unwrap().split(']').next().unwrap();
    assert!(map.contains("ARM64EC"), "{config}");
    assert!(!map.lines().any(|line| line.trim_end().ends_with("ARM64")), "{map}");
}
