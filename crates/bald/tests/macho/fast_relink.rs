//! Scratch links use the same file name as the relink: the ad-hoc signature
//! names the file.

use bald_binary_read::endian::{ByteOrder, Le};
#[cfg(unix)]
use bald_test_support_coarse_mount::CoarseMount;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{c_str, chained_imports, load_commands};
use bald_test_support_macho::macho::{
    Md, Sdk, assert_success, can_execute_macho, exports_text, have_tools, link_command, nm_with, objdump, run,
};
#[cfg(unix)]
use bald_test_support_output_edits::coarse_times_prove_the_output;
use bald_test_support_output_edits::flip_byte_keeping_mtime;
use std::path::{Path, PathBuf};
use std::process::Command;

const MAIN: &str = r#"
int printf(const char *, ...);
int scale(int x);
int offset(int x);
int main(int argc, char **argv) {
    printf("%d\n", offset(scale(argc + 40)));
    return 0;
}
"#;

const CALL_F: &str = "int printf(const char *, ...);\nint f(int);\n\
         int main(int argc, char **argv) { printf(\"%d\\n\", f(argc)); return 0; }\n";

/// Changing `add` changes one instruction's immediate, never a size.
fn scale(add: u32) -> String {
    format!("int scale(int x) {{ return x * 3 + {add}; }}\n")
}

fn offset(by: u32) -> String {
    format!("int offset(int x) {{ return x - {by}; }}\n")
}

struct Project {
    t: Md,
    sdk: Sdk,
}

impl Project {
    /// A project linking against the SDK, or where none is installed a
    /// stand-in libSystem: its sources declare what they call rather than
    /// include it.
    fn new() -> Option<Self> {
        if !have_tools() {
            eprintln!("skipping: arm64 toolchain unavailable");
            return None;
        }
        Some(Self { t: Md::new(), sdk: Sdk::or_stand_in() })
    }

    /// A project that needs the installed SDK: against the stand-in these
    /// relinks fall back to full links (see each caller).
    fn with_sdk() -> Option<Self> {
        let p = Self::new()?;
        if Sdk::probe().is_none() {
            eprintln!("skipping: no macOS SDK (xcrun --show-sdk-path); the stand-in does not patch here");
            return None;
        }
        Some(p)
    }

    /// Compile `src` to `name` (a `.c`), with a debug map's worth of DWARF.
    fn object(&self, name: &str, src: &str) -> PathBuf {
        self.t.cc_with(name, src, &["-g", "-O1"])
    }

    fn main_and_scale(&self) -> [PathBuf; 2] {
        [self.object("main.c", MAIN), self.object("scale.c", &scale(1))]
    }

    fn original_objects(&self) -> [PathBuf; 3] {
        let [main, scale] = self.main_and_scale();
        [main, scale, self.object("offset.c", &offset(2))]
    }

    fn offset_archive(&self, source: &str) -> PathBuf {
        self.archive("liboffset.a", &[&self.object("offset.c", source)])
    }

    /// Simulate a rebuild with a fresh timestamp for the edited source.
    fn rebuild(&self, name: &str, src: &str) -> PathBuf {
        self.settle();
        self.object(name, src)
    }

    /// `ar` the objects, replacing any previous archive.
    fn archive(&self, name: &str, members: &[&Path]) -> PathBuf {
        let _ = std::fs::remove_file(self.t.path(name));
        self.t.archive(name, members)
    }

    /// Build an SDK link with libSystem before the input objects. Keep the
    /// explicit deployment target for tests of chained fixups.
    fn app_command(&self, flags: &[&str], version: Option<&str>, output: &Path, inputs: &[&Path]) -> Command {
        let mut command = link_command();
        command.args(flags).args(["-arch", "arm64"]);
        if let Some(version) = version {
            command.args(["-platform_version", "macos", version, version]);
        }
        command.arg("-syslibroot").arg(&self.sdk.path).arg("-lSystem").output_file(output).args(inputs);
        command
    }

    /// Link `inputs` to `dir/app` and return its path and bald's stderr.
    /// `cache` false links from scratch.
    fn link(&self, dir: &str, inputs: &[&Path], cache: bool) -> (PathBuf, String) {
        let dir = self.t.path(dir);
        std::fs::create_dir_all(&dir).unwrap();
        let out = dir.join("app");
        let mut command = self.app_command(&["--no-fork", "--stats"], None, &out, inputs);
        let stats = link_stats(&mut command, cache.then(|| self.t.path("relink-cache")), "bald");
        (out, stats)
    }

    /// Relink `inputs` through the cache, and check the output against a
    /// scratch link and, where it runs, against `expect`.
    fn relink(&self, inputs: &[&Path], expect: &str) -> String {
        let (out, stats) = self.link("cached", inputs, true);
        let (scratch, _) = self.link("scratch", inputs, false);
        assert!(
            std::fs::read(&out).unwrap() == std::fs::read(&scratch).unwrap(),
            "the relinked output differs from a scratch link:\n{stats}"
        );
        verify_signature(&out, &["-v"]);
        if can_execute_macho() {
            let run = run(&out);
            assert_eq!(String::from_utf8_lossy(&run.stdout), expect, "{run:?}");
        }
        stats
    }

    /// Link incrementally and check how the linker handled the edit.
    #[track_caller]
    fn expect_patch(&self, inputs: &[&Path], chained: bool) -> PathBuf {
        let (out, stats) = link_incremental(self, inputs, chained);
        assert!(patched(&stats), "{stats}");
        out
    }

    #[track_caller]
    fn expect_no_patch(&self, inputs: &[&Path], chained: bool) -> PathBuf {
        let (out, stats) = link_incremental(self, inputs, chained);
        assert!(!patched(&stats), "{stats}");
        out
    }

    /// Bump an input's timestamp past the cached one, as a rebuild would.
    fn settle(&self) {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

#[track_caller]
fn check_stdout(out: &Path, expected: &str) {
    if can_execute_macho() {
        assert_eq!(String::from_utf8_lossy(&run(out).stdout), expected);
    }
}

const INCREMENTAL: &[&str] = &["--incremental", "--no-fork", "--stats"];

#[track_caller]
fn verify_signature(out: &Path, flags: &[&str]) {
    if let Ok(verify) = Command::new("codesign").args(flags).arg(out).output() {
        assert!(verify.status.success(), "{verify:?}");
    }
}

#[track_caller]
fn link_stats(command: &mut Command, cache: Option<PathBuf>, label: &str) -> String {
    let result = command.env("BALD_CACHE", cache.as_deref().unwrap_or(Path::new("0"))).checked_as(label);
    String::from_utf8_lossy(&result.stderr).into_owned()
}

/// Use the same output basename with and without the cache: it is part of
/// the ad-hoc signature. Here the inputs precede the output option.
#[track_caller]
fn link_image(command: &mut Command, out: PathBuf, cache: Option<PathBuf>, label: &str) -> (PathBuf, String) {
    std::fs::create_dir_all(out.parent().unwrap()).unwrap();
    let stats = link_stats(command.output_file(&out), cache, label);
    (out, stats)
}

fn incremental_dylib(install: &str, version: &str) -> Command {
    let mut command = Command::new(bald_test_support_base::bald_executable());
    command.args(INCREMENTAL).args(["-dylib", "-install_name", install, "-arch", "arm64"]).args([
        "-platform_version",
        "macos",
        version,
        version,
    ]);
    command
}

fn patched(stats: &str) -> bool {
    stats.contains("patch-link")
}

/// A personality defined beside its handler is named by section in clang's
/// compact-unwind record. Patching must keep its index, as a full link does.
#[test]
fn incremental_local_personalities_keep_their_unwind_indices() {
    use bald_test_support_macho::macho::{have_clangxx, sym_addr};

    bald_test_support_host_tools::skip_unless!(have_tools() && have_clangxx());
    for chained in [false, true] {
        let t = Md::new();
        let link = |cached: bool, object: &Path| {
            let dir = t.path(if cached { "cached" } else { "scratch" });
            let version = if chained { "14" } else { "11" };
            let mut cmd = incremental_dylib("/usr/lib/personality.dylib", version);
            cmd.args(["-undefined", "dynamic_lookup"]).arg(object);
            link_image(&mut cmd, dir.join("personality.dylib"), cached.then(|| t.path("cache")), "personality relink")
        };
        let encoding = |image: &Path, symbol: &str| {
            let user = sym_addr(image, symbol);
            let text = objdump(&["--macho", "--unwind-info"], image);
            text.lines()
                .find_map(|line| {
                    let (_, values) = line.split_once("function offset=0x")?;
                    let (address, encoding) = values.split_once(", encoding=0x")?;
                    (u64::from_str_radix(address, 16).ok()? == user).then(|| u32::from_str_radix(encoding, 16).unwrap())
                })
                .unwrap_or_else(|| panic!("no user unwind entry: {text}"))
        };
        for (index, body) in
            ["return 1;", "return 2;", "volatile int y = x; return y + 3;", "return 4;"].into_iter().enumerate()
        {
            let object = t.compile(
                &["clang++", "-target", "arm64-apple-macos11"],
                "personality.cpp",
                &format!(
                    "extern \"C\" int __gxx_personality_v0(int,int,unsigned long,void*,void*) {{ return 0; }}\n\
                     void may_throw(int);\n\
                     int user(int x) {{ try {{ may_throw(x); }} catch (int i) {{ return i; }} {body} }}\n\
                     int other(int x) {{ try {{ may_throw(x + 1); }} catch (int i) {{ return i + 1; }} {body} }}\n"
                ),
                &["-O2"],
            );
            let relocations = objdump(&["--macho", "--reloc"], &object);
            let compact = relocations.split("(__LD,__compact_unwind)").nth(1).unwrap();
            assert!(
                compact.lines().any(|line| {
                    let words: Vec<_> = line.split_whitespace().collect();
                    words
                        .first()
                        .and_then(|address| u32::from_str_radix(address, 16).ok())
                        .is_some_and(|address| address % 32 == 16)
                        && words.windows(2).any(|pair| pair == ["False", "UNSIGND"])
                }),
                "fixture must name its personality by section"
            );
            let (output, stats) = link(true, &object);
            if index > 0 {
                assert!(patched(&stats), "{stats}");
            }
            let (scratch, _) = link(false, &object);
            let symbols = ["__Z4useri", "__Z5otheri"];
            let encodings = symbols.map(|symbol| encoding(&output, symbol));
            for (symbol, patched_encoding) in symbols.into_iter().zip(encodings) {
                assert_eq!(patched_encoding & 0x3000_0000, 0x1000_0000, "{stats}");
                assert_eq!(patched_encoding & 0xff00_0000, encoding(&scratch, symbol) & 0xff00_0000);
            }
            let (_, stats) = link(true, &object);
            assert!(stats.contains("null-link"), "{stats}");
            assert_eq!(symbols.map(|symbol| encoding(&output, symbol)), encodings);
        }
    }
}

#[test]
fn same_size_edits_patch_loose_objects_and_archive_members() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o] = p.main_and_scale();
    let lib = p.offset_archive(&offset(2));
    // (1 + 40) * 3 + 1 - 2
    p.relink(&[&main, &scale_o, &lib], "122\n");
    let scale_o = p.rebuild("scale.c", &scale(5));
    let stats = p.relink(&[&main, &scale_o, &lib], "126\n");
    assert!(patched(&stats), "a same-size object edit should patch:\n{stats}");
    p.settle();
    let lib = p.offset_archive(&offset(7));
    let stats = p.relink(&[&main, &scale_o, &lib], "121\n");
    assert!(patched(&stats), "a same-size member edit should patch:\n{stats}");
}

/// An image whose far branches go through thunks keeps its islands
/// through same-size edits to the functions around one: the patch matches
/// a scratch link, thunks and routed branches included.
#[test]
fn same_size_edits_patch_images_with_branch_thunks() {
    let Some(p) = Project::with_sdk() else { return };
    let far = |main: u32, helper: u32| {
        format!(
            r"
.text
.globl _main
.p2align 2
_main:
  stp x29, x30, [sp, #-16]!
  bl _far
  bl _far
  mov w1, #{main}
  mov w0, #0
  ldp x29, x30, [sp], #16
  ret
.zerofill __DATA,__bss,_gap,0x8000000
.section __FAR,__text,regular,pure_instructions
.globl _far
.p2align 2
_far:
  b _helper
.text
.globl _helper
.p2align 2
_helper:
  mov w2, #{helper}
  ret
.subsections_via_symbols
"
        )
    };
    let object = |main, helper| p.t.cc("far.s", &far(main, helper));
    let first = object(1, 2);
    let (out, stats) = p.link("cached", &[&first], true);
    assert!(!patched(&stats), "{stats}");
    assert!(std::fs::metadata(&out).unwrap().len() < 1 << 26, "the gap must take no file space");
    for (main, helper) in [(3, 2), (3, 4)] {
        p.settle();
        let edited = object(main, helper);
        let stats = p.relink(&[&edited], "");
        assert!(patched(&stats), "a same-size edit beside thunks should patch:\n{stats}");
    }
}

#[test]
fn size_and_string_edits_link_in_full() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    p.relink(&[&main, &scale_o, &offset_o], "122\n");
    let grown = p.rebuild("scale.c", "int scale(int x) { return x * 3 + 1 + (x > 9 ? x / 7 : 0); }\n");
    let stats = p.relink(&[&main, &grown, &offset_o], "127\n");
    assert!(!patched(&stats), "a grown function must not patch:\n{stats}");
    let main = p.rebuild("main.c", &MAIN.replace("%d\\n", "%d!\\n"));
    let stats = p.relink(&[&main, &grown, &offset_o], "127!\n");
    assert!(!patched(&stats), "a string edit must not patch:\n{stats}");
}

#[test]
fn renamed_inputs_patch_and_update_the_debug_map() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let offset_o = p.object("offset.c", &offset(2));
    // A build tool's objects for one unit, renamed every build keeping
    // their length, as rustc names codegen units.
    let unit = |name: &str, add| renamed_object(&p, name, "scale.c", &scale(add));
    let scale_a = unit("scale_a.o", 1);
    p.relink(&[&main, &scale_a, &offset_o], "122\n");
    p.settle();
    let scale_b = unit("scale_b.o", 5);
    std::fs::remove_file(&scale_a).unwrap();
    let stats = p.relink(&[&main, &scale_b, &offset_o], "126\n");
    assert!(patched(&stats), "a renamed, edited object should patch:\n{stats}");
    let map = nm_with(&["-a"], &p.t.path("cached/app"));
    assert!(map.contains("scale_b.o") && !map.contains("scale_a.o"), "{map}");
    // The next patch finds the names where the last one recorded them.
    p.settle();
    let scale_c = unit("scale_c.o", 7);
    std::fs::remove_file(&scale_b).unwrap();
    let stats = p.relink(&[&main, &scale_c, &offset_o], "128\n");
    assert!(patched(&stats), "a second rename should patch:\n{stats}");
    let map = nm_with(&["-a"], &p.t.path("cached/app"));
    assert!(map.contains("scale_c.o") && !map.contains("scale_b.o"), "{map}");
}

#[test]
fn a_missing_snapshot_links_in_full() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    p.relink(&[&main, &scale_o, &offset_o], "122\n");
    std::fs::remove_file(p.t.path("relink-cache.macho-patch")).unwrap();
    let scale_o = p.rebuild("scale.c", &scale(5));
    let stats = p.relink(&[&main, &scale_o, &offset_o], "126\n");
    assert!(!patched(&stats), "{stats}");
    // The full link records a new snapshot, so the next edit patches.
    let scale_o = p.rebuild("scale.c", &scale(9));
    let stats = p.relink(&[&main, &scale_o, &offset_o], "130\n");
    assert!(patched(&stats), "{stats}");
}

#[test]
fn output_edits_that_restore_the_mtime_link_in_full() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    p.relink(&[&main, &scale_o, &offset_o], "122\n");
    let stats = p.relink(&[&main, &scale_o, &offset_o], "122\n");
    assert!(stats.contains("null-link"), "{stats}");
    flip_byte_keeping_mtime(&p.t.path("cached/app"), |length| length / 2);
    let stats = p.relink(&[&main, &scale_o, &offset_o], "122\n");
    assert!(!stats.contains("null-link") && !patched(&stats), "{stats}");
}

#[test]
fn incremental_images_keep_room_and_run() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    let out = p.t.path("app");
    p.app_command(&["--incremental"], None, &out, &[&main, &scale_o, &offset_o])
        .env("BALD_CACHE", "0")
        .checked_as("bald --incremental");
    verify_signature(&out, &["-v", "--strict"]);
    // Each code atom has a slot, and __text a reserve past its last slot.
    let text = bald_test_support_macho::image::section_size(&out, "__text");
    assert!(text >= 16 << 10, "__text holds no reserve: {text} bytes");
    check_stdout(&out, "122\n");
}

/// Room for a 2 GiB zero-filled array to grow took the data after it past
/// the 4 GiB an ADRP reaches.
#[test]
fn huge_zero_filled_data_links_without_incremental_room() {
    let Some(p) = Project::new() else { return };
    let source = "static char far[1ul << 31];\n\
         static int past __attribute__((section(\"__LATE,__bss,zerofill\")));\n\
         int main(int argc, char **argv) { far[argc] = 1; past += argc; return far[past]; }\n";
    let (_, stats) = link_incremental(&p, &[&p.object("main.c", source)], true);
    assert!(stats.contains("too large to keep incremental room"), "{stats}");
}

/// The empty sections reserved for a patch's first static or constant took
/// the image past the 255 sections a symbol can number. So did the stubs and
/// GOT that an image of 254 or 255 sections kept without using either.
#[test]
fn incremental_images_of_nearly_255_sections_link() {
    let Some(p) = Project::new() else { return };
    // Clang takes no more than 255 sections in one object.
    let source = |range: std::ops::Range<u32>| {
        range
            .map(|i| format!("__attribute__((used, section(\"__DATA,__d{i}\"))) int d{i} = {i};\n"))
            .collect::<String>()
    };
    let first = p.object("first.c", &(source(0..120) + "int main(void) { return d1; }\n"));
    for end in [250, 253] {
        let second = p.object(&format!("second{end}.c"), &source(120..end));
        let (out, _) = link_incremental(&p, &[&first, &second], true);
        let last = format!("(__DATA,__d{0}) external _d{0}", end - 1);
        assert!(nm_with(&["-m"], &out).contains(&last), "{last}");
    }
}

#[test]
fn incremental_links_record_where_every_name_is() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    let out = p.t.path("app");
    let cache = p.t.path("cache");
    p.app_command(&["--incremental", "--no-fork"], None, &out, &[&main, &scale_o, &offset_o])
        .env("BALD_CACHE", &cache)
        .checked_as("bald --incremental");
    let bytes = std::fs::read(bald_macho_incr_state::path_beside(&cache)).unwrap();
    let state = bald_test_support_par::par(|par| bald_macho_incr_state::StateView::parse(par, &bytes)).unwrap();
    // Every external the image defines is recorded at its address.
    for line in nm_with(&["-P", "-g", "--defined-only"], &out).lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let (name, address) = (fields[0], u64::from_str_radix(fields[2], 16).unwrap());
        if name == "__mh_execute_header" {
            continue;
        }
        let global = state.global(name).unwrap_or_else(|| panic!("{name} unrecorded"));
        assert_eq!(global.addr, address, "{name}");
    }
    // Each object's function is a pinned atom inside its section.
    let names: Vec<&str> = (0..state.object_count()).map(|i| state.object_name(i)).collect();
    let scale_index = names.iter().position(|name| name.ends_with("scale.o")).unwrap();
    let atom = state.atoms(scale_index).next().unwrap();
    let section = state.section(atom.out_sec as usize);
    assert_eq!(section.sectname, "__text");
    assert!(atom.pinned && atom.slot > atom.size, "{:?}", (atom.size, atom.slot));
    assert!(atom.addr >= section.addr && atom.addr + atom.slot <= section.addr + section.cursor);
    assert!(section.cursor < section.size, "no reserve past the cursor");
    assert_eq!(state.global("_scale").unwrap().addr, atom.addr);
    assert!(state.import("_printf").is_some_and(|import| import.stub().is_some()));
}

/// Link `inputs` incrementally to `dir/app`, with chained fixups (a macOS
/// 14 target) or classic dyld opcodes (no platform version).
fn link_incremental(p: &Project, inputs: &[&Path], chained: bool) -> (PathBuf, String) {
    link_incremental_with(p, inputs, chained, &[])
}

/// [`link_incremental`] with `extra` arguments.
fn link_incremental_with(p: &Project, inputs: &[&Path], chained: bool, extra: &[&str]) -> (PathBuf, String) {
    let out = p.t.path("inc/app");
    std::fs::create_dir_all(p.t.path("inc")).unwrap();
    let mut command = p.app_command(INCREMENTAL, chained.then_some("14.0"), &out, inputs);
    let stats = link_stats(command.args(extra), Some(p.t.path("inc-cache")), "bald --incremental");
    verify_signature(&out, &["-v", "--strict"]);
    (out, stats)
}

/// A full link refuses an FDE that describes code outside every section of
/// its object. A patch wrote one that pointed outside the image.
#[test]
fn an_edited_frame_outside_every_section_is_refused() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", "int f(void);\nint main(void) { return f(); }\n");
    // `pc_begin` is a stored distance, with no relocation.
    let frames = |distance: i64| {
        format!(
            ".text\n.globl _f\n.p2align 2\n_f: mov w0, #1\nret\n\
             .section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support\n.p2align 3\n\
             .long 16, 0\n.byte 1\n.asciz \"zR\"\n.byte 1, 0x78, 30, 1, 0x10\n.space 3\n\
             .long 28, 24\n.quad {distance}, 8\n.byte 0\n.space 7\n"
        )
    };
    let object = p.t.cc("f.s", &frames(-36));
    link_incremental(&p, &[&main, &object], true);
    p.settle();
    let object = p.t.cc("f.s", &frames(0x7fff_0000));
    let mut command = p.app_command(INCREMENTAL, Some("14.0"), &p.t.path("inc/app"), &[&main, &object]);
    let result = command.env("BALD_CACHE", p.t.path("inc-cache")).output().unwrap();
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success() && stderr.contains("outside every section"), "{stderr}");
}

/// ld64's `-stats` and `-print_statistics` only report, as `--stats` does:
/// adding one to an unchanged link leaves it a null link.
#[test]
fn ld64_statistics_options_keep_a_null_relink() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    let link = |extra: &[&str]| {
        let mut command = p.app_command(&["--no-fork"], None, &p.t.path("app"), &[&main, &scale_o, &offset_o]);
        link_stats(command.args(extra), Some(p.t.path("stats-cache")), "bald")
    };
    link(&[]);
    for stats in ["-stats", "-print_statistics"] {
        let report = link(&[stats]);
        assert!(report.contains("null-link"), "{stats}:\n{report}");
    }
}

/// rustc deletes its objects as soon as the link returns, before the
/// lingering child that records the incremental state has checked them.
/// A deleted input still holds the bytes the link read, so the state is
/// recorded, and the next build's renamed objects, one of them edited,
/// patch.
#[test]
fn incremental_state_survives_inputs_deleted_after_the_link() {
    let Some(p) = Project::new() else { return };
    let units = p.t.path("units");
    std::fs::create_dir_all(&units).unwrap();
    let unit = |source: &Path, name: &str, generation: &str| {
        let path = units.join(format!("a-1234abcd.{name}.{generation}.rcgu.o"));
        std::fs::copy(source, &path).unwrap();
        path
    };
    let main_o = p.object("main.c", MAIN);
    let offset_o = p.object("offset.c", &offset(2));
    let scale_o = p.object("scale.c", &scale(1));
    // Data enough that the child is still at work when the objects go.
    let data_o = p.t.cc("data.s", ".section __DATA,__data\n.globl _bulk\n_bulk: .fill 33554432,1,7\n");
    let link = |inputs: &[&Path], fork: bool| {
        let mut command = link_command();
        command.args(["--incremental", "--stats", "-arch", "arm64"]);
        if !fork {
            command.arg("--no-fork");
        }
        command.arg("-syslibroot").arg(&p.sdk.path).arg("-lSystem").output_file(p.t.path("app"));
        link_stats(command.args(inputs), Some(p.t.path("app-cache")), "bald --incremental")
    };
    let generation = |id: &str, scale: &Path| {
        [unit(&main_o, "main", id), unit(&offset_o, "offset", id), unit(scale, "scale", id), unit(&data_o, "data", id)]
    };
    let first = generation("0aaaaaa", &scale_o);
    link(&first.each_ref().map(PathBuf::as_path), true);
    for object in &first {
        std::fs::remove_file(object).unwrap();
    }
    // The child records the state, then the cache, once the link is
    // written.
    let state = p.t.path("app-cache.macho-incremental");
    let cache = p.t.path("app-cache");
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
    while !(state.exists() && cache.exists()) && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    assert!(state.exists(), "no incremental state was recorded");
    let scale_o = p.rebuild("scale.c", &scale(5));
    let second = generation("0bbbbbb", &scale_o);
    let stats = link(&second.each_ref().map(PathBuf::as_path), false);
    assert!(patched(&stats), "{stats}");
    check_stdout(&p.t.path("app"), "126\n");
}

#[track_caller]
fn check_incremental(p: &Project, inputs: &[&Path], chained: bool, expect: &str, patch: bool) {
    let (out, stats) = link_incremental(p, inputs, chained);
    assert_eq!(patched(&stats), patch, "{expect}: {stats}");
    if can_execute_macho() {
        assert_eq!(String::from_utf8_lossy(&run(&out).stdout), expect, "{stats}");
    }
}

fn incremental_edits_patch(chained: bool) {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    // LLVM 23 aligns the edited conditional's text to 64 bytes. Reserve that
    // alignment initially so this fixture exercises growth within a stable base.
    let scale_o = p.object("scale.c", &format!("__attribute__((aligned(64))) {}", scale(1)));
    let lib = p.offset_archive(&offset(2));
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "122\n", false);
    // A function that grows past its old size, with a new local helper.
    let scale_o = p.rebuild(
        "scale.c",
        "static int helper(int x) { return x * x + 7; }\n\
         int scale(int x) { return x * 3 + 1 + helper(x) + (x > 9 ? x / 7 : 0); }\n",
    );
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "1815\n", true);
    // A new string, and a new import to print it.
    let scale_o = p.rebuild(
        "scale.c",
        "int printf(const char *, ...);\nint scale(int x) { printf(\"scaling %d\\n\", x); return x * 3 + 1; }\n",
    );
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "scaling 41\n122\n", true);
    // Imports the image never had: a call through a new stub, and a
    // function's address loaded through a new GOT entry.
    let scale_o = p.rebuild(
        "scale.c",
        "int putchar(int);\nint puts(const char *);\n\
         int scale(int x) {\n\
             int (*volatile put)(int) = putchar;\n\
             puts(\"new import\");\n\
             put('!');\n\
             put('\\n');\n\
             return x * 3 + 1;\n\
         }\n",
    );
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "new import\n!\n122\n", true);
    // An archive member, shrinking.
    p.settle();
    let lib = p.offset_archive("int offset(int x) { return x; }\n");
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "new import\n!\n124\n", true);
    // A first mutable static, initialised data and a float constant, in
    // sections the incremental image keeps even when no input had them.
    // This leaves puts and putchar unused, whose imports go.
    let scale_o = p.rebuild("scale.c", "static int calls; int scale(int x) { calls += 2; return x + calls; }\n");
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "43\n", true);
    let scale_o = p.rebuild("scale.c", "static int calls; int scale(int x) { calls += 3; return x + calls; }\n");
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "44\n", true);
    let scale_o = p.rebuild(
        "scale.c",
        "static int table[4] = {5, 6, 7, 8};\n\
         static const double k = 2.5;\n\
         int scale(int x) { return (int)(x * k) + table[x % 4]; }\n",
    );
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "108\n", true);
    // Constant pointers: `__DATA,__const` input that the full link puts in
    // `__DATA_CONST,__const`, where the patch must find it too.
    let scale_o = p.rebuild(
        "scale.c",
        "static int a = 1, b = 2;\n\
         static int *const table[2] = {&a, &b};\n\
         int scale(int x) { int *const *volatile t = table; return x + *t[x % 2]; }\n",
    );
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "43\n", true);
}

/// Thread-local variables a patch adds, zero-initialised and not, beside one
/// the image already has.
fn incremental_thread_locals_patch(chained: bool) {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let lib = p.offset_archive("int offset(int x) { return x; }\n");
    let scale_o =
        p.object("scale.c", "static __thread int calls;\nint scale(int x) { calls += 1; return x + calls; }\n");
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "42\n", false);
    let scale_o = p.rebuild(
        "scale.c",
        "static __thread int calls;\n\
         static __thread long total;\n\
         int scale(int x) { calls += 1; total += x; return (int)total * 3 + calls; }\n",
    );
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "124\n", true);
    let scale_o = p.rebuild(
        "scale.c",
        "static __thread int calls;\n\
         static __thread int base = 7;\n\
         int scale(int x) { calls += 1; return x + base + calls; }\n",
    );
    check_incremental(&p, &[&main, &scale_o, &lib], chained, "49\n", true);
}

/// A function unchanged code calls and points at, grown past its slot: it
/// moves, and its old address becomes a thunk that every reference to it
/// shares, so its address stays one.
fn incremental_moved_function_patch(chained: bool) {
    const MAIN: &str = "int printf(const char *, ...);\n\
        int scale(int x);\n\
        int same(void);\n\
        int (*volatile kept)(int) = scale;\n\
        int main(int argc, char **argv) {\n\
            printf(\"%d %d %d\\n\", scale(argc + 40), kept(argc + 40), same());\n\
            return 0;\n\
        }\n";
    // `steps` volatile additions of zero make the function as large as asked.
    let scale = |steps: usize| {
        let mut source = String::from(
            "extern int (*volatile kept)(int);\n\
             int scale(int x) { volatile int a = x * 3 + 1;\n",
        );
        for _ in 0..steps {
            source.push_str("a = a + 0;\n");
        }
        source.push_str("return a; }\nint same(void) { return kept == scale; }\n");
        source
    };
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let expected = "124 124 1\n";
    check_incremental(&p, &[&main, &p.object("scale.c", &scale(0))], chained, expected, false);
    for steps in [80, 200, 1] {
        let scale_o = p.rebuild("scale.c", &scale(steps));
        check_incremental(&p, &[&main, &scale_o], chained, expected, true);
    }
}

#[test]
fn incremental_moved_function_patch_chained_images() {
    incremental_moved_function_patch(true);
}

#[test]
fn incremental_moved_function_patch_classic_images() {
    incremental_moved_function_patch(false);
}

/// rustc deletes its output before every link. The copy bald keeps beside
/// its cache takes the output's place, so the edit still patches, and a
/// relink with nothing changed still skips the link.
#[test]
fn incremental_patches_an_output_the_build_deleted() {
    // The copy kept beside the cache is a clone on macOS and a copy on Linux.
    bald_test_support_host_tools::skip_unless!(
        cfg!(any(target_os = "macos", target_os = "linux")),
        "skipping: no kept copy of an incremental output on this host"
    );
    let Some(p) = Project::with_sdk() else { return };
    let main = p.object("main.c", MAIN);
    let lib = p.offset_archive(&offset(2));
    let scale_o = p.object("scale.c", &scale(1));
    let out = p.expect_no_patch(&[&main, &scale_o, &lib], true);
    p.settle();
    std::fs::remove_file(&out).unwrap();
    let (out, stats) = link_incremental(&p, &[&main, &scale_o, &lib], true);
    assert!(stats.contains("null-link"), "{stats}");
    p.settle();
    // Restoring a clone changed the inode. The null commit must certify
    // that new file too, so an ordinary unchanged link can still reuse it.
    let (_, stats) = link_incremental(&p, &[&main, &scale_o, &lib], true);
    assert!(stats.contains("null-link"), "{stats}");
    p.settle();
    std::fs::remove_file(&out).unwrap();
    let scale_o = p.object("scale.c", &scale(2));
    check_incremental(&p, &[&main, &scale_o, &lib], true, "123\n", true);
}

/// rustc deletes its output before every link, also one without the
/// incremental layout: once a link has seen that, it keeps a copy beside
/// its cache, and each later edit patches from it.
#[test]
fn plain_snapshots_patch_an_output_rustc_deleted() {
    bald_test_support_host_tools::skip_unless!(
        cfg!(target_os = "macos"),
        "skipping: no kept copy of a plain output on this host"
    );
    let Some(p) = Project::with_sdk() else { return };
    // rustc's per-link temporary directory names the link as rustc's.
    let temporary = p.t.path("rustcAb12Cd");
    std::fs::create_dir_all(&temporary).unwrap();
    let unit = |name: &str, src: &str| {
        let object = temporary.join(name);
        std::fs::copy(p.object(name.replace(".o", ".c").as_str(), src), &object).unwrap();
        object
    };
    let main = unit("main.o", MAIN);
    let offset_o = unit("offset.o", &offset(2));
    let scale_o = unit("scale.o", &scale(1));
    let inputs = [&main, &scale_o, &offset_o].map(PathBuf::as_path);
    let (out, stats) = p.link("cached", &inputs, true);
    assert!(!patched(&stats), "{stats}");
    p.settle();
    // The first deletion links in full and keeps a copy from then on.
    std::fs::remove_file(&out).unwrap();
    let (out, stats) = p.link("cached", &inputs, true);
    assert!(!patched(&stats), "{stats}");
    // The copy follows each patch, so the next one starts from it too.
    for (add, expect) in [(5, "126\n"), (7, "128\n")] {
        p.settle();
        std::fs::remove_file(&out).unwrap();
        unit("scale.o", &scale(add));
        let (out, stats) = p.link("cached", &inputs, true);
        assert!(patched(&stats), "{stats}");
        let (scratch, _) = p.link("scratch", &inputs, false);
        assert!(std::fs::read(&out).unwrap() == std::fs::read(&scratch).unwrap(), "{stats}");
        check_stdout(&out, expect);
    }
}

/// A patch leaves Rust's mangled names out of an executable's exports, as
/// the full link does, and still exports a plain name.
#[test]
fn patches_do_not_export_rust_names() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let offset_o = p.object("offset.c", &offset(2));
    let unit = |add: u32, extra: &str| p.object("scale.c", &format!("{extra}\n{}", scale(add)));
    link_incremental(&p, &[&main, &unit(1, ""), &offset_o], true);
    p.settle();
    let extra = "int helper(void) __asm__(\"__RNvCs1_4unit6helper\");\n\
        int helper(void) { return 1; }\nint plain(void) { return 2; }";
    let out = p.expect_patch(&[&main, &unit(5, extra), &offset_o], true);
    let names: Vec<String> = exports(&out).into_iter().map(|(name, _)| name).collect();
    assert!(names.iter().any(|name| name == "_plain"), "{names:?}");
    assert!(!names.iter().any(|name| name.contains("helper")), "{names:?}");
    assert!(defined_externals(&out).iter().any(|(name, _)| name.contains("helper")));
}

/// A strong definition with a mangled Rust name is exported where a dylib
/// exports a weak one, for dyld to call it from the dylib too. Patches left
/// one out that an edit made public.
#[test]
fn patches_export_rust_names_that_override_a_dylibs() {
    let Some(p) = Project::new() else { return };
    let declaration = "int shared(void) __asm__(\"__RNvCs1_4unit6shared\"); int provided(void);\n\
        int keep(void) { return provided(); }";
    let provider = p.object(
        "provider.c",
        "__attribute__((weak)) int shared(void) __asm__(\"__RNvCs1_4unit6shared\");\n\
         int shared(void) { return 0; }\nint provided(void) { return shared(); }",
    );
    let lib = p.t.dylib_ok("libprovider.dylib", &[&provider]);
    let main = p.object("main.c", MAIN);
    let offset_o = p.object("offset.c", &offset(2));
    let unit = |add: u32, extra: &str| p.object("scale.c", &format!("{declaration}\n{extra}\n{}", scale(add)));
    let hidden = "__attribute__((visibility(\"hidden\"))) int shared(void) { return 1; }";
    link_incremental(&p, &[&main, &unit(1, hidden), &offset_o, &lib], true);
    p.settle();
    let public = "int shared(void) { return 1; }\n\
        int other(void) __asm__(\"__RNvCs1_4unit5other\");\nint other(void) { return 3; }";
    let out = p.expect_patch(&[&main, &unit(5, public), &offset_o, &lib], true);
    let names: Vec<String> = exports(&out).into_iter().map(|(name, _)| name).collect();
    assert!(names.iter().any(|name| name.contains("6shared")), "{names:?}");
    assert!(!names.iter().any(|name| name.contains("5other")), "{names:?}");
}

/// A patch that rewrites an atom in place with its pointers elsewhere must
/// still chain the unchanged pointers on its page: walking the chain over the
/// new bytes once lost them, and dyld never fixed them. The tables are
/// mutable so that the compiler loads their pointers rather than folding
/// the calls.
#[test]
fn incremental_keeps_neighbouring_pointers_of_a_rewritten_atom() {
    let Some(p) = Project::new() else { return };
    let main = p.object(
        "main.c",
        "int printf(const char *, ...);\nint a_sum(void);\nint b_sum(void);\n\
         int main(void) { printf(\"%d %d\\n\", a_sum(), b_sum()); return 0; }\n",
    );
    let b = p.object(
        "b.c",
        "int g1(void) { return 10; }\nint g2(void) { return 20; }\n\
         int (*b_table[])(void) = {g1, g2};\n\
         int b_sum(void) { return b_table[0]() + b_table[1](); }\n",
    );
    let a = |pointer_first: bool| {
        let fields = if pointer_first { "int (*f)(void); long x;" } else { "long x; int (*f)(void);" };
        let entries = if pointer_first { "{fa, 1}, {fb, 2}" } else { "{1, fa}, {2, fb}" };
        format!(
            "int fa(void) {{ return 3; }}\nint fb(void) {{ return 4; }}\n\
             struct pair {{ {fields} }};\n\
             struct pair a_table[2] = {{ {entries} }};\n\
             int a_sum(void) {{ return a_table[0].f() + a_table[1].f() + (int)a_table[1].x; }}\n"
        )
    };
    check_incremental(&p, &[&main, &p.object("a.c", &a(true)), &b], true, "9 30\n", false);
    p.settle();
    check_incremental(&p, &[&main, &p.object("a.c", &a(false)), &b], true, "9 30\n", true);
}

/// Weak definitions, as C++ inline functions are, resolve in a patch as in
/// the full link: the first copy in link order wins. A changed object's copy
/// that won keeps winning; one that lost is not placed, and its object's
/// calls reach the winner. Hidden ones, as under -fvisibility=hidden, and
/// exported ones alike: an image that only exports weak names patches.
#[test]
fn incremental_patches_weak_definitions() {
    let main = "int printf(const char *, ...);\nint shared(void);\nint a_fn(void);\n\
                int main(void) { printf(\"%d %d\\n\", shared(), a_fn()); return 0; }\n";
    for hidden in [true, false] {
        let attribute = if hidden { "__attribute__((weak, visibility(\"hidden\")))" } else { "__attribute__((weak))" };
        let a = |add: u32| {
            format!(
                "{attribute} int shared(void) {{ return 1; }}\n\
                 int a_fn(void) {{ return shared() + {add}; }}\n"
            )
        };
        let b = format!("{attribute} int shared(void) {{ return 2; }}\nint b_fn(void) {{ return shared(); }}\n");
        for a_first in [true, false] {
            let Some(p) = Project::new() else { return };
            let (main, b) = (p.object("main.c", main), p.object("b.c", &b));
            let link = |a: &Path| {
                let inputs: [&Path; 3] = if a_first { [&main, a, &b] } else { [&main, &b, a] };
                link_incremental(&p, &inputs, true)
            };
            let winner = if a_first { 1 } else { 2 };
            let (out, stats) = link(&p.object("a.c", &a(10)));
            assert!(!patched(&stats), "{stats}");
            check_stdout(&out, &format!("{winner} {}\n", winner + 10));
            p.settle();
            let (out, stats) = link(&p.object("a.c", &a(20)));
            assert!(patched(&stats), "hidden {hidden}, a first {a_first}: {stats}");
            check_stdout(&out, &format!("{winner} {}\n", winner + 20));
        }
    }
}

/// An archive member the link left out may change what it defines and
/// needs without a full link, while nothing needs what it defines.
#[test]
fn incremental_patches_past_a_changed_unused_member() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    let lib = |extra: &str| {
        let unused = p.object("unused.c", extra);
        p.archive("liboffset.a", &[&offset_o, &unused])
    };
    p.expect_no_patch(&[&main, &scale_o, &lib("int unused_one(void) { return 1; }\n")], true);
    p.settle();
    let lib = lib("int unused_one(void) { return 1; }\nint unused_two(void) { return 2; }\n");
    let scale_o = p.object("scale.c", &scale(3));
    check_incremental(&p, &[&main, &scale_o, &lib], true, "124\n", true);
}

/// A changed object that newly loads a global through the GOT gets a GOT
/// entry holding its address. Without one, the load once read the global's
/// value as its address.
#[test]
fn incremental_gives_a_new_got_load_its_entry() {
    let Some(p) = Project::new() else { return };
    let main = p.object(
        "main.c",
        "int printf(const char *, ...);\nint b(void);\nint main(void) { printf(\"%d\\n\", b()); return 0; }\n",
    );
    let a = p.object("a.c", "int counter = 5;\nint *counter_ptr(void) { return &counter; }\n");
    p.expect_no_patch(&[&main, &a, &p.object("b.c", "int b(void) { return 1; }\n")], true);
    let b = p.rebuild("b.c", "extern int counter;\nint b(void) { return counter + 1; }\n");
    check_incremental(&p, &[&main, &a, &b], true, "6\n", true);
}

/// An archive that gains a member places it as a new object, and one that
/// loses a member nothing needs any more frees it, as rustc's codegen units
/// come and go.
#[test]
fn incremental_patches_archives_gaining_and_losing_members() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o] = p.main_and_scale();
    p.expect_no_patch(&[&main, &scale_o, &p.offset_archive(&offset(2))], true);
    // A new member, which the changed one now calls.
    let helper = p.rebuild("helper.c", "int helper(int x) { return x - 7; }\n");
    let offset_o = p.object("offset.c", "int helper(int x);\nint offset(int x) { return helper(x); }\n");
    check_incremental(&p, &[&main, &scale_o, &p.archive("liboffset.a", &[&offset_o, &helper])], true, "117\n", true);
    // The member again gone, once nothing calls it.
    let offset_o = p.rebuild("offset.c", &offset(5));
    check_incremental(&p, &[&main, &scale_o, &p.archive("liboffset.a", &[&offset_o])], true, "119\n", true);
}

/// rustc moves items between codegen units: a name a lost unit defined
/// comes from a unit the archive gained, which the patch links because
/// an object that did not change still calls it.
#[test]
fn incremental_patches_names_moved_to_a_new_unit() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o] = p.main_and_scale();
    let lib = |members: &[(&str, &str, String)]| {
        let objects: Vec<PathBuf> =
            members.iter().map(|(member, source, src)| renamed_object(&p, member, source, src)).collect();
        let lib = p.archive("liba-1234abcd.a", &objects.iter().map(PathBuf::as_path).collect::<Vec<_>>());
        objects.iter().for_each(|object| std::fs::remove_file(object).unwrap());
        lib
    };
    let keep = ("a-1234abcd.0keepkeepkeepkeepkeepkeepkk.131wxgi.rcgu.o", "keep.c", "int kept(void) { return 3; }\n");
    let first = lib(&[
        (keep.0, keep.1, keep.2.to_owned()),
        ("a-1234abcd.11jd5sivzr8zd1erlutcj6h6o.131wxgi.rcgu.o", "offset.c", offset(2)),
    ]);
    p.expect_no_patch(&[&main, &scale_o, &first], true);
    p.settle();
    let moved = lib(&[
        (keep.0, keep.1, keep.2.to_owned()),
        ("a-1234abcd.57lz2kx52zylzgo1gfjr55wbh.0nu6zro.rcgu.o", "moved.c", offset(7)),
    ]);
    let (out, stats) = link_incremental(&p, &[&main, &scale_o, &moved], true);
    assert!(patched(&stats), "{stats}");
    let map = nm_with(&["-a"], &out);
    assert!(map.contains("57lz2kx52zylzgo1gfjr55wbh") && !map.contains("11jd5sivzr8zd1erlutcj6h6o"), "{map}");
    if can_execute_macho() {
        assert_eq!(String::from_utf8_lossy(&run(&out).stdout), "117\n", "{stats}");
    }
}

/// A thread-local a lost unit defined, which an unchanged object reaches
/// through its thread-local pointer, moves to a gained unit as rustc's
/// `thread_local!` keys do. The image defines it, so it is no import the
/// new unit could take over from a dylib: the patch links the new unit.
#[test]
fn incremental_patches_thread_locals_moved_to_a_new_unit() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let scale_o = p.object("scale.c", "extern __thread int value;\nint scale(int x) { return x * 3 + value; }\n");
    let lib = |member: &str, value: u32, by: u32| {
        let src = format!("__thread int value = {value};\n{}", offset(by));
        let object = renamed_object(&p, member, "unit.c", &src);
        let lib = p.archive("liba-1234abcd.a", &[&object]);
        std::fs::remove_file(object).unwrap();
        lib
    };
    let first = lib("a-1234abcd.11jd5sivzr8zd1erlutcj6h6o.131wxgi.rcgu.o", 1, 2);
    p.expect_no_patch(&[&main, &scale_o, &first], true);
    p.settle();
    let moved = lib("a-1234abcd.57lz2kx52zylzgo1gfjr55wbh.0nu6zro.rcgu.o", 4, 7);
    check_incremental(&p, &[&main, &scale_o, &moved], true, "120\n", true);
}

/// A lost unit's demand on another member may pass to the unit that
/// replaced it, which the patch proves once it links that unit. A member
/// nothing demands any more is one a full link leaves out.
#[test]
fn moved_units_keep_or_drop_the_members_they_demand() {
    for (calls_kept, patch, expect) in [(true, true, "120\n"), (false, false, "117\n")] {
        let Some(p) = Project::new() else { return };
        let [main, scale_o] = p.main_and_scale();
        let lib = |unit: &str, src: &str| {
            let kept = renamed_object(&p, "a-1234abcd.0keepkeepkeepkeepkeepkeepkk.131wxgi.rcgu.o", "kept.c", KEPT);
            let unit = renamed_object(&p, unit, "unit.c", src);
            let lib = p.archive("liba-1234abcd.a", &[&kept, &unit]);
            [kept, unit].iter().for_each(|object| std::fs::remove_file(object).unwrap());
            lib
        };
        const KEPT: &str = "int kept(void) { return 3; }\n";
        let calling = |by: u32| format!("int kept(void);\nint offset(int x) {{ return x - {by} + kept(); }}\n");
        let first = lib("a-1234abcd.11jd5sivzr8zd1erlutcj6h6o.131wxgi.rcgu.o", &calling(2));
        p.expect_no_patch(&[&main, &scale_o, &first], true);
        p.settle();
        let source = if calls_kept { calling(7) } else { offset(7) };
        let moved = lib("a-1234abcd.57lz2kx52zylzgo1gfjr55wbh.0nu6zro.rcgu.o", &source);
        check_incremental(&p, &[&main, &scale_o, &moved], true, expect, patch);
    }
}

/// A cached warning that names an input which kept its name still holds
/// when rustc renames its codegen units: the rename is still patched in
/// place, and the warning names the input as before.
#[test]
fn renamed_units_beside_a_warned_input_patch_in_place() {
    let Some(p) = Project::new() else { return };
    // Built for a newer OS than the link's 14.0: the link warns of it.
    let newer = p.t.cc_with("newer.c", &scale(1), &["-target", "arm64-apple-macos15"]);
    let unit = |session: &str| {
        let object = p.t.path(&format!("a-1234abcd.11jd5sivzr8zd1erlutcj6h6o.{session}.rcgu.o"));
        std::fs::copy(p.t.path("main.o"), &object).unwrap();
        object
    };
    p.object("main.c", &format!("{MAIN}int offset(int x) {{ return x - 2; }}\n"));
    let first = unit("131wxgi");
    let (_, stats) = link_incremental(&p, &[&first, &newer], true);
    assert!(stats.contains("newer.o") && !patched(&stats), "{stats}");
    let renamed = unit("0nu6zro");
    std::fs::remove_file(&first).unwrap();
    let (out, stats) = link_incremental(&p, &[&renamed, &newer], true);
    assert!(stats.contains("patch-plain") && stats.contains("newer.o"), "{stats}");
    if can_execute_macho() {
        assert_eq!(String::from_utf8_lossy(&run(&out).stdout), "122\n", "{stats}");
    }
}

/// A personality routine finds each exception table through the unwind
/// information, never by walking `__gcc_except_tab`: one that shrinks
/// keeps its old slot, and the gap it leaves is harmless.
#[test]
fn shrunk_exception_tables_patch_in_their_old_slot() {
    let Some(p) = Project::new() else { return };
    let table = |count: usize| {
        let values: Vec<String> = (1..=count).map(|value| value.to_string()).collect();
        format!(
            "__attribute__((section(\"__TEXT,__gcc_except_tab\"), used)) const int table[] = {{{}}};\n\
             int table_sum(void) {{ int s = 0; for (unsigned i = 0; i < sizeof table / sizeof *table; i++) \
             s += ((const volatile int *)table)[i]; return s; }}\n",
            values.join(", ")
        )
    };
    let main = p.object(
        "main.c",
        "int printf(const char *, ...);\nint table_sum(void);\n\
         int main(void) { printf(\"%d\\n\", table_sum()); return 0; }\n",
    );
    p.expect_no_patch(&[&main, &p.object("table.c", &table(15))], true);
    let shrunk = p.rebuild("table.c", &table(14));
    check_incremental(&p, &[&main, &shrunk], true, "105\n", true);
}

/// Exception tables are found through the unwind information, which a patch
/// writes anew: one an edit drops is dead bytes, not an entry a runtime walks.
#[test]
fn dropped_exception_tables_patch() {
    let Some(p) = Project::new() else { return };
    let tables = |second: bool| {
        let extra = if second { "+ ((const volatile int *)more)[0]" } else { "" };
        let more = if second {
            "__attribute__((section(\"__TEXT,__gcc_except_tab\"), used)) const int more[] = {21};\n"
        } else {
            ""
        };
        format!(
            "__attribute__((section(\"__TEXT,__gcc_except_tab\"), used)) const int table[] = {{1, 2, 3}};\n{more}\
             int table_sum(void) {{ return ((const volatile int *)table)[2] {extra}; }}\n"
        )
    };
    let main = p.object(
        "main.c",
        "int printf(const char *, ...);\nint table_sum(void);\n\
         int main(void) { printf(\"%d\\n\", table_sum()); return 0; }\n",
    );
    p.expect_no_patch(&[&main, &p.object("table.c", &tables(true))], true);
    let dropped = p.rebuild("table.c", &tables(false));
    check_incremental(&p, &[&main, &dropped], true, "3\n", true);
}

#[test]
fn incremental_thread_locals_patch_chained_images() {
    incremental_thread_locals_patch(true);
}

#[test]
fn incremental_thread_locals_patch_classic_images() {
    incremental_thread_locals_patch(false);
}

#[test]
fn incremental_edits_patch_chained_images() {
    incremental_edits_patch(true);
}

#[test]
fn incremental_edits_patch_classic_images() {
    incremental_edits_patch(false);
}

/// Compile `src` as `source` but rename the resulting object, as rustc does for a codegen unit.
fn renamed_object(p: &Project, name: &str, source: &str, src: &str) -> PathBuf {
    let object = p.t.path(name);
    std::fs::rename(p.object(source, src), &object).unwrap();
    object
}

/// rustc renames an incremental codegen unit's object on every build,
/// changing only its per-invocation component: the member still patches,
/// and the debug map names it anew. Another unit's name of the same length
/// is no rename, though the member sits where the old one did.
#[test]
fn rustc_renamed_members_patch_and_other_units_do_not() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o] = p.main_and_scale();
    let lib = |member: &str, by: u32| {
        let object = renamed_object(&p, member, "offset.c", &offset(by));
        let lib = p.archive("liba-1234abcd.a", &[&object]);
        std::fs::remove_file(object).unwrap();
        lib
    };
    let unit = "a-1234abcd.11jd5sivzr8zd1erlutcj6h6o";
    let first = lib(&format!("{unit}.131wxgi.rcgu.o"), 2);
    p.relink(&[&main, &scale_o, &first], "122\n");
    p.settle();
    let renamed = lib(&format!("{unit}.0nu6zro.rcgu.o"), 7);
    let stats = p.relink(&[&main, &scale_o, &renamed], "117\n");
    assert!(patched(&stats), "a renamed unit should patch:\n{stats}");
    let map = nm_with(&["-a"], &p.t.path("cached/app"));
    assert!(map.contains(".0nu6zro.rcgu.o") && !map.contains(".131wxgi.rcgu.o"), "{map}");
    // A second rename finds the member's name where the first wrote it.
    p.settle();
    let again = lib(&format!("{unit}.2xq81ka.rcgu.o"), 8);
    let stats = p.relink(&[&main, &scale_o, &again], "116\n");
    assert!(patched(&stats), "a twice-renamed unit should patch:\n{stats}");
    let map = nm_with(&["-a"], &p.t.path("cached/app"));
    assert!(map.contains(".2xq81ka.rcgu.o") && !map.contains(".0nu6zro.rcgu.o"), "{map}");
    p.settle();
    let other = lib("a-1234abcd.57lz2kx52zylzgo1gfjr55wbh.0nu6zro.rcgu.o", 9);
    let stats = p.relink(&[&main, &scale_o, &other], "115\n");
    assert!(!patched(&stats), "another unit must not patch:\n{stats}");
}

/// Under `--incremental`, a renamed rustc unit's same-shape edit patches
/// its bytes and renames the object in the incremental state too: the next
/// edit, which grows the unit, finds it there by its new name and re-places
/// it.
#[test]
fn incremental_renamed_units_patch_in_place_then_grow() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o] = p.main_and_scale();
    // rustc's metadata makes an rlib large enough to patch in place.
    let rmeta = p.t.path("lib.rmeta");
    std::fs::write(&rmeta, (0..2u32 << 20).map(|at| (at * 7 % 251) as u8).collect::<Vec<_>>()).unwrap();
    let lib = |member: &str, source: &str| {
        let object = renamed_object(&p, member, "offset.c", source);
        let lib = p.archive("liba-1234abcd.a", &[&object, &rmeta]);
        std::fs::remove_file(object).unwrap();
        lib
    };
    let unit = "a-1234abcd.11jd5sivzr8zd1erlutcj6h6o";
    let first = lib(&format!("{unit}.131wxgi.rcgu.o"), &offset(2));
    p.expect_no_patch(&[&main, &scale_o, &first], true);
    let steps = [
        ("0nu6zro", offset(7), "117\n", true),
        ("2xq81ka", "int offset(int x) { return x * x - x / 3 + 9; }\n".to_owned(), "15344\n", false),
    ];
    for (session, source, expected, in_place) in steps {
        p.settle();
        let lib = lib(&format!("{unit}.{session}.rcgu.o"), &source);
        let (out, stats) = link_incremental(&p, &[&main, &scale_o, &lib], true);
        assert!(patched(&stats) && stats.contains("patch-plain") == in_place, "{session}:\n{stats}");
        let map = nm_with(&["-a"], &out);
        assert!(map.contains(&format!(".{session}.rcgu.o")), "{map}");
        check_stdout(&out, expected);
    }
}

/// Where the call instructions in the first 64 words of `caller` land,
/// through any jumps a patch left at a moved function's old address.
fn call_targets(image: &[u8], caller: &str) -> Vec<u64> {
    use bald_test_support_macho::image::{read_at_vmaddr, symbol_table};
    let at = symbol_table(image).into_iter().find(|s| s.name == caller).unwrap().n_value;
    let at_pc = |pc: u64| read_at_vmaddr(image, pc, 4).map(|b| Le::get_at::<u32>(&b, 0));
    let target = |pc: u64, word: u32| pc.wrapping_add_signed(i64::from(((word << 6) as i32) >> 4));
    (at..at + 256)
        .step_by(4)
        .filter_map(|pc| Some((pc, at_pc(pc)?)))
        .filter(|&(_, word)| word & 0xfc00_0000 == 0x9400_0000)
        .map(|(pc, word)| {
            let mut to = target(pc, word);
            while let Some(jump) = at_pc(to).filter(|word| word & 0xfc00_0000 == 0x1400_0000) {
                to = target(to, jump);
            }
            to
        })
        .collect()
}

/// rustc repartitions a crate as an edit changes it, and names each new
/// codegen unit anew: one replacing another is no rename. Under
/// `--incremental` the patch removes the units that are gone and adds the
/// new ones as objects, and the debug map, the callers and the next patch
/// follow.
#[test]
fn incremental_patches_codegen_units_coming_and_going() {
    use bald_test_support_macho::image::{read_at_vmaddr, symbol_table};
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let scale_o = renamed_object(&p, "app.4m1jvk3lf2rs0q5wr6g2i8b3m.1teze70.rcgu.o", "scale.c", &scale(1));
    let unit = |name: &str, by: u32| renamed_object(&p, name, "offset.c", &offset(by));
    // As rustc orders a link: its objects, then the libraries.
    let link = |unit: &Path| {
        let out = p.t.path("inc/app");
        std::fs::create_dir_all(p.t.path("inc")).unwrap();
        let mut command = link_command();
        command
            .args(INCREMENTAL)
            .args(["-arch", "arm64", "-syslibroot"])
            .arg(&p.sdk.path)
            .output_file(&out)
            .args([&main, &scale_o, unit])
            .arg("-lSystem");
        (out, link_stats(&mut command, Some(p.t.path("inc-cache")), "bald --incremental"))
    };
    let first = unit("app.0a9xa7ue0u1vb0hk2ewdh8nmo.1teze70.rcgu.o", 2);
    let (_, stats) = link(&first);
    assert!(!patched(&stats), "{stats}");
    let steps =
        [("app.5cwoz1o2xxv4hrw9rplt8c444.1hfc9za.rcgu.o", 5), ("app.0a9xa7ue0u1vb0hk2ewdh8nmo.2zqpd0e.rcgu.o", 7)];
    for (name, by) in steps {
        p.settle();
        let now = unit(name, by);
        let (out, stats) = link(&now);
        assert!(patched(&stats), "{name}:\n{stats}");
        let map = nm_with(&["-a"], &out);
        let units = map.lines().filter(|line| line.contains(" OSO ") && line.ends_with(".rcgu.o")).count();
        assert!(map.contains(name) && units == 2, "{map}");
        let (scratch, _) = p.link("scratch", &[&main, &scale_o, &now], false);
        let (image, scratch) = (std::fs::read(&out).unwrap(), std::fs::read(scratch).unwrap());
        let body = |image: &[u8]| {
            let at = symbol_table(image).into_iter().find(|s| s.name == "_offset").unwrap().n_value;
            (at, read_at_vmaddr(image, at, 8).unwrap())
        };
        let ((offset_at, patched_body), (_, scratch_body)) = (body(&image), body(&scratch));
        assert_eq!(patched_body, scratch_body, "{name}");
        assert!(call_targets(&image, "_main").contains(&offset_at), "{name}: _main does not call _offset");
        check_stdout(&out, &format!("{}\n", 124 - by));
    }
}

/// Without incremental compilation rustc numbers a crate's codegen units,
/// `crate-extra.crate.hash-cgu.N.rcgu.o`. Each matches only itself, so an
/// edit to one patches it alone, past a sibling the link left out.
#[test]
fn incremental_patches_numbered_codegen_units() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o] = p.main_and_scale();
    let cgu = |n: u32| format!("a-1234abcd.a.ae7c48acefc6d09a-cgu.{n}.rcgu.o");
    let unused = renamed_object(&p, &cgu(1), "unused.c", "int unused_one(void) { return 1; }\n");
    let lib = |by: u32| {
        let offset_o = renamed_object(&p, &cgu(0), "offset.c", &offset(by));
        p.archive("liba-1234abcd.a", &[&offset_o, &unused])
    };
    p.expect_no_patch(&[&main, &scale_o, &lib(2)], true);
    p.settle();
    check_incremental(&p, &[&main, &scale_o, &lib(5)], true, "119\n", true);
}

fn link_absolute_symbols(t: &Md, out: PathBuf, inputs: &[&Path], cached: bool) -> (PathBuf, String) {
    let mut command = Command::new(bald_test_support_base::bald_executable());
    command
        .args(INCREMENTAL)
        .args(["-dylib", "-arch", "arm64", "-install_name", "/usr/lib/libabs.dylib"])
        .args(["-platform_version", "macos", "14.0", "14.0"])
        .output_file(&out)
        .args(inputs);
    (out, link_stats(&mut command, cached.then(|| t.path("cache")), "bald --incremental"))
}

/// An absolute symbol the image records is absolute to a patch too: a
/// pointer to it gets no rebase, as in a fresh link. It was once recorded
/// as an address in the image, with no defining object, and a patch whose
/// objects used it fell back to a full link.
#[test]
fn incremental_patch_keeps_absolute_symbols_absolute() {
    let Some(t) = Md::with_tools() else { return };
    let definitions = t.cc(
        "abs.s",
        ".section __TEXT,__text,regular,pure_instructions\n\
         .globl _f\n_f: ret\n.globl _abs\n_abs = 0x1234\n.subsections_via_symbols\n",
    );
    let user = |value: u32| {
        t.cc(
            "user.s",
            &format!(
                ".section __TEXT,__text,regular,pure_instructions\n\
                 .globl _g\n_g: mov w0, #{value}\n ret\n\
                 .section __DATA,__data\n.globl _p\n_p: .quad _abs\n.quad _f\n\
                 .subsections_via_symbols\n"
            ),
        )
    };
    let link = |dir: &str, inputs: &[&Path], cache: bool| {
        let out = t.path(dir).join("libabs.dylib");
        std::fs::create_dir_all(t.path(dir)).unwrap();
        link_absolute_symbols(&t, out, inputs, cache)
    };
    let fixups = |image: &Path| {
        let text = bald_test_support_macho::macho::objdump(
            &["--macho", "--chained-fixups", "-s", "--section=__DATA,__data"],
            image,
        );
        text.lines().skip(1).collect::<Vec<_>>().join("\n")
    };
    let first = user(1);
    link("inc", &[&definitions, &first], true);
    std::thread::sleep(std::time::Duration::from_millis(20));
    let second = user(2);
    let (patched_out, stats) = link("inc", &[&definitions, &second], true);
    assert!(patched(&stats), "the edit did not patch:\n{stats}");
    let (fresh, _) = link("fresh", &[&definitions, &second], false);
    let (patched_fixups, fresh_fixups) = (fixups(&patched_out), fixups(&fresh));
    assert_eq!(patched_fixups, fresh_fixups);
    assert!(fresh_fixups.contains("00001234 00000000"), "_p does not hold _abs:\n{fresh_fixups}");
}

/// A full link records its inputs anew: relinking the inputs of the link
/// before it is not a null link that keeps the output it replaced.
#[test]
fn a_full_link_refreshes_what_a_null_link_compares() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let offset_o = p.object("offset.c", &offset(2));
    let scale_o = p.object("scale.c", &scale(1));
    p.relink(&[&main, &scale_o, &offset_o], "122\n");
    let grown = p.rebuild("scale.c", "int scale(int x) { return x * 3 + 1 + (x > 9 ? x / 7 : 0); }\n");
    let stats = p.relink(&[&main, &grown, &offset_o], "127\n");
    assert!(!patched(&stats), "{stats}");
    let scale_o = p.rebuild("scale.c", &scale(1));
    p.relink(&[&main, &scale_o, &offset_o], "122\n");
}

/// `-sectcreate` names a file whose bytes the command line does not hold:
/// an edit must relink, as a scratch link reads it.
#[test]
fn sectcreate_edits_relink() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    let blob = p.t.path("blob");
    std::fs::write(&blob, "AAAA").unwrap();
    let inputs: [&Path; 7] =
        [&main, &scale_o, &offset_o, Path::new("-sectcreate"), Path::new("__DATA"), Path::new("__blob"), &blob];
    p.relink(&inputs, "122\n");
    p.settle();
    std::fs::write(&blob, "BBBB").unwrap();
    p.relink(&inputs, "122\n");
}

/// `-filelist` names inputs the command line does not: naming another
/// object there must relink, as a scratch link reads the list.
#[test]
fn filelist_edits_relink() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    let other = p.object("other.c", &offset(3));
    let list = p.t.path("list");
    std::fs::write(&list, format!("{}\n", offset_o.display())).unwrap();
    let inputs: [&Path; 4] = [&main, &scale_o, Path::new("-filelist"), &list];
    p.relink(&inputs, "122\n");
    p.settle();
    std::fs::write(&list, format!("{}\n", other.display())).unwrap();
    p.relink(&inputs, "121\n");
}

/// Each exported name and its address, by name.
fn exports(image: &Path) -> Vec<(String, u64)> {
    let mut exports: Vec<(String, u64)> = (exports_text(image).lines())
        .filter_map(|line| {
            let mut words = line.split_whitespace();
            let address = u64::from_str_radix(words.next()?.strip_prefix("0x")?, 16).ok()?;
            Some((words.next()?.to_owned(), address))
        })
        .collect();
    exports.sort();
    exports
}

/// The external names the symbol table defines, and their addresses.
fn defined_externals(image: &Path) -> Vec<(String, u64)> {
    let mut names: Vec<(String, u64)> = (nm_with(&["-g", "--defined-only"], image).lines())
        .filter_map(|line| {
            let mut words = line.split_whitespace();
            let address = u64::from_str_radix(words.next()?, 16).ok()?;
            Some((words.nth(1)?.to_owned(), address))
        })
        .collect();
    names.sort();
    names
}

/// A patch exports the names its objects now define, where they now are,
/// as a full link would: a new function, one that moved, one gone.
#[test]
fn incremental_patches_rewrite_the_export_trie() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let offset_o = p.object("offset.c", &offset(2));
    let check = |stats: &str, out: &Path, names: &[&str]| {
        assert!(patched(stats), "{stats}");
        let exported = exports(out);
        assert_eq!(exported, defined_externals(out), "{stats}");
        for name in names {
            assert!(exported.iter().any(|(export, _)| export == name), "{name} is not exported: {exported:?}");
        }
    };
    link_incremental(&p, &[&main, &p.object("scale.c", &scale(1)), &offset_o], true);
    p.settle();
    let with_helper = "int helper(int x) { return x * 9; }\n\
        int scale(int x) { return helper(x) * 3 + 1; }\n";
    let (out, stats) = link_incremental(&p, &[&main, &p.object("scale.c", with_helper), &offset_o], true);
    check(&stats, &out, &["_helper", "_scale"]);
    // Grown past its slot, `scale` moves; the trie names its new code.
    p.settle();
    let mut grown =
        String::from("int helper(int x) { return x * 9; }\nint scale(int x) { volatile int a = helper(x);\n");
    for _ in 0..60 {
        grown.push_str("a = a + 1;\n");
    }
    grown.push_str("return a; }\n");
    let (out, stats) = link_incremental(&p, &[&main, &p.object("scale.c", &grown), &offset_o], true);
    check(&stats, &out, &["_helper", "_scale"]);
    p.settle();
    let (out, stats) = link_incremental(&p, &[&main, &p.object("scale.c", &scale(4)), &offset_o], true);
    check(&stats, &out, &["_scale"]);
    assert!(!exports(&out).iter().any(|(name, _)| name == "_helper"));
}

/// The 32-bit little-endian word at file offset `at`.
fn word_at(image: &Path, at: u64) -> u32 {
    let bytes = std::fs::read(image).unwrap();
    let at = at as usize;
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

/// Where an arm64 `b` at `at` goes, if `word` is one.
fn branch_target(at: u64, word: u32) -> Option<u64> {
    (word & 0xfc00_0000 == 0x1400_0000).then(|| {
        let offset = (((word & 0x03ff_ffff) << 6) as i32 >> 4) as i64;
        at.wrapping_add_signed(offset)
    })
}

/// Metadata and an unchanged object's call keep reaching moved functions
/// through the thunk left at each public address; the freed code traps.
#[test]
fn incremental_patches_keep_the_entry_and_trap_freed_code() {
    let Some(p) = Project::new() else { return };
    const BASE: u64 = 0x1_0000_0000;
    let body = |steps: usize| {
        let mut source = String::from(
            "int printf(const char *, ...);\nint retained_setup(void);\nint scale(int x) { return x * 3; }\n\
             int setup(void) { volatile int a = 1;\n",
        );
        for _ in 0..steps {
            source.push_str("a = a + 1;\n");
        }
        source.push_str(
            "return a; }\nint main(int argc, char **argv) { retained_setup(); volatile int a = scale(argc);\n",
        );
        for _ in 0..steps {
            source.push_str("a = a * 3;\n");
        }
        source.push_str("printf(\"%d\\n\", a); return 0; }\n");
        source
    };
    // -init is dylib-only; valid LC_ROUTINES movement is covered separately.
    let flags = ["-no_fixup_chains"];
    // References within a changed object move with their target. Keep an
    // unchanged caller so setup's old public entry must remain callable.
    let retained = p.object("retained.c", "int setup(void); int retained_setup(void) { return setup(); }");
    let (out, _) = link_incremental_with(&p, &[&p.object("main.c", &body(1)), &retained], true, &flags);
    let entry_of = |image: &Path| {
        let headers = objdump(&["--macho", "--private-headers"], image);
        (headers.lines()).find_map(|line| line.trim().strip_prefix("entryoff ")).unwrap().trim().parse::<u64>().unwrap()
    };
    let entry = entry_of(&out);
    let old_main = bald_test_support_macho::macho::sym_addr(&out, "_main");
    let old_setup = bald_test_support_macho::macho::sym_addr(&out, "_setup");
    assert_eq!(BASE + entry, old_main);
    p.settle();
    let (out, stats) = link_incremental_with(&p, &[&p.object("main.c", &body(80)), &retained], true, &flags);
    assert!(patched(&stats), "{stats}");
    let new_main = bald_test_support_macho::macho::sym_addr(&out, "_main");
    let new_setup = bald_test_support_macho::macho::sym_addr(&out, "_setup");
    assert_eq!((new_main, new_setup), (old_main, old_setup), "public addresses moved");
    let mut moved = 0;
    assert_eq!(BASE + entry_of(&out), new_main, "image metadata lost the public entry");
    for public in [new_main, new_setup] {
        if let Some(body) = branch_target(public, word_at(&out, public - BASE)) {
            assert_ne!(body, public, "the function branches to itself");
            moved += 1;
        }
    }
    assert_ne!(moved, 0, "no function moved");
    // A function may also grow into its section tail without a thunk.
    if branch_target(old_main, word_at(&out, old_main - BASE)).is_some() {
        for at in (12..64).step_by(4) {
            assert_eq!(word_at(&out, old_main - BASE + at), 0, "old main + {at}");
        }
    }
}

/// The file offset of `address`, from the image's segment commands.
fn file_offset(image: &Path, address: u64) -> u64 {
    let headers = objdump(&["--macho", "--private-headers"], image);
    let mut fields = std::collections::HashMap::new();
    for line in headers.lines() {
        let mut words = line.split_whitespace();
        match (words.next(), words.next()) {
            (Some("cmd"), _) => fields.clear(),
            (Some(key @ ("vmaddr" | "vmsize" | "fileoff")), Some(value)) => {
                let value = match value.strip_prefix("0x") {
                    Some(hex) => u64::from_str_radix(hex, 16).unwrap(),
                    None => value.parse().unwrap(),
                };
                fields.insert(key, value);
                if let (Some(&vmaddr), Some(&vmsize), Some(&fileoff)) =
                    (fields.get("vmaddr"), fields.get("vmsize"), fields.get("fileoff"))
                    && (vmaddr..vmaddr + vmsize).contains(&address)
                {
                    return address - vmaddr + fileoff;
                }
            }
            _ => {}
        }
    }
    panic!("{address:#x} is in no segment");
}

/// A symbol difference to a function that moves behind a thunk measures
/// the function's code where it now is, as a full link's would; it was
/// once overwritten with the thunk's absolute address.
#[test]
fn incremental_moved_function_keeps_symbol_differences() {
    let Some(p) = Project::new() else { return };
    let main = p.object(
        "main.c",
        "int g(int);\nextern long delta;\n\
         int main(int argc, char **argv) { return g(argc) + (int)delta; }\n",
    );
    let source = |steps: usize| {
        let body: String = (0..steps).map(|step| format!("    add w0, w0, #{}\n", step + 1)).collect();
        format!(
            ".text\n.globl _g\n.p2align 2\n_g:\n{body}    ret\n\
             .globl _h\n.p2align 2\n_h:\n    ret\n\
             .data\n.globl _delta\n.p2align 3\n_delta:\n.quad _g - _h\n"
        )
    };
    link_incremental(&p, &[&main, &p.t.cc("a.s", &source(2))], true);
    p.settle();
    let out = p.expect_patch(&[&main, &p.t.cc("a.s", &source(200))], true);
    let symbol = |name| bald_test_support_macho::macho::sym_addr(&out, name);
    let at = file_offset(&out, symbol("_delta"));
    let bytes = std::fs::read(&out).unwrap();
    let delta = i64::from_le_bytes(bytes[at as usize..at as usize + 8].try_into().unwrap());
    assert_eq!(delta, symbol("_g") as i64 - symbol("_h") as i64);
}

/// Archive selection after a patch is what a full link's would be: a member
/// the archive gains that nothing needs stays out, and a member the link
/// left out that now defines a name the image has (and so might be
/// selected for it first) links in full.
#[test]
fn incremental_patches_select_archive_members_as_a_full_link() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", "int f1(int);\nint main(int argc, char **argv) { return f1(argc); }\n");
    let x3 = p.object("x3.c", "int f3(int x) { return x + 3; }\n");
    let x1 = |add: u32| p.object("x1.c", &format!("int f1(int x) {{ return x + {add}; }}\n"));
    p.expect_no_patch(&[&main, &p.archive("libx.a", &[&x3, &x1(1)])], true);
    let unneeded = p.rebuild("x4.c", "int f4(int x) { return x * 4; }\n");
    let lib = p.archive("libx.a", &[&x3, &x1(2), &unneeded]);
    let out = p.expect_patch(&[&main, &lib], true);
    let names = nm_with(&["-g", "--defined-only"], &out);
    assert!(!names.contains("_f4"), "an unneeded member was linked:\n{names}");
    let x3 = p.rebuild("x3.c", "int f3(int x) { return x + 3; }\nint f1(int x) { return x + 333; }\n");
    let lib = p.archive("libx.a", &[&x3, &x1(2), &unneeded]);
    p.expect_no_patch(&[&main, &lib], true);
}

/// An alias of a thread-local in an object the edit did not touch stays
/// thread-local in the exports: `dlsym` reads it from there.
#[test]
fn a_patch_keeps_an_alias_of_a_thread_local_one() {
    let Some(p) = Project::new() else { return };
    let runtime = "void _tlv_bootstrap(void) {}\n";
    for visibility in ["", "__attribute__((visibility(\"hidden\")))"] {
        let local = p.object("local.c", &format!("{runtime}{visibility} __thread int local = 3;\n"));
        let main = |value: u32| p.object("main.c", &format!("int main(void) {{ return {value}; }}\n"));
        let alias = ["-alias", "_local", "_alias"];
        let kind = |image: &Path| {
            let text = exports_text(image);
            text.lines().find(|line| line.contains("_alias")).unwrap().contains("[per-thread]")
        };
        let (out, _) = link_incremental_with(&p, &[&main(1), &local], true, &alias);
        assert!(kind(&out), "{visibility}");
        p.settle();
        let main = p.object("main.c", "int more(void) { return 1; }\nint main(void) { return more() + 1; }\n");
        let (out, stats) = link_incremental_with(&p, &[&main, &local], true, &alias);
        assert!(patched(&stats), "{stats}");
        assert!(kind(&out), "{visibility}: {}", exports_text(&out));
        p.settle();
    }
}

/// A member loaded for its tentative definition stays out once nothing
/// refers to that: the state records no definer for one, and a patch once
/// kept the member and exported its names.
#[test]
fn a_patch_does_not_keep_a_member_loaded_for_a_lost_common() {
    let Some(p) = Project::new() else { return };
    let member = p.t.cc("common.s", ".text\n.globl _extra\n_extra: ret\n.comm _shared,4,2\n.subsections_via_symbols\n");
    let lib = p.archive("libcommon.a", &[&member]);
    let main = |body: &str| p.object("main.c", &format!("extern int shared;\nint main(void) {{ {body} }}\n"));
    link_incremental(&p, &[&main("return shared;"), &lib], true);
    p.settle();
    let out = p.expect_patch(&[&main("return shared + 1;"), &lib], true);
    assert!(exports(&out).iter().any(|(name, _)| name == "_extra"));
    p.settle();
    let out = p.expect_no_patch(&[&main("return 1;"), &lib], true);
    let names = exports(&out);
    assert!(!names.iter().any(|(name, _)| name == "_extra" || name == "_shared"), "{names:?}");
}

/// A member loaded for its data under a tentative name has its place on the
/// command line, and a patch keeps that order of initializers.
#[test]
fn initializers_of_a_member_loaded_for_a_tentative_name_keep_their_order() {
    use bald_test_support_macho::image::{section, symbol_table};
    let Some(p) = Project::new() else { return };
    let member = |name: &str, body: &str, value: u32| {
        let initializer = format!(
            "volatile int seen_{name};\n__attribute__((constructor)) void ctor_{name}(void) {{ seen_{name} = {value}; }}\n"
        );
        p.object(&format!("{name}.c"), &format!("{body}{initializer}"))
    };
    let main = p.t.cc_with("main.c", "int value;\nint main(void) { return value; }\n", &["-O1", "-fcommon"]);
    let archive = |value| {
        let data = member("data", "int need(void);\nint value = 5;\nint (*use)(void) = need;\n", value);
        let need = member("need", "int need(void) { return 3; }\n", 1);
        p.archive("libvalue.a", &[&data, &need])
    };
    let order = |image: &Path| {
        let data = std::fs::read(image).unwrap();
        let table = section(&data, "__mod_init_func").expect("initializers");
        let start = table.file_offset as usize;
        let slots = data[start..start + table.size as usize].as_chunks::<8>().0;
        let symbols = symbol_table(&data);
        (slots.iter())
            .filter_map(|&slot| {
                // A chained pointer holds its distance from the image base.
                let address = 0x1_0000_0000 + (u64::from_le_bytes(slot) & 0xf_ffff_ffff);
                symbols.iter().find(|s| s.name.starts_with("_ctor_") && s.n_value == address).map(|s| s.name.clone())
            })
            .collect::<Vec<_>>()
    };
    let (out, _) = link_incremental(&p, &[&main, &archive(1)], true);
    assert_eq!(order(&out), ["_ctor_data", "_ctor_need"]);
    p.settle();
    let out = p.expect_patch(&[&main, &archive(2)], true);
    assert_eq!(order(&out), ["_ctor_data", "_ctor_need"]);
}

/// An absolute symbol whose value changes: other objects hold the old value
/// where they use it, so the edit links in full; one nothing else uses
/// patches, leaving one symbol and one export with the new value.
#[test]
fn incremental_patch_changes_absolute_values_as_a_full_link() {
    let Some(t) = Md::with_tools() else { return };
    let definitions = |used: u32, lone: u32| {
        t.cc(
            "abs.s",
            &format!(
                ".section __TEXT,__text,regular,pure_instructions\n\
                 .globl _f\n_f: ret\n.globl _abs\n_abs = {used:#x}\n\
                 .globl _lone\n_lone = {lone:#x}\n.subsections_via_symbols\n"
            ),
        )
    };
    let user = t.cc("user.s", ".section __DATA,__data\n.globl _p\n_p: .quad _abs\n.subsections_via_symbols\n");
    let link = |inputs: &[&Path]| link_absolute_symbols(&t, t.path("libabs.dylib"), inputs, true);
    let values = |image: &Path, name: &str| {
        let symbols: Vec<String> = (nm_with(&[], image).lines())
            .filter(|line| line.ends_with(&format!(" {name}")))
            .map(|line| line.split_whitespace().next().unwrap().to_owned())
            .collect();
        let exports: Vec<String> = (exports_text(image).lines())
            .filter(|line| line.split_whitespace().nth(1) == Some(name))
            .map(|line| line.split_whitespace().next().unwrap().to_owned())
            .collect();
        (symbols, exports)
    };
    link(&[&definitions(0x1234, 0x10), &user]);
    std::thread::sleep(std::time::Duration::from_millis(20));
    let (out, stats) = link(&[&definitions(0x1234, 0x20), &user]);
    assert!(patched(&stats), "{stats}");
    assert_eq!(values(&out, "_lone"), (vec!["0000000000000020".to_owned()], vec!["0x00000020".to_owned()]));
    std::thread::sleep(std::time::Duration::from_millis(20));
    let (out, stats) = link(&[&definitions(0x5678, 0x20), &user]);
    assert!(!patched(&stats), "{stats}");
    assert_eq!(values(&out, "_abs").0, ["0000000000005678"]);
}

mod branch;

/// The code alone fits a direct branch. Its tail reserve puts the
/// import stubs out of reach, so the planner must include the reserve.
#[test]
fn incremental_large_arm64_tail_reserve_before_stubs() {
    use bald_test_support_macho::image::section;
    use bald_test_support_macho::macho::sym_addr;
    let Some(p) = Project::new() else { return };
    let big = p.t.cc(
        "big.s",
        ".text\n.globl _filler\n_filler: .space 45*1024*1024\n\
         .globl _filler2\n_filler2: .space 45*1024*1024\n.subsections_via_symbols\n",
    );
    for (offset, padding) in [(0, ""), (4, "nop\n")] {
        p.settle();
        let main =
            p.t.cc("main.s", &format!(".text\n.globl _main\n_main: {padding}b _puts\n.subsections_via_symbols\n"));
        let (out, stats) = link_incremental(&p, &[&main, &big], true);
        assert!(!stats.contains("too large to keep incremental room"), "{stats}");
        assert_eq!(patched(&stats), offset != 0, "{stats}");
        let bytes = std::fs::read(&out).unwrap();
        let source = sym_addr(&out, "_main") + offset;
        let stub = section(&bytes, "__stubs").unwrap().address;
        assert!(stub - source >= 1 << 27);
        assert_eq!(branch::arm64_branch_destination(&bytes, source), stub);
    }
}

/// Two callers initially reach the same far function. Growing and
/// retargeting one must neither overwrite nor redirect the other's island.
#[test]
fn incremental_large_arm64_callers_keep_independent_islands() {
    use bald_test_support_macho::macho::sym_addr;
    use branch::arm64_branch_destination;

    let Some(p) = Project::new() else { return };
    let main =
        |body: &str| p.t.cc("main.s", &format!(".text\n.globl _main\n_main: {body}\n.subsections_via_symbols\n"));
    let other = p.t.cc("other.s", ".text\n.globl _other\n_other: b _far\n.subsections_via_symbols\n");
    let big = p.t.cc(
        "big.s",
        ".text\n.globl _filler\n_filler: .space 78*1024*1024\n\
         .globl _filler2\n_filler2: .space 78*1024*1024\n\
         .globl _far\n_far: ret\n.globl _second\n_second: ret\n.subsections_via_symbols\n",
    );
    let link = |body: &str| link_incremental(&p, &[&main(body), &other, &big], true);
    let (out, stats) = link("b _far");
    assert!(!stats.contains("too large to keep incremental room"), "{stats}");
    let entry = sym_addr(&out, "_main");
    let retained = sym_addr(&out, "_other");
    let far = sym_addr(&out, "_far");
    let second = sym_addr(&out, "_second");
    assert!(far - retained > 1 << 27);
    let check = |at, target| {
        let bytes = std::fs::read(&out).unwrap();
        assert_eq!(arm64_branch_destination(&bytes, at), target);
        assert_eq!(arm64_branch_destination(&bytes, retained), far);
    };
    check(entry, far);
    for (body, at, target) in [("nop\nb _second", entry + 4, second), ("b _far", entry, far)] {
        p.settle();
        let (_, stats) = link(body);
        assert!(patched(&stats), "{stats}");
        check(at, target);
    }

    // The 24-byte body fits its old slot, but the required island no
    // longer does. Fall back without writing into the next caller.
    p.settle();
    let (_, stats) = link(".space 20\nb _second");
    assert!(!patched(&stats), "{stats}");
    let bytes = std::fs::read(&out).unwrap();
    assert_eq!(arm64_branch_destination(&bytes, sym_addr(&out, "_main") + 20), sym_addr(&out, "_second"));
    assert_eq!(arm64_branch_destination(&bytes, sym_addr(&out, "_other")), sym_addr(&out, "_far"));
}

/// A single large function and its reserve can push an import stub
/// beyond direct branch range. Its call must still link successfully.
#[test]
fn incremental_room_keeps_a_large_functions_calls_in_reach() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", "int far(int);\nint main(int argc, char **argv) { return far(argc); }\n");
    for mib in [36, 64] {
        let big = p.t.cc(
            &format!("big{mib}.s"),
            &format!(
                ".text\n.globl _far\n.p2align 2\n_far:\n stp x29, x30, [sp, #-16]!\n adrp x0, l_s@PAGE\n\
                 add x0, x0, l_s@PAGEOFF\n bl _puts\n ldp x29, x30, [sp], #16\n ret\n.space {mib}*1024*1024\n\
                 .cstring\nl_s: .asciz \"far\"\n.subsections_via_symbols\n"
            ),
        );
        let (out, _) = link_incremental(&p, &[&main, &big], true);
        std::fs::remove_file(out).unwrap();
        std::fs::remove_dir_all(p.t.path("inc-cache")).ok();
    }
}

/// An import a patch binds only from data gets an undefined symbol, as a
/// full link gives it; one nothing uses any more is dropped, as a full link
/// drops it.
#[test]
fn incremental_patches_name_new_imports_and_drop_unused_ones() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", CALL_F);
    let plain = "int f(int x) { return x + 1; }\n";
    p.expect_no_patch(&[&main, &p.object("a.c", plain)], false);
    p.settle();
    // This checks import changes, independently of classic weak-bind export
    // notifications required by SDKs that provide weak definitions.
    let pointer = "int puts(const char *);\n__attribute__((visibility(\"hidden\"))) int (*volatile put)(const char *) = puts;\n\
                   int f(int x) { return x + (put != 0); }\n";
    let out = p.expect_patch(&[&main, &p.object("a.c", pointer)], false);
    let undefined = nm_with(&["-u"], &out);
    assert!(undefined.contains("_puts"), "{undefined}");
    p.settle();
    let out = p.expect_patch(&[&main, &p.object("a.c", plain)], false);
    let undefined = nm_with(&["-u"], &out);
    assert!(!undefined.contains("_puts"), "{undefined}");
}

/// The `__got` words that hold `addr`, rebased: chained entries keep the
/// target in their low 36 bits, as an address or as an offset from the
/// image base; classic ones hold the address itself.
fn got_holds(image: &Path, addr: u64) -> bool {
    let data = std::fs::read(image).unwrap();
    let got = bald_test_support_macho::image::section(&data, "__got").expect("a __got section");
    let at = got.file_offset as usize;
    (data[at..at + got.size as usize].as_chunks::<8>().0.iter()).any(|&word| {
        let word = u64::from_le_bytes(word);
        let target = word & 0xf_ffff_ffff;
        word >> 63 == 0 && (word == addr || target == addr || target + 0x1_0000_0000 == addr)
    })
}

/// Whether the image reaches `addr`: a `__got` word holding it, or, with no
/// slot (a GOT load of a definition here relaxes to `adrp` + `add`, and its
/// hints further), `__text` code that addresses it: a literal load, an
/// `adr`, or an `adrp`/`add` pair.
fn reaches(image: &Path, addr: u64) -> bool {
    let data = std::fs::read(image).unwrap();
    if bald_test_support_macho::image::section(&data, "__got").is_some() && got_holds(image, addr) {
        return true;
    }
    let text = bald_test_support_macho::image::section(&data, "__text").expect("a __text section");
    let start = text.file_offset as usize;
    let words: Vec<u32> =
        data[start..start + text.size as usize].as_chunks::<4>().0.iter().map(|&w| u32::from_le_bytes(w)).collect();
    let signed = |value: u32, bits: u32| i64::from((value << (32 - bits)) as i32 >> (32 - bits));
    let adr = |word: u32| signed((word >> 5) & 0x7ffff, 19) << 2 | i64::from((word >> 29) & 3);
    (0..words.len()).any(|index| {
        let (word, pc) = (words[index], (text.address + index as u64 * 4) as i64);
        let next = words.get(index + 1).copied().unwrap_or(0);
        match () {
            _ if word & 0xbf00_0000 == 0x1800_0000 => pc + (signed((word >> 5) & 0x7ffff, 19) << 2) == addr as i64,
            _ if word & 0x9f00_0000 == 0x1000_0000 => pc + adr(word) == addr as i64,
            _ if word & 0x9f00_0000 == 0x9000_0000 && next & 0xffc0_0000 == 0x9100_0000 => {
                (pc & !0xfff) + (adr(word) << 12) + i64::from((next >> 10) & 0xfff) == addr as i64
            }
            _ => false,
        }
    })
}

/// A data pointer another object loads through a local GOT entry, removed
/// and then defined again at a new address: the entry a patch stopped
/// defining must not keep the first address.
fn incremental_readded_got_data_patch(chained: bool) {
    let Some(p) = Project::new() else { return };
    let source = |on: bool| {
        let s = format!(
            "int d = 7;\n__attribute__((noinline)) int g(int x) {{ return x * 3 + d; }}\n{}",
            if on { "__attribute__((visibility(\"hidden\"))) int (*fp)(int) = g;\n" } else { "" }
        );
        let m = format!(
            "int printf(const char *, ...);\nint g(int);\n{}\
             int main(int c, char **v) {{ int t = g(c); {} printf(\"%d\\n\", t); return 0; }}\n",
            if on { "extern int (*fp)(int);\n" } else { "" },
            if on { "t += fp(3);" } else { "" }
        );
        (p.object("s.c", &s), p.object("m.c", &m))
    };
    for (index, on) in [true, false, true, false, true].into_iter().enumerate() {
        let (s, m) = source(on);
        let (out, stats) = link_incremental(&p, &[&m, &s], chained);
        assert_eq!(patched(&stats), index > 0, "{stats}");
        if on {
            let fp = bald_test_support_macho::macho::sym_addr(&out, "_fp");
            assert!(reaches(&out, fp), "nothing reaches _fp at {fp:#x}\n{stats}");
        }
        if can_execute_macho() {
            let expect = if on { "26\n" } else { "10\n" };
            assert_eq!(String::from_utf8_lossy(&run(&out).stdout), expect, "{stats}");
        }
        p.settle();
    }
}

#[test]
fn incremental_readded_got_data_patch_chained_images() {
    incremental_readded_got_data_patch(true);
}

#[test]
fn incremental_readded_got_data_patch_classic_images() {
    incremental_readded_got_data_patch(false);
}

/// An object renamed with identical bytes, as rustc renames its codegen
/// units every build: the debug map names it by path, so the relink patches
/// the debug map to name the new path, as a fresh link does, rather than
/// linking in full. An object the debug map does not name (no DWARF) still
/// null-links when renamed.
#[test]
fn renamed_debug_objects_relink_their_debug_map() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", CALL_F);
    let source = "int f(int x) { return x * 3 + 5; }\n";
    for incremental in [false, true] {
        let link = |object: &Path| {
            if incremental {
                link_incremental(&p, &[&main, object], true)
            } else {
                p.link("cached", &[&main, object], true)
            }
        };
        // Debug info: the rename reaches the output.
        let a = renamed_object(&p, "a_f.o", "f.c", source);
        let (_, stats) = link(&a);
        assert!(!stats.contains("null-link"), "{stats}");
        p.settle();
        let b = p.t.path("b_f.o");
        std::fs::rename(&a, &b).unwrap();
        let (out, stats) = link(&b);
        assert!(patched(&stats), "{stats}");
        let map = nm_with(&["-a"], &out);
        assert!(map.contains("b_f.o") && !map.contains("a_f.o"), "{map}");
        if !incremental {
            let (scratch, _) = p.link("scratch", &[&main, &b], false);
            assert!(
                std::fs::read(&out).unwrap() == std::fs::read(&scratch).unwrap(),
                "the patched output differs from a scratch link"
            );
        }
        std::fs::remove_file(&b).unwrap();
        // No debug info: nothing in the output names it.
        let c = p.t.path("c_f.o");
        std::fs::rename(p.t.cc_with("f.c", source, &["-O1"]), &c).unwrap();
        let (_, stats) = link(&c);
        assert!(!stats.contains("null-link"), "{stats}");
        p.settle();
        let d = p.t.path("d_f.o");
        std::fs::rename(&c, &d).unwrap();
        let (_, stats) = link(&d);
        assert!(stats.contains("null-link"), "{stats}");
        std::fs::remove_file(&d).unwrap();
    }
}

/// A null link reads no inputs: `-why_load` and `-t`, which report what
/// loading them finds, need a full link, and `--dependency-file` lists the
/// inputs the cache recorded.
#[test]
fn null_links_keep_load_reports() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", CALL_F);
    let lib = p.archive("libf.a", &[&p.object("f.c", "int f(int x) { return x; }\n")]);
    let dep = p.t.path("dep.d");
    let dep_arg = format!("--dependency-file={}", dep.display());
    // Both streams, and the verdict.
    let link = |extra: &str| {
        let result = p
            .app_command(&["--no-fork", "--stats"], None, &p.t.path("reports"), &[&main, &lib])
            .arg(extra)
            .checked_as("bald");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (text(&result.stdout) + &text(&result.stderr), text(&result.stderr))
    };
    let reports = |out: &str| (out.lines()).filter(|line| line.contains("libf.a")).count();
    for extra in ["-why_load", "-t"] {
        let (first, _) = link(extra);
        let (second, stats) = link(extra);
        assert!(!stats.contains("null-link"), "{extra}: {stats}");
        assert!(reports(&second) > 0, "{extra}: {second}");
        assert_eq!(reports(&first), reports(&second), "{extra}: {second}");
    }
    link(&dep_arg);
    std::fs::remove_file(&dep).unwrap();
    let (_, stats) = link(&dep_arg);
    assert!(stats.contains("null-link"), "{stats}");
    let rule = std::fs::read_to_string(&dep).unwrap();
    assert!(rule.contains("main.o") && rule.contains("libf.a"), "{rule}");
}

/// A strong definition turning weak while an earlier object's weak copy
/// lost to it: the full link now takes that earlier copy, which the image
/// does not record, so the edit links in full rather than keep the edited
/// copy.
#[test]
fn incremental_strong_definitions_turning_weak_link_in_full() {
    let Some(p) = Project::new() else { return };
    let main = p.object(
        "main.c",
        "int printf(const char *, ...);\nint f(int);\n\
         __attribute__((weak)) int g(int x) { return x; }\n\
         int main(int argc, char **argv) { printf(\"%d\\n\", g(f(argc))); return 0; }\n",
    );
    let early = p.object("early.c", "__attribute__((weak, noinline)) int f(int x) { return x + 71; }\n");
    let late = |weak: &str| {
        p.object("late.c", &format!("{weak} __attribute__((noinline)) int f(int x) {{ return x + 46; }}\n"))
    };
    p.expect_no_patch(&[&main, &early, &late("")], true);
    p.settle();
    let late = late("__attribute__((weak))");
    check_incremental(&p, &[&main, &early, &late], true, "72\n", false);
}

/// Each defined name's symbol type (`T`, `t`, `D`, ...), by name.
fn symbol_types(image: &Path) -> std::collections::BTreeMap<String, String> {
    (nm_with(&["--defined-only"], image).lines())
        .filter_map(|line| {
            let mut words = line.split_whitespace().skip(1);
            let kind = words.next()?.to_owned();
            Some((words.next()?.to_owned(), kind))
        })
        .collect()
}

/// A weak name is visible while any copy of it is, and the visible copy wins,
/// as with Apple's linkers: a later copy that turns hidden, or visible, loses
/// or wins, and makes the name local, or external and exported, as in a full
/// link, though the earlier copy's object did not change.
#[test]
fn incremental_weak_names_follow_their_copies_visibility() {
    let main = "int printf(const char *, ...);\nint shared(void);\nint b_fn(void);\n\
                int main(void) { printf(\"%d %d\\n\", shared(), b_fn()); return 0; }\n";
    let hidden = "__attribute__((weak, visibility(\"hidden\"), noinline))";
    let visible = "__attribute__((weak, noinline))";
    for (before, after) in [(visible, hidden), (hidden, visible)] {
        let Some(p) = Project::new() else { return };
        let main = p.object("main.c", main);
        let a = p.object("a.c", &format!("{hidden} int shared(void) {{ return 1; }}\n"));
        let b = |attribute: &str| {
            p.object(
                "b.c",
                &format!(
                    "{attribute} int shared(void) {{ return 2; }}\n\
                     int b_fn(void) {{ return shared() + 10; }}\n"
                ),
            )
        };
        p.expect_no_patch(&[&main, &a, &b(before)], true);
        p.settle();
        let b = b(after);
        let (out, stats) = link_incremental(&p, &[&main, &a, &b], true);
        let (scratch, _) = p.link("scratch", &[&main, &a, &b], false);
        let kind = symbol_types(&out).get("_shared").cloned();
        assert_eq!(kind, symbol_types(&scratch).get("_shared").cloned());
        assert_eq!(kind.as_deref(), Some(if after == hidden { "t" } else { "T" }));
        let exported = exports(&out).iter().any(|(name, _)| name == "_shared");
        assert_eq!(exported, after == visible, "{stats}");
        check_stdout(&out, if after == visible { "2 12\n" } else { "1 11\n" });
    }
}

/// An archive that loses the member whose strong definition won leaves
/// the name to another member's hidden weak copy, which lost before and
/// which the image therefore did not hold: the patch places that copy, a
/// local symbol as in a full link, rather than keep the freed member's
/// address.
#[test]
fn incremental_patches_place_the_weak_copy_a_lost_member_overrode() {
    let Some(p) = Project::new() else { return };
    let main = |extra: &str| {
        p.object(
            "main.c",
            &format!(
                "int printf(const char *, ...);\nint f(void);\nint g(void);\n{extra}\
                 int main(void) {{ printf(\"%d\\n\", f() + g()); return 0; }}\n"
            ),
        )
    };
    let two = |add: u32| {
        p.object(
            "two.c",
            &format!(
                "__attribute__((weak, visibility(\"hidden\"), noinline)) int f(void) \
                 {{ return 2; }}\nint g(void) {{ return f() + {add}; }}\n"
            ),
        )
    };
    let one =
        p.object("one.c", "__attribute__((noinline)) int f(void) { return 1; }\nint one_fn(void) { return 7; }\n");
    let main_o = main("int one_fn(void);\nint (*keep)(void) = one_fn;\n");
    let lib = p.archive("libparts.a", &[&one, &two(10)]);
    let out = p.expect_no_patch(&[&main_o, &lib], true);
    assert_eq!(symbol_types(&out).get("_f").map(String::as_str), Some("T"));
    p.settle();
    let main_o = main("");
    let lib = p.archive("libparts.a", &[&two(20)]);
    let out = p.expect_patch(&[&main_o, &lib], true);
    let (scratch, _) = p.link("scratch", &[&main_o, &lib], false);
    assert_eq!(symbol_types(&out), symbol_types(&scratch));
    assert_eq!(symbol_types(&out).get("_f").map(String::as_str), Some("t"));
    check_stdout(&out, "24\n");
}

/// Data that shrinks in place leaves zeros past its new end, as the full
/// link leaves the room past an atom, not its old tail.
#[test]
fn incremental_shrunk_data_leaves_no_stale_tail() {
    let Some(p) = Project::new() else { return };
    let main = p.object(
        "main.c",
        "int printf(const char *, ...);\nextern unsigned table[];\n\
         int main(void) { printf(\"%u\\n\", table[0]); return 0; }\n",
    );
    let table = |count: u32| {
        let values: Vec<String> = (1..=count).map(|value| format!("{}u", value * 11)).collect();
        p.object("table.c", &format!("unsigned table[{count}] = {{{}}};\n", values.join(", ")))
    };
    let out = p.expect_no_patch(&[&main, &table(12)], true);
    let old = bald_test_support_macho::macho::sym_addr(&out, "_table");
    p.settle();
    let out = p.expect_patch(&[&main, &table(7)], true);
    let at = bald_test_support_macho::macho::sym_addr(&out, "_table");
    assert_eq!(at, old, "the table moved");
    let offset = file_offset(&out, at);
    for index in 0..12 {
        let expect = if index < 7 { (index + 1) * 11 } else { 0 };
        assert_eq!(word_at(&out, offset + 4 * index), expect as u32, "table[{index}]");
    }
    check_stdout(&out, "11\n");
}

fn alias_chain(reverse: bool) -> [&'static str; 6] {
    if reverse {
        ["-alias", "_alias", "_chain", "-alias", "_value", "_alias"]
    } else {
        ["-alias", "_value", "_alias", "-alias", "_alias", "_chain"]
    }
}

fn native_alias_flags(reverse: bool, exported: bool) -> Vec<&'static str> {
    let mut flags = Vec::with_capacity(18);
    flags.extend_from_slice(INCREMENTAL);
    flags.extend(["-dylib", "-arch", "arm64", "-platform_version", "macos", "14.0", "14.0"]);
    flags.extend(alias_chain(reverse));
    if exported {
        flags.extend(["-exported_symbol", "_chain"]);
    }
    flags
}

fn alias_export<'a>(exports: &'a str, name: &str) -> Option<&'a str> {
    exports.lines().find(|line| line.split_whitespace().any(|word| word == name))
}

/// A changed alias target must keep the full link's export and symbol metadata,
/// including chains whose original name is filtered out of the export list.
#[test]
fn changed_alias_targets_relink_with_complete_metadata() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for reverse in [false, true] {
        let t = Md::new();
        let mut flags = vec![
            "--no-fork",
            "--stats",
            "-dylib",
            "-install_name",
            "/usr/lib/attributes.dylib",
            "-arch",
            "arm64",
            "-platform_version",
            "macos",
            "11.0",
            "11.0",
            "-undefined",
            "dynamic_lookup",
            "-exported_symbol",
            "_chain",
        ];
        flags.extend(alias_chain(reverse));
        let link = |cached: bool, object: &Path| {
            let dir = t.path(if cached { "cached" } else { "scratch" });
            let (output, stats) = link_image(
                link_command().args(&flags).arg(object),
                dir.join("attributes.dylib"),
                cached.then(|| t.path("cache")),
                "alias relink",
            );
            (std::fs::read(output).unwrap(), stats)
        };
        for source in [
            "int value = 42;",
            "int value = 43;",
            "__attribute__((weak)) int value = 44;",
            "__attribute__((weak)) int value = 45;",
            "__thread int value = 46;",
            "__thread int value = 47;",
            "__attribute__((visibility(\"hidden\"))) int value = 48;",
            "__attribute__((visibility(\"hidden\"))) int value = 49;",
            "__attribute__((weak)) int value(int x) { return x + 1; }",
            "__attribute__((weak)) int value(int x) { volatile int y = x; for (int i = 0; i < 20; ++i) y = y * 3 + x; return y; }",
        ] {
            let object = t.cc("definition.c", source);
            let (cached, stats) = link(true, &object);
            let (scratch, _) = link(false, &object);
            assert!(cached == scratch, "alias metadata differs after {source}: {stats}");
            let (unchanged, stats) = link(true, &object);
            assert!(stats.contains("null-link"), "{stats}");
            assert!(unchanged == scratch);
        }
    }
}

/// Growing an aliased function must keep the native patch path, including when
/// only a chained alias is exported or the original definition is private.
#[test]
fn native_alias_edits_keep_patching() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for (attribute, exported, private) in [
        ("", false, false),
        ("", true, false),
        ("__attribute__((weak))", false, false),
        ("__attribute__((weak))", true, false),
        ("__attribute__((visibility(\"hidden\")))", false, true),
        ("__attribute__((visibility(\"hidden\"),weak))", false, true),
    ] {
        for reverse in [false, true] {
            let t = Md::new();
            let flags = native_alias_flags(reverse, exported);
            let compile = |grow: bool| {
                let body = if grow { "volatile int y = x; y += 1; y *= 3; return y;" } else { "return x + 1;" };
                t.cc_with("definition.c", &format!("{attribute} int value(int x) {{ {body} }}"), &["-O1"])
            };
            let link = |object: &Path| {
                let (out, result) = t.link_to("attributes.dylib", &[object], &flags);
                assert_success(&result, "incremental alias link");
                (out, String::from_utf8_lossy(&result.stderr).into_owned())
            };
            link(&compile(false));
            let (out, stats) = link(&compile(true));
            assert!(patched(&stats), "{attribute}/{exported}/{reverse}: {stats}");
            let exports = exports_text(&out);
            let symbols = nm_with(&["-m"], &out);
            for name in ["_alias", "_chain"] {
                let symbol = symbols.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap();
                // ld64 makes an alias global even of a hidden definition.
                let hidden = exported && name != "_chain";
                assert_eq!(symbol.contains("non-external"), hidden, "{symbol}");
                assert_eq!(symbol.contains(" weak "), !hidden && attribute.contains("weak"), "{symbol}");
                let export = alias_export(&exports, name);
                assert_eq!(export.is_none(), hidden, "{exports}");
                if let Some(export) = export {
                    assert_eq!(export.contains("weak_def"), attribute.contains("weak"), "{export}");
                }
            }
            if !private && !exported && !attribute.contains("weak") {
                let hidden = t.cc_with("definition.c", "__attribute__((visibility(\"hidden\"))) int value(int x) { volatile int y = x; y += 1; y *= 3; return y; }", &["-O1"]);
                let (out, stats) = link(&hidden);
                assert!(patched(&stats), "{stats}");
                let exports = exports_text(&out);
                for name in ["_alias", "_chain"] {
                    assert!(alias_export(&exports, name).is_some(), "{exports}");
                    assert!(
                        nm_with(&["-m"], &out)
                            .lines()
                            .any(|line| line.ends_with(&format!(" {name}")) && !line.contains("non-external"))
                    );
                }
            }
            let (_, stats) = link(&compile(true));
            assert!(stats.contains("null-link") || patched(&stats), "{stats}");
        }
    }
}

/// Absolute aliases must replace old symbols by name, including local aliases
/// hidden by export lists, since their values do not belong to section ranges.
#[test]
fn native_absolute_alias_edits_replace_symbols() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for exported in [false, true] {
        let t = Md::new();
        let flags = native_alias_flags(true, exported);
        let compile = |value| {
            t.cc(
                "absolute.s",
                &format!(".text\n.globl _f\n_f: ret\n.globl _value\n_value = {value}\n.subsections_via_symbols\n"),
            )
        };
        let untouched = t.cc("local.s", ".data\n.globl _unrelated\n_unrelated: .quad 0\n_alias = 99\n");
        let link = |object: &Path| {
            let (out, result) = t.link_to("absolute.dylib", &[object, &untouched], &flags);
            assert_success(&result, "incremental absolute alias link");
            (out, String::from_utf8_lossy(&result.stderr).into_owned())
        };
        link(&compile(16));
        for value in [32, 64] {
            let (out, stats) = link(&compile(value));
            assert!(patched(&stats), "{stats}");
            let symbols = nm_with(&[], &out);
            for name in ["_alias", "_chain"] {
                let entries: Vec<_> = symbols.lines().filter(|line| line.ends_with(&format!(" {name}"))).collect();
                let mut values: Vec<_> = entries
                    .iter()
                    .map(|line| u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap())
                    .collect();
                values.sort_unstable();
                assert_eq!(values, if name == "_alias" { vec![value, 99] } else { vec![value] }, "{symbols}");
            }
            let exports = exports_text(&out);
            for name in ["_alias", "_chain"] {
                assert_eq!(alias_export(&exports, name).is_some(), !exported || name == "_chain", "{exports}");
            }
        }
    }
}

#[track_caller]
fn check_optional_import(image: &Path, weak: bool) {
    let symbols = nm_with(&["-m"], image);
    let optional = symbols.lines().find(|line| line.contains("_optional (from")).unwrap();
    assert_eq!(optional.contains("weak external"), weak, "{symbols}");
}

/// Declaration edits must update dyld's optional-import policy, even when
/// only the nlist flags changed and a code patch otherwise fits.
#[test]
fn incremental_import_strength_changes_patch_binding_policy() {
    for chained in [false, true] {
        let Some(p) = Project::new() else { return };
        let provider = p.object("optional.c", "int optional(void){return 42;}");
        let lib = p.t.path("liboptional.dylib");
        p.t.link_to_ok(
            "liboptional.dylib",
            &[&provider],
            &["-arch", "arm64", "-dylib", "-install_name", lib.to_str().unwrap()],
        );
        let link = |cached: bool, inputs: &[&Path]| {
            let directory = p.t.path(if cached { "cached" } else { "scratch" });
            std::fs::create_dir_all(&directory).unwrap();
            let output = directory.join("app");
            let mut command = p.app_command(INCREMENTAL, chained.then_some("14"), &output, inputs);
            let stats = link_stats(&mut command, cached.then(|| p.t.path("cache")), "import-strength relink");
            (output, stats)
        };
        for (index, weak) in [true, false, true, false].into_iter().enumerate() {
            let object = p.rebuild(
                "main.c",
                &format!(
                    "extern int optional(void) {}; int main(void){{return optional ? optional() : 0;}}",
                    if weak { "__attribute__((weak_import))" } else { "" }
                ),
            );
            let inputs = [object.as_path(), lib.as_path()];
            let (output, stats) = link(true, &inputs);
            if index > 0 {
                assert!(patched(&stats), "{chained}/{index}: {stats}");
            }
            let (scratch, _) = link(false, &inputs);
            // Declaration edits can change code geometry; compare both policies.
            for image in [&output, &scratch] {
                check_optional_import(image, weak);
                let headers = objdump(&["--macho", "--private-headers"], image);
                let weak_load = headers
                    .split("cmd LC_LOAD_WEAK_DYLIB")
                    .skip(1)
                    .any(|command| command.split("Load command").next().unwrap().contains("liboptional.dylib"));
                assert_eq!(weak_load, weak, "{headers}");
            }
            let (_, stats) = link(true, &inputs);
            assert!(stats.contains("null-link"), "{stats}");
            if can_execute_macho() {
                assert_eq!(run(&output).status.code(), Some(42));
                if weak {
                    let hidden = p.t.path("temporarily-hidden.dylib");
                    std::fs::rename(&lib, &hidden).unwrap();
                    let result = run(&output);
                    std::fs::rename(&hidden, &lib).unwrap();
                    assert_eq!(result.status.code(), Some(0), "{result:?}");
                }
            }
        }
    }
}

/// A remaining strong reference keeps the combined import strong. Removing
/// its declaration patches the unchanged weak reference to optional binding.
#[test]
fn incremental_mixed_imports_keep_patching_until_the_last_strong_reference_goes() {
    let Some(p) = Project::new() else { return };
    let provider = p.object("optional.c", "int optional(void){return 42;}");
    let lib = p.t.dylib_ok("liboptional.dylib", &[&provider]);
    let main = p.object(
        "main.c",
        "extern int optional(void) __attribute__((weak_import)); int main(void){return optional ? optional() : 0;}",
    );
    let strong = |value| {
        p.object("strong.c", &format!("extern int optional(void); int helper(void){{return optional()+{value};}}"))
    };
    let object = strong(1);
    p.expect_no_patch(&[&main, &object, &lib], true);
    p.settle();
    strong(2);
    let output = p.expect_patch(&[&main, &object, &lib], true);
    check_optional_import(&output, false);
    p.settle();
    p.object("strong.c", "int helper(void){return 3;}");
    let output = p.expect_patch(&[&main, &object, &lib], true);
    check_optional_import(&output, true);
    p.settle();
    strong(3);
    p.expect_patch(&[&main, &object, &lib], true);
}

/// A forked teardown must record the input generation that produced the output.
#[test]
fn rapid_forked_relinks_do_not_record_new_inputs_against_old_outputs() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc(
        "pointer.s",
        ".section __TEXT,__text,regular,pure_instructions\n\
         .globl _target\n_target: ret\n\
         .section __DATA,__data\n.p2align 3\n.globl _pointer\n_pointer: .quad _target\n",
    );
    let original = std::fs::read(&object).unwrap();
    let field = bald_test_support_macho::image::section(&original, "__data").unwrap().file_offset as usize;
    let output = t.path("app.dylib");
    for index in 0u64..128 {
        let addend = index.wrapping_mul(257);
        let mut bytes = original.clone();
        bytes[field..field + 8].copy_from_slice(&addend.to_le_bytes());
        std::fs::write(&object, bytes).unwrap();
        let linked = Command::new(bald_test_support_base::bald_executable())
            .args(["--stats", "-dylib", "-arch", "arm64", "-platform_version", "macos", "11", "11", "-o"])
            .arg(&output)
            .arg(&object)
            .env("BALD_CACHE", t.path("cache"))
            .checked_as("forked relink");
        let image = std::fs::read(&output).unwrap();
        let target = bald_test_support_macho::image::symbol_table(&image)
            .into_iter()
            .find(|symbol| symbol.name == "_target")
            .unwrap()
            .n_value;
        let pointer = bald_test_support_macho::image::section(&image, "__data").unwrap();
        let value = Le::get_at::<u64>(&image, pointer.file_offset as usize);
        assert_eq!(value, target + addend, "generation {index}: {}", String::from_utf8_lossy(&linked.stderr));
    }
}

/// Skipped without FUSE.
#[test]
#[cfg(unix)]
fn coarse_times_prove_the_output_by_the_digest_it_was_written_with() {
    if Project::new().is_none() {
        return;
    }
    let Some(mount) = CoarseMount::new() else {
        return;
    };
    let p = Project { t: Md { dir: tempfile::tempdir_in(mount.path()).unwrap() }, sdk: Sdk::or_stand_in() };
    let main = p.object("main.c", MAIN);
    let offset_o = p.object("offset.c", &offset(2));
    let scale_o = p.object("scale.c", &scale(1));
    let expect = std::cell::Cell::new("122\n");
    coarse_times_prove_the_output(
        &p.t.path("cached/app"),
        |length| length / 2,
        || p.relink(&[&main, &scale_o, &offset_o], expect.get()),
        || {
            p.object("scale.c", &scale(5));
            expect.set("126\n");
        },
    );
}

/// An incremental relink whose new import a full link would bind to a
/// public library some dylib re-exports, which the image does not load yet,
/// links in full, so the library gets its own load command as in a full
/// link; a new import from a private re-exported library still patches.
#[test]
fn incremental_imports_from_public_reexports_link_in_full() {
    let Some(p) = Project::new() else { return };
    let sdk = p.t.path("umbrella-sdk");
    std::fs::create_dir_all(sdk.join("usr/lib")).unwrap();
    let tbd = |install: &str, symbols: &str| {
        format!(
            "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n\
             install-name: '{install}'\nexports:\n  - targets: [ arm64-macos ]\n\
             \x20   symbols: [ {symbols} ]\n"
        )
    };
    for name in ["libSystem.tbd", "libSystem.B.tbd"] {
        let system = tbd("/usr/lib/libSystem.B.dylib", "dyld_stub_binder, _printf") + "...\n";
        std::fs::write(sdk.join("usr/lib").join(name), system).unwrap();
    }
    let umbrella = tbd("/usr/lib/libUmb.dylib", "_umb").replace(
        "exports:",
        "reexported-libraries:\n  - targets: [ arm64-macos ]\n\
         \x20   libraries: [ '/usr/lib/libPub.dylib', '/usr/local/lib/libPriv.dylib' ]\nexports:",
    );
    std::fs::write(
        sdk.join("usr/lib/libUmb.tbd"),
        umbrella + &tbd("/usr/lib/libPub.dylib", "_pub") + &tbd("/usr/local/lib/libPriv.dylib", "_priv") + "...\n",
    )
    .unwrap();
    let extra = ["-syslibroot", sdk.to_str().unwrap(), "-lUmb"];
    let main = p.object("main.c", "int scale(int);\nint main(int argc, char **argv) { return scale(argc); }\n");
    let link = |calls: &str| {
        p.settle();
        let declared: String = calls.split('+').map(|call| format!("int {call}(void);\n")).collect();
        let body: String = calls.split('+').map(|call| format!(" + {call}()")).collect();
        let scale = p.object("scale.c", &format!("{declared}int scale(int x) {{ return x * 3{body}; }}\n"));
        let (out, stats) = link_incremental_with(&p, &[&main, &scale], false, &extra);
        let image = std::fs::read(out).unwrap();
        let loads: Vec<String> = (load_commands(&image).into_iter())
            .filter(|command| command.cmd == 0xc)
            .map(|command| c_str(&image, command.offset + Le::get_at::<u32>(&image, command.offset + 8) as usize))
            .collect();
        (patched(&stats), loads, stats)
    };
    let (_, loads, _) = link("umb");
    assert_eq!(loads, ["/usr/lib/libSystem.B.dylib", "/usr/lib/libUmb.dylib"]);
    // A private library's symbol binds to the umbrella the image loads.
    let (patch, loads, stats) = link("umb+priv");
    assert!(patch, "{stats}");
    assert_eq!(loads.len(), 2);
    // A public one's makes a full link, which loads it.
    let (patch, loads, stats) = link("umb+priv+pub");
    assert!(!patch, "{stats}");
    assert_eq!(loads, ["/usr/lib/libSystem.B.dylib", "/usr/lib/libUmb.dylib", "/usr/lib/libPub.dylib"]);
}

/// A classic patch rebuilds weak notifications when exports change,
/// including adding the first strong override to a previously empty stream.
#[test]
fn incremental_classic_strong_overrides_refresh_weak_notifications() {
    let Some(project) = Project::new() else {
        return;
    };
    let t = &project.t;
    let dependency = t.path("weak.tbd");
    std::fs::write(&dependency, "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/x/libweak.dylib'\nexports:\n  - targets: [ arm64-macos ]\n    weak-symbols: [ _value ]\n...\n").unwrap();
    let link = |object: &Path, cached: bool| {
        let dir = t.path(if cached { "cached" } else { "scratch" });
        let mut cmd = incremental_dylib("/x/override.dylib", "11");
        cmd.arg("-no_fixup_chains").args([object, dependency.as_path()]);
        link_image(&mut cmd, dir.join("override.dylib"), cached.then(|| t.path("cache")), "weak override relink")
    };
    for (index, source) in [
        "int value=42; int read_value(void){return value;}",
        "int value=43; int read_value(void){return value;}",
        "int other=43; int read_value(void){return other;}",
        "int value=44; int read_value(void){return value;}",
    ]
    .into_iter()
    .enumerate()
    {
        project.settle();
        let object = project.object("override.c", source);
        let (output, stats) = link(&object, true);
        // Dropping the only strong override and adding it back patch too.
        assert_eq!(patched(&stats), index > 0, "{stats}");
        let (scratch, _) = link(&object, false);
        let actual = objdump(&["--macho", "--weak-bind"], &output);
        let expected = objdump(&["--macho", "--weak-bind"], &scratch);
        let strong = |text: &str| {
            text.lines().filter(|line| line.trim_start().starts_with("strong ")).map(str::to_owned).collect::<Vec<_>>()
        };
        assert_eq!(strong(&actual), strong(&expected), "{stats}");
        assert_eq!(strong(&actual).len(), usize::from(index != 2), "{actual}");
    }
}

/// dyld requires ordered streams and strings after symbols on full
/// links and patches, including a growing set of imports and exports.
#[test]
fn incremental_linkedit_tables_stay_ordered_after_relinks() {
    let Some(p) = Project::new() else { return };
    let dependency = p.t.path("ordered.tbd");
    std::fs::write(&dependency, format!("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos, x86_64-macos ]\ninstall-name: '{}'\nexports:\n  - targets: [ arm64-macos, x86_64-macos ]\n    symbols: [ _a, _b ]\n...\n", dependency.display())).unwrap();
    for (arch, target, chained) in [
        ("arm64", "arm64-apple-macos11", false),
        ("x86_64", "x86_64-apple-macos11", false),
        ("arm64", "arm64-apple-macos13", true),
        ("x86_64", "x86_64-apple-macos13", true),
    ] {
        let out = p.t.path(&format!("ordered-{arch}-{chained}.dylib"));
        for (index, source) in [
            "int a(void); int (*pointer)(void)=a; int call(void){return a();}",
            "int a(void); int b(void); int (*pointer)(void)=a; int (*second)(void)=b; int call(void){return a()+b();}",
            "int a(void); int b(void); int (*pointer)(void)=a; int (*second)(void)=b; int call(void){return a()+b()+1;}",
        ].into_iter().enumerate() {
            p.settle();
            let object = p.t.cc_for(target, "ordered.c", source);
            let version = if chained { "13" } else { "11" };
            let result = Command::new(bald_test_support_base::bald_executable())
                .args(["--incremental", "--no-fork", "--stats", "-dylib", "-arch", arch,
                    "-platform_version", "macos", version, version,
                    if chained { "-fixup_chains" } else { "-no_fixup_chains" },
                    "-undefined", "dynamic_lookup"])
                .arg(&object).input_output(&dependency, &out)
                .env("BALD_CACHE", p.t.path(&format!("ordered-cache-{arch}-{chained}"))).checked_as("classic ordered relink");
            let stats = String::from_utf8_lossy(&result.stderr);
            if index > 0 {
                assert!(patched(&stats), "{stats}");
            }
            let data = std::fs::read(&out).unwrap();
            let commands = load_commands(&data);
            let mut previous_end = 0;
            let streams: Vec<_> = if chained {
                [0x8000_0034, 0x8000_0033].into_iter().map(|cmd| {
                    let c = commands.iter().find(|c| c.cmd == cmd).unwrap();
                    (Le::get_at::<u32>(&data, c.offset + 8), Le::get_at::<u32>(&data, c.offset + 12))
                }).collect()
            } else {
                let c = commands.iter().find(|c| c.cmd == 0x8000_0022).unwrap();
                [8, 16, 24, 32, 40].into_iter().map(|field| {
                    (Le::get_at::<u32>(&data, c.offset + field), Le::get_at::<u32>(&data, c.offset + field + 4))
                }).collect()
            };
            for (offset, size) in streams {
                if size != 0 {
                    assert!(offset >= previous_end, "dyld streams out of order: {arch}, chained={chained}, edit {index}: {offset} < {previous_end}");
                    previous_end = offset + size;
                }
            }
            let sym = load_commands(&data).into_iter().find(|c| c.cmd == 2).unwrap();
            assert!(Le::get_at::<u32>(&data, sym.offset + 8) >= previous_end, "symbols precede dyld streams");
            let symbol_end = Le::get_at::<u32>(&data, sym.offset + 8) + Le::get_at::<u32>(&data, sym.offset + 12) * 16;
            assert!(Le::get_at::<u32>(&data, sym.offset + 16) >= symbol_end, "strings precede symbols");
            let exports = exports_text(&out);
            assert!(exports.contains("_call") && exports.contains("_pointer"), "{exports}");
            assert_eq!(exports.contains("_second"), index > 0, "{exports}");
        }
    }
}

/// Read MH_BINDS_TO_WEAK from the Mach-O header.
fn binds_weakly(path: &Path) -> bool {
    Le::get_at::<u32>(&std::fs::read(path).unwrap(), 24) & 0x10000 != 0
}

/// An image can initially export weak definitions without referencing them.
/// An edit adding the first reference must install dyld coalescing fixups.
#[test]
fn incremental_first_reference_to_exported_weak_definition_coalesces() {
    let Some(p) = Project::new() else { return };
    let anchor = p.object("weak-anchor.c", "int anchor=1; void _tlv_bootstrap(void){}");
    let defs = "__attribute__((weak)) int value=7; __attribute__((weak)) int target(void){return 7;} \
        __attribute__((weak)) __thread int local=7;";
    for chained in [false, true] {
        for separate in [false, true] {
            for (label, body) in [
                ("got", "int get(void){return value;}"),
                ("call", "int get(void){return target();}"),
                ("pointer", "int *pointer=&value; int get(void){return *pointer;}"),
                ("tlv", "int get(void){return local;}"),
            ] {
                let key = format!("first-weak-{chained}-{separate}-{label}");
                let definition = p.object(&format!("{key}-def.c"), defs);
                let link = |object: &Path, cached: bool| {
                    let dir = p.t.path(&format!("{key}-{}", if cached { "cached" } else { "fresh" }));
                    let mut cmd = bald_test_support_macho::macho::incremental_import_command(chained, "/x/weak.dylib");
                    cmd.arg(&anchor);
                    if separate {
                        cmd.arg(&definition);
                    }
                    link_image(
                        cmd.arg(object),
                        dir.join("weak.dylib"),
                        cached.then(|| p.t.path(&format!("{key}-cache"))),
                        "first weak reference link",
                    )
                };
                let source = |body: &str| {
                    format!(
                        "extern int anchor; {} {body}",
                        if separate { "extern int value; int target(void); extern __thread int local;" } else { defs }
                    )
                };
                let object = p.object(&format!("{key}.c"), &source("int get(void){return anchor;}"));
                let (initial, _) = link(&object, true);
                // Weak exports set MH_BINDS_TO_WEAK even before the first
                // location needs coalescing. Inspect the actual fixups rather
                // than using that header bit as a reference counter.
                assert!(binds_weakly(&initial));
                // Apple's objdump prints no chained import names, so read them.
                let fixups = |image: &Path| {
                    if chained {
                        let imports = chained_imports(&std::fs::read(image).unwrap());
                        imports.into_iter().map(|(name, _)| name + "\n").collect()
                    } else {
                        objdump(&["--macho", "--weak-bind"], image)
                    }
                };
                let initial_fixups = fixups(&initial);
                assert!(
                    !["_value", "_target", "_local"].iter().any(|name| initial_fixups.contains(name)),
                    "fixture already binds weakly: {initial_fixups}"
                );
                let object = p.rebuild(&format!("{key}.c"), &source(body));
                let (cached, stats) = link(&object, true);
                let (fresh, _) = link(&object, false);
                assert!(binds_weakly(&fresh), "fresh link must coalesce {key}");
                assert_eq!(
                    binds_weakly(&cached),
                    binds_weakly(&fresh),
                    "{key}: cached link misses first weak binding:\n{stats}"
                );
                let symbol = match label {
                    "call" => "_target",
                    "tlv" => "_local",
                    _ => "_value",
                };
                let fresh_fixups = fixups(&fresh);
                let cached_fixups = fixups(&cached);
                assert!(fresh_fixups.contains(symbol), "fresh link must bind {symbol}: {fresh_fixups}");
                assert_eq!(
                    cached_fixups.matches(symbol).count(),
                    fresh_fixups.matches(symbol).count(),
                    "{key}: cached binding differs: {cached_fixups}"
                );
                // A later edit must not read past the slot dyld now binds.
                if label == "tlv" {
                    let object = p.rebuild(&format!("{key}.c"), &source("int get(void){return local+1;}"));
                    let (cached, _) = link(&object, true);
                    let (fresh, _) = link(&object, false);
                    let loads = |image: &Path| objdump(&["-d", "--no-show-raw-insn"], image).matches("ldr").count();
                    assert_eq!(loads(&cached), loads(&fresh), "{key}: the edit skips the bound slot");
                }
                if separate && label == "got" {
                    let object = p.rebuild(&format!("{key}.c"), &source("int get(void){return value+1;}"));
                    let (_, stats) = link(&object, true);
                    assert!(
                        !stats.contains("changed references need weak dyld coalescing"),
                        "an existing coalesced GOT slot needs no new lookup metadata: {stats}"
                    );
                }
            }
        }
    }
}

#[test]
fn incremental_new_flat_references_and_hidden_weak_controls() {
    let Some(p) = Project::new() else { return };
    let anchor = p.object("flat-anchor.c", "int anchor=1;");
    for chained in [false, true] {
        for flat in [false, true] {
            let key = format!("lookup-{chained}-{flat}");
            let defs = if flat { "int value=7;" } else { "__attribute__((weak,visibility(\"hidden\"))) int value=7;" };
            let definition = p.object(&format!("{key}-def.c"), defs);
            let object_name = format!("{key}.c");
            let link = |object: &Path, cached: bool| {
                let dir = p.t.path(&format!("{key}-{cached}"));
                let mut cmd = bald_test_support_macho::macho::incremental_import_command(chained, "/x/lookup.dylib");
                if flat {
                    cmd.arg("-flat_namespace");
                }
                cmd.args([&anchor, &definition]);
                link_image(
                    cmd.arg(object),
                    dir.join("lookup.dylib"),
                    cached.then(|| p.t.path(&format!("{key}-cache"))),
                    "lookup relink",
                )
            };
            let object = p.object(&object_name, "extern int anchor,value; int get(void){return anchor;}");
            link(&object, true);
            let object = p.rebuild(&object_name, "extern int anchor,value; int get(void){return anchor+1;}");
            let (_, stats) = link(&object, true);
            assert!(patched(&stats), "edits without lookup references should patch: {stats}");
            let object = p.rebuild(&object_name, "extern int anchor,value; int get(void){return anchor+value;}");
            let (cached, stats) = link(&object, true);
            let (fresh, _) = link(&object, false);
            let binding = |path: &Path| bald_test_support_macho::macho::fixups_text(path).contains("_value");
            assert_eq!(binding(&fresh), flat, "fixture lookup classification");
            assert_eq!(binding(&cached), binding(&fresh), "{key}: missing flat lookup:\n{stats}");
            if !flat {
                assert!(patched(&stats), "hidden weak references should patch: {stats}");
            }
            let object = p.rebuild(&object_name, "extern int anchor,value; int get(void){return anchor+value+1;}");
            let (_, stats) = link(&object, true);
            assert!(patched(&stats), "existing lookup slots should remain patchable: {stats}");
        }
    }
}

#[test]
fn incremental_executable_weak_references_check_dependency_identity() {
    let Some(p) = Project::new() else { return };
    let anchor = p.object("exec-anchor.c", "int anchor=1;");
    for chained in [false, true] {
        for overlap in [false, true] {
            let key = format!("exec-weak-{chained}-{overlap}");
            let stub = p.t.path(&format!("{key}.tbd"));
            std::fs::write(&stub, format!("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '{}'\nexports:\n  - targets: [ arm64-macos ]\n    weak-symbols: [ {} ]\n...\n", stub.display(), if overlap { "_value" } else { "_unrelated" })).unwrap();
            let version = if chained { "13" } else { "11" };
            let target = ["-arch", "arm64", "-platform_version", "macos", version, version];
            let link = |object: &Path, cached: bool| {
                let out = p.t.path(&format!("{key}-{cached}")).join("app");
                let mut cmd = Command::new(bald_test_support_base::bald_executable());
                cmd.args(INCREMENTAL).args(target).args([object, stub.as_path(), &anchor]);
                link_image(&mut cmd, out, cached.then(|| p.t.path(&format!("{key}-cache"))), "executable weak relink")
            };
            let source = |body: &str| {
                format!(
                    "extern int anchor; __attribute__((weak)) int value=7; int get(void){{{body}}} int main(void){{return get();}}"
                )
            };
            let name = format!("{key}.c");
            let object = p.object(&name, &source("return anchor;"));
            link(&object, true);
            let object = p.rebuild(&name, &source("return anchor+value;"));
            let (cached, stats) = link(&object, true);
            let (fresh, _) = link(&object, false);
            let reference = p.t.path(&format!("{key}-reference"));
            assert_success(
                &bald_test_support_lld::reference_lld(bald_test_support_lld::Flavor::Ld64Lld)
                    .args(target)
                    .args([object.as_path(), stub.as_path(), anchor.as_path()])
                    .arg("-o")
                    .arg(&reference)
                    .output()
                    .unwrap(),
                "reference executable weak binding",
            );
            assert_eq!(binds_weakly(&fresh), binds_weakly(&reference));
            assert_eq!(binds_weakly(&cached), binds_weakly(&reference), "{key}: {stats}");
            // Executables coalesce public weak definitions even without a
            // matching dylib export. Once established, their slots can patch.
            let object = p.rebuild(&name, &source("return anchor+value+1;"));
            let (_, stats) = link(&object, true);
            assert!(patched(&stats), "existing coalescing slots should patch: {key}: {stats}");
        }
    }
}

#[test]
fn x86_64_self_addresses_pull_unchanged_consumers() {
    check_x86_64_self_addresses(false);
}

#[test]
fn x86_64_self_addresses_grow_at_the_section_tail() {
    check_x86_64_self_addresses(true);
}

fn check_x86_64_self_addresses(tail: bool) {
    bald_test_support_host_tools::skip_unless!(have_tools());
    // A resolved address may name the function, or an arbitrary addend
    // beyond either end of its atom. All must preserve the public address.
    for addend in [None, Some(0i64), Some(65536), Some(-65536)] {
        let t = Md::new();
        let compiler = ["clang", "-target", "x86_64-apple-macos11"];
        let flags = ["-O1", "-fPIC", "-fvisibility=hidden"];
        let body = |nops: usize| {
            let nops = "nop\\n".repeat(nops);
            if let Some(addend) = addend {
                format!(
                    "extern volatile unsigned long callback; int run(int x) {{ unsigned long here; __asm__ volatile(\"{nops}leaq _run{addend:+}(%%rip), %0\" : \"=r\"(here)); return callback == here ? x + 7 : -1; }}"
                )
            } else {
                format!(
                    "extern int (*volatile callback)(int); int run(int x) {{ __asm__ volatile(\"{nops}\"); return callback == run ? x + 7 : -1; }}"
                )
            }
        };
        let other_source = addend.map_or_else(
            || "int run(int); int (*volatile callback)(int) = run; int entry(void) { return run(4); }".to_owned(),
            |addend| format!("int run(int); volatile unsigned long callback = (unsigned long)run {addend:+}; int entry(void) {{ return run(4); }}"),
        );
        let function = t.compile(&compiler, "self.c", &body(0), &flags);
        let other = t.compile(&compiler, "other.c", &other_source, &flags);
        let link = |scratch: bool| {
            let folder = t.path(if scratch { "scratch" } else { "cached" });
            std::fs::create_dir_all(&folder).unwrap();
            let out = folder.join("self.dylib");
            let mut command = link_command();
            command
                .args(INCREMENTAL)
                .args(["-dylib", "-arch", "x86_64", "-platform_version", "macos", "11", "11", "-no_fixup_chains"])
                .output_file(&out)
                .args(if tail { [&other, &function] } else { [&function, &other] });
            let stats = link_stats(&mut command, (!scratch).then(|| t.path("self.cache")), "self-address link");
            (out, stats)
        };
        assert!(!patched(&link(false).1));
        assert!(link(false).1.contains("null-link"));
        t.compile(&compiler, "self.c", &body(160), &flags);
        let (_, stats) = link(false);
        assert!(patched(&stats), "{stats}");
        // Full fallbacks can use the retained hot-object ordering.
        let (_, scratch_stats) = link(true);
        assert!(!patched(&scratch_stats) && !scratch_stats.contains("null-link"));
    }
}

/// Reusing a symbol's name must not shift the signature on every edit. The
/// structural checks run with the stand-in SDK on Linux as well as macOS.
#[test]
fn repeated_edits_reuse_symbol_names_and_keep_the_signature_in_place() {
    use bald_test_support_macho::image::{LC_CODE_SIGNATURE, LC_SYMTAB};
    for debug in [false, true] {
        let Some(p) = Project::new() else { return };
        let main = p.object("main.c", MAIN);
        let offset_o = p.object("offset.c", &offset(2));
        let flags = if debug { vec!["-O1", "-g"] } else { vec!["-O1"] };
        let scale_o = p.t.cc_with("scale.c", &scale(1), &flags);
        link_incremental(&p, &[&main, &scale_o, &offset_o], true);
        let mut previous = None;
        for value in 2..7 {
            p.settle();
            let scale_o = p.t.cc_with("scale.c", &scale(value), &flags);
            let (out, stats) = link_incremental(&p, &[&main, &scale_o, &offset_o], true);
            assert!(patched(&stats), "debug={debug} value={value}: {stats}");
            let bytes = std::fs::read(&out).unwrap();
            let commands = load_commands(&bytes);
            let symtab = commands.iter().find(|c| c.cmd == LC_SYMTAB).unwrap();
            let signature = commands.iter().find(|c| c.cmd == LC_CODE_SIGNATURE).unwrap();
            let layout =
                (Le::get_at::<u32>(&bytes, symtab.offset + 20), Le::get_at::<u32>(&bytes, signature.offset + 8));
            if let Some(previous) = previous {
                assert_eq!(layout, previous, "duplicate symbol names grew LINKEDIT: {stats}");
            }
            previous = Some(layout);
            check_stdout(&out, &format!("{}\n", 121 + value));
        }
    }
}

/// SDKs retain old deployment directives in otherwise ordinary stubs. New
/// imports must use the same hide/add policy as the full link, on every host.
#[test]
fn incremental_imports_apply_sdk_deployment_directives() {
    let Some(mut p) = Project::new() else { return };
    p.sdk = Sdk::stand_in();
    for name in ["libSystem.tbd", "libSystem.B.tbd"] {
        let path = Path::new(p.sdk.lib_dir()).join(name);
        let stub = std::fs::read_to_string(&path).unwrap();
        let stub = stub.replace("_printf,", "_printf, '$ld$hide$os10.4$_puts', '$ld$add$os14.0$_new_api',");
        std::fs::write(path, stub).unwrap();
    }
    let padding = p.object("padding.c", "const char padding[65536] = {1};");
    let main = p.object("main.c", "int main(void) { return 0; }");
    link_incremental(&p, &[&main, &padding], true);
    let main = p.rebuild("main.c", "extern int new_api(void); int main(void) { return new_api(); }");
    p.expect_patch(&[&main, &padding], true);
}

/// Run bald as `link` (`incremental`: as `link_incremental`) would, but
/// aborting just before the final cache marker
/// (`BALD_INTERNAL_TEST_COMMIT_CRASH`), every other cache field written.
#[cfg(unix)]
fn crashed_relink(p: &Project, inputs: &[&Path], incremental: bool) {
    use std::os::unix::process::ExitStatusExt as _;
    let (dir, cache) = if incremental { ("inc", "inc-cache") } else { ("cached", "relink-cache") };
    let flags = if incremental { INCREMENTAL } else { &["--no-fork", "--stats"] };
    let out = p
        .app_command(flags, None, &p.t.path(dir).join("app"), inputs)
        .env("BALD_CACHE", p.t.path(cache))
        .env("BALD_INTERNAL_TEST_COMMIT_CRASH", "1")
        .output()
        .unwrap();
    assert_eq!(
        out.status.signal(),
        Some(libc::SIGABRT),
        "the patch did not reach its commit: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A crash after a patch wrote everything but the final output identity
/// must leave a cache no relink trusts, for the plain patch and the
/// incremental one: the next link is full, and matches a scratch link.
#[cfg(unix)]
#[test]
fn a_crash_before_the_commit_marker_forces_a_full_link() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", MAIN);
    let lib = p.offset_archive(&offset(2));
    let scale_o = p.object("scale.c", &scale(1));
    p.relink(&[&main, &scale_o, &lib], "122\n");
    let scale_o = p.rebuild("scale.c", &scale(5));
    crashed_relink(&p, &[&main, &scale_o, &lib], false);
    let stats = p.relink(&[&main, &scale_o, &lib], "126\n");
    assert!(!patched(&stats) && !stats.contains("null-link"), "{stats}");

    p.expect_no_patch(&[&main, &scale_o, &lib], false);
    let scale_o = p.rebuild("scale.c", &scale(9));
    crashed_relink(&p, &[&main, &scale_o, &lib], true);
    let (out, stats) = link_incremental(&p, &[&main, &scale_o, &lib], false);
    assert!(!patched(&stats) && !stats.contains("null-link"), "{stats}");
    let (scratch, _) = p.link("scratch-inc", &[&main, &scale_o, &lib], false);
    check_stdout(&out, "130\n");
    check_stdout(&scratch, "130\n");
}

/// On x86-64 too, the object defining a function that moves behind a thunk
/// loads its address from a GOT slot holding the thunk, where the rest of
/// the image points, rather than relaxing the load to the moved body.
#[test]
fn incremental_moved_x86_64_function_keeps_one_address_through_its_got_load() {
    let Some(p) = Project::new() else { return };
    let target = "x86_64-apple-macos11";
    let source = |steps: usize| {
        let body = "    nop\n".repeat(steps);
        format!(
            ".text\n.globl _f\n.p2align 4\n_f:\n{body}    ret\n\
             .globl _get_f\n_get_f:\n    movq _f@GOTPCREL(%rip), %rax\n    ret\n\
             .subsections_via_symbols\n"
        )
    };
    let user = p.t.cc_for(
        target,
        "user.c",
        "void f(void);\nvoid *get_f(void);\nvoid *tab[] = {(void *)f};\n\
         int main(void) { return get_f() == tab[0] ? 0 : 1; }\n",
    );
    let out = p.t.path("inc/app");
    std::fs::create_dir_all(p.t.path("inc")).unwrap();
    let link = |object: &Path| {
        let mut command = Command::new(bald_test_support_base::bald_executable());
        command.args(INCREMENTAL).args(["-arch", "x86_64", "-platform_version", "macos", "14.0", "14.0"]);
        command.arg("-syslibroot").arg(&p.sdk.path).arg("-lSystem").output_file(&out).arg(&user).arg(object);
        link_stats(&mut command, Some(p.t.path("inc-cache")), "bald --incremental")
    };
    link(&p.t.cc_for(target, "f.s", &source(1)));
    p.settle();
    let stats = link(&p.t.cc_for(target, "f.s", &source(300)));
    assert!(patched(&stats), "{stats}");
    let f = bald_test_support_macho::macho::sym_addr(&out, "_f");
    // Read the chains here: Xcode's llvm-objdump (LLVM 17) prints no
    // chained fixups under --dyld-info.
    let image = std::fs::read(&out).unwrap();
    let got = bald_test_support_macho::image::section(&image, "__got").expect("no __got section");
    let rebases: Vec<(u64, u64)> = chained_rebases(&image)
        .into_iter()
        .filter(|&(site, _)| (got.address..got.address + got.size).contains(&site))
        .collect();
    assert_eq!(rebases, [(got.address, f)], "{}", objdump(&["--macho", "--chained-fixups"], &out));
}

/// Each chained rebase of a 64-bit image (DYLD_CHAINED_PTR_64 or
/// DYLD_CHAINED_PTR_64_OFFSET), as (site, target) addresses.
fn chained_rebases(d: &[u8]) -> Vec<(u64, u64)> {
    use bald_test_support_macho::image::{LC_DYLD_CHAINED_FIXUPS, segments};
    let Some(command) = load_commands(d).into_iter().rfind(|c| c.cmd == LC_DYLD_CHAINED_FIXUPS) else {
        return Vec::new();
    };
    let at = Le::get_at::<u32>(d, command.offset + 8) as usize;
    let b = &d[at..at + Le::get_at::<u32>(d, command.offset + 12) as usize];
    let segs = segments(d);
    let base = segs.iter().map(|s| s.vmaddr).filter(|&a| a != 0).min().unwrap_or(0);
    let starts = Le::get_at::<u32>(b, 4) as usize;
    let mut rebases = Vec::new();
    for (i, seg) in segs.iter().take(Le::get_at::<u32>(b, starts) as usize).enumerate() {
        let offset = Le::get_at::<u32>(b, starts + 4 + i * 4) as usize;
        if offset == 0 {
            continue;
        }
        let p = starts + offset;
        let page_size = u64::from(Le::get_at::<u16>(b, p + 4));
        let format = Le::get_at::<u16>(b, p + 6);
        assert!(matches!(format, 2 | 6), "unsupported chained pointer format {format}");
        let segment_offset = Le::get_at::<u64>(b, p + 8);
        for page in 0..usize::from(Le::get_at::<u16>(b, p + 20)) {
            let start = Le::get_at::<u16>(b, p + 22 + page * 2);
            if start == 0xffff {
                continue;
            }
            let mut at = segment_offset + page as u64 * page_size + u64::from(start);
            loop {
                let raw = Le::get_at::<u64>(d, (seg.fileoff + at - segment_offset) as usize);
                if raw >> 63 == 0 {
                    let low = raw & 0xf_ffff_ffff;
                    let target = if format == 2 { low | (((raw >> 36) & 0xff) << 56) } else { base + low };
                    rebases.push((seg.vmaddr + at - segment_offset, target));
                }
                match (raw >> 51) & 0xfff {
                    0 => break,
                    next => at += next * 4,
                }
            }
        }
    }
    rebases
}

/// Each object that registers a C++ destructor passes `___dso_handle`, which
/// no object defines. A patch took it for a definition that had gone, and so
/// every edit of such an object linked in full.
#[test]
fn objects_that_name_the_image_header_patch() {
    let Some(p) = Project::new() else { return };
    for target in ["arm64-apple-macos14", "x86_64-apple-macos14"] {
        let arch = target.split('-').next().unwrap();
        let object = |value: usize| {
            let body = "    v += 1; v -= 1;\n".repeat(value);
            let source = format!(
                "extern char __dso_handle __attribute__((visibility(\"hidden\")));\nextern char _mh_execute_header;\n\
                 char *handle = &__dso_handle, *header = &_mh_execute_header;\n\
                 int main(void) {{\n    volatile int v = {value};\n{body}    return v + (handle != &__dso_handle);\n}}\n"
            );
            p.t.compile(&["clang", "-target", target], "main.c", &source, &["-O0"])
        };
        let dir = p.t.path(arch);
        std::fs::create_dir_all(&dir).unwrap();
        let out = dir.join("app");
        let link = |object: &Path| {
            let mut command = Command::new(bald_test_support_base::bald_executable());
            command.args(INCREMENTAL).args(["-arch", arch, "-platform_version", "macos", "14.0", "14.0"]);
            command.arg("-syslibroot").arg(&p.sdk.path).arg("-lSystem").output_file(&out).arg(object);
            let stats = link_stats(&mut command, Some(dir.join("cache")), "bald --incremental");
            p.settle();
            stats
        };
        link(&object(1));
        for value in [2, 90, 3] {
            let stats = link(&object(value));
            assert!(patched(&stats), "{arch} {value}: {stats}");
            let image = std::fs::read(&out).unwrap();
            let header = bald_test_support_macho::macho::sym_addr(&out, "__mh_execute_header");
            let pointers = chained_rebases(&image);
            for name in ["_handle", "_header"] {
                let at = bald_test_support_macho::macho::sym_addr(&out, name);
                assert!(pointers.contains(&(at, header)), "{arch} {value}: {name} in {pointers:x?}");
            }
        }
    }
}

/// Clang puts the initializers of C++ statics in `__StaticInit`, which a full
/// link adds to `__text`, and they name `___dso_handle`: at 0 in a dylib.
#[test]
fn objects_with_static_initializers_patch() {
    let Some(p) = Project::new() else { return };
    let object = |arch: &str, value: usize| {
        let body = "    v += 1; v -= 1;\n".repeat(value);
        let source = format!(
            "extern \"C\" int seen;\nstruct Counter {{ int n; Counter(int v) : n(v) {{ seen += v; }} ~Counter() {{ seen -= n; }} }};\n\
             static Counter counter({value});\n\
             extern \"C\" int f(void) {{\n    volatile int v = {value};\n{body}    return v + counter.n;\n}}\n"
        );
        p.t.compile(&["clang", "-target", &format!("{arch}-apple-macos14")], "f.cpp", &source, &["-O0"])
    };
    for arch in ["arm64", "x86_64"] {
        let other = p.t.compile(&["clang", "-target", &format!("{arch}-apple-macos14")], "seen.c", "int seen;\n", &[]);
        for dylib in [true, false] {
            let dir = p.t.path(&format!("{arch}-{dylib}"));
            std::fs::create_dir_all(&dir).unwrap();
            let main = p.t.compile(
                &["clang", "-target", &format!("{arch}-apple-macos14")],
                "main.c",
                "int f(void);\nint main(void) { return f(); }\n",
                &[],
            );
            let out = dir.join("out");
            let link = |object: &Path| {
                let mut command = Command::new(bald_test_support_base::bald_executable());
                command.args(INCREMENTAL).args(["-arch", arch, "-platform_version", "macos", "14.0", "14.0"]);
                command.arg("-syslibroot").arg(&p.sdk.path).args(["-lSystem", "-undefined", "dynamic_lookup"]);
                if dylib {
                    command.args(["-dylib", "-install_name", "@rpath/out"]);
                } else {
                    command.arg(&main);
                }
                command.output_file(&out).arg(&other).arg(object);
                let stats = link_stats(&mut command, Some(dir.join("cache")), "bald --incremental");
                p.settle();
                stats
            };
            link(&object(arch, 1));
            for value in [2, 90, 3] {
                let stats = link(&object(arch, value));
                assert!(patched(&stats), "{arch}, dylib {dylib}, {value}: {stats}");
            }
        }
    }
}

/// A body that moves behind a thunk keeps a symbol of its own, as a fresh
/// link names its code: the exported name stays on the thunk, and a local
/// of the same name marks the body, so backtraces and profilers do not
/// blame whatever symbol precedes it.
#[test]
fn incremental_moved_body_keeps_a_symbol_of_its_name() {
    let Some(p) = Project::new() else { return };
    let target = "x86_64-apple-macos11";
    let source = |steps: usize| {
        let body = "    nop\n".repeat(steps);
        format!(".text\n.globl _f\n.p2align 4\n_f:\n{body}    ret\n.globl _g\n_g:\n    ret\n.subsections_via_symbols\n")
    };
    let user = p.t.cc_for(target, "user.c", "void f(void);\nvoid g(void);\nint main(void) { f(); g(); return 0; }\n");
    let out = p.t.path("inc/app");
    std::fs::create_dir_all(p.t.path("inc")).unwrap();
    let link = |object: &Path| {
        let mut command = Command::new(bald_test_support_base::bald_executable());
        command.args(INCREMENTAL).args(["-arch", "x86_64", "-platform_version", "macos", "14.0", "14.0"]);
        command.arg("-syslibroot").arg(&p.sdk.path).arg("-lSystem").output_file(&out).arg(&user).arg(object);
        link_stats(&mut command, Some(p.t.path("inc-cache")), "bald --incremental")
    };
    link(&p.t.cc_for(target, "f.s", &source(1)));
    p.settle();
    let stats = link(&p.t.cc_for(target, "f.s", &source(300)));
    assert!(patched(&stats), "{stats}");
    let symbols = nm_with(&["-n"], &out);
    let named: Vec<(u64, &str)> = (symbols.lines())
        .filter(|line| line.ends_with(" _f"))
        .map(|line| (u64::from_str_radix(&line[..16], 16).unwrap(), &line[17..18]))
        .collect();
    let [(thunk, "T"), (body, "t")] = named[..] else { panic!("{symbols}") };
    let range = [format!("--start-address={thunk:#x}"), format!("--stop-address={:#x}", thunk + 5)];
    let thunk_code = objdump(&["-d", "--no-show-raw-insn", &range[0], &range[1]], &out);
    assert!(
        thunk_code.contains(&format!("{body:x}")),
        "the thunk does not jump to the named body:\n{thunk_code}\n{symbols}"
    );
}

/// The jump at a moved function's old place also has a debug-map entry whose
/// name ends in `.island`, since LLDB steps through code so named: one for
/// each jump however often it is patched, before every object's group, where
/// dsymutil does not look it up. `nm` and `dladdr` skip such entries.
#[test]
fn a_debugger_steps_through_the_jump_to_a_moved_function() {
    let Some(p) = Project::new() else { return };
    for target in ["arm64-apple-macos11", "x86_64-apple-macos11"] {
        let arch = target.split('-').next().unwrap();
        let compile =
            |name: &str, source: &str| p.t.compile(&["clang", "-target", target], name, source, &["-g", "-O0"]);
        let user =
            |value: u32| compile("user.c", &format!("int grows(int);\nint main(void) {{ return grows({value}); }}\n"));
        let grows = |n: usize| {
            let body = "    v += 1; v -= 1;\n".repeat(n);
            compile("grows.c", &format!("int grows(int x) {{\n    volatile int v = x;\n{body}    return v;\n}}\n"))
        };
        let dir = p.t.path(arch);
        std::fs::create_dir_all(&dir).unwrap();
        let out = dir.join("app");
        let (user_o, grows_o) = (user(3), grows(0));
        let link = || {
            let mut command = Command::new(bald_test_support_base::bald_executable());
            command.args(INCREMENTAL).args(["-arch", arch, "-platform_version", "macos", "14.0", "14.0"]);
            command.arg("-syslibroot").arg(&p.sdk.path).arg("-lSystem").output_file(&out).arg(&grows_o).arg(&user_o);
            let stats = link_stats(&mut command, Some(dir.join("cache")), "bald --incremental");
            p.settle();
            stats
        };
        let symbols = || bald_test_support_macho::image::symbol_table(&std::fs::read(&out).unwrap());
        link();
        assert!(symbols().iter().all(|symbol| !symbol.name.contains(".island")));
        for (edit, moved) in [(60, true), (140, true), (141, true), (0, false)] {
            if moved {
                grows(edit)
            } else {
                user(4)
            };
            let stats = link();
            assert!(patched(&stats), "{arch} {edit}: {stats}");
            let symbols = symbols();
            let at = |n_type: u8| -> Vec<u64> {
                let named = symbols.iter().filter(|symbol| symbol.n_type == n_type && symbol.name == "_grows");
                named.map(|symbol| symbol.n_value).collect()
            };
            // The exported name is the jump's, and the local one the body's.
            let ([jump], [body]) = (&at(0xf)[..], &at(0xe)[..]) else { panic!("{arch} {edit}: {symbols:?}") };
            assert_ne!(jump, body, "{arch} {edit}");
            let islands = symbols.iter().filter(|symbol| symbol.name.contains(".island")).count();
            let first = &symbols[0];
            assert_eq!((islands, &first.name[..], first.n_type, first.n_value), (1, "_grows.island", 0x20, *jump));
            assert_eq!(symbols[1].n_type, 0x64, "{arch} {edit}: {symbols:?}");
            assert!(!nm_with(&[], &out).contains(".island"));
            if let Ok(run) = Command::new("dsymutil").arg("-dump-debug-map").arg(&out).output() {
                let text = String::from_utf8_lossy(&run.stderr);
                assert!(!text.contains("island"), "{arch} {edit}: {text}");
                let map = String::from_utf8_lossy(&run.stdout).into_owned();
                assert_eq!(map.matches("sym: _grows").count(), 1, "{arch} {edit}: {map}");
            }
            // LLDB takes the entry's name for the jump, and steps by it.
            let lookup = ["-b", "-o", &format!("image lookup --address {jump:#x}")].map(str::to_owned);
            if let Ok(run) = Command::new("lldb").args(lookup).arg(&out).output()
                && run.status.success()
            {
                let text = String::from_utf8_lossy(&run.stdout);
                assert!(text.contains("`grows.island"), "{arch} {edit}: {text}");
            }
        }
    }
}

/// Link `inputs` with `extra` through the cache, and check it against a
/// scratch link; returns the cached link's stats.
#[track_caller]
fn cached_agrees(p: &Project, extra: &[&std::ffi::OsStr], inputs: &[&Path]) -> String {
    let link = |dir: &str, cache: bool| {
        let out = p.t.path(dir).join("app");
        std::fs::create_dir_all(out.parent().unwrap()).unwrap();
        let mut command = p.app_command(&["--no-fork", "--stats"], None, &out, inputs);
        let stats = link_stats(command.args(extra), cache.then(|| p.t.path("relink-cache")), "bald");
        (std::fs::read(&out).unwrap(), stats)
    };
    let (cached, stats) = link("cached", true);
    let (scratch, _) = link("scratch", false);
    assert!(cached == scratch, "the cached output differs from a scratch link:\n{stats}");
    stats
}

/// A dylib of `objects` named `install`, linked from scratch.
fn search_dylib(p: &Project, out: &Path, install: &str, objects: &[&Path], extra: &[&str]) {
    std::fs::create_dir_all(out.parent().unwrap()).unwrap();
    let mut command = link_command();
    command.args(["-dylib", "-install_name", install]).args(extra).arg("-syslibroot").arg(&p.sdk.path);
    link_stats(command.arg("-lSystem").output_file(out).args(objects), None, "dylib");
}

/// Lookups whose answer moves without any file the link read changing:
/// each relinks as a scratch link does.
struct Moved {
    p: Project,
    main: PathBuf,
    f1: PathBuf,
    #[cfg(unix)]
    f2: PathBuf,
    other: PathBuf,
}

impl Moved {
    fn new() -> Option<Self> {
        let p = Project::new()?;
        let main = p.object("main.c", CALL_F);
        let f1 = p.object("f1.c", "int f(int x) { return x + 1; }\n");
        #[cfg(unix)]
        let f2 = p.object("f2.c", "int f(int x) { return x + 2; }\n");
        let other = p.object("g.c", "int g(int x) { return x; }\n");
        Some(Self {
            p,
            main,
            f1,
            #[cfg(unix)]
            f2,
            other,
        })
    }
}

fn os(path: &Path) -> std::ffi::OsString {
    path.as_os_str().to_owned()
}

/// A path with a drive letter has no copy in an SDK.
#[cfg(unix)]
#[test]
fn an_sdk_copy_of_a_search_directory_appearing_does_not_null_link() {
    let Some(Moved { p, main, f1, f2, .. }) = Moved::new() else { return };
    let dir = |name: &str| p.t.path(name);
    // An empty SDK copy of the first -L directory hides it.
    search_dylib(&p, &dir("host/libfoo.dylib"), "/host/libfoo.dylib", &[&f1], &[]);
    search_dylib(&p, &dir("other/libfoo.dylib"), "/other/libfoo.dylib", &[&f2], &[]);
    let root = dir("root");
    std::fs::create_dir_all(&root).unwrap();
    let args: Vec<_> = [format!("-L{}", dir("host").display()).into(), "-L".into(), os(&dir("other"))]
        .into_iter()
        .chain(["-lfoo".into(), "-syslibroot".into(), os(&root)])
        .collect();
    let args: Vec<_> = args.iter().map(|arg| arg.as_os_str()).collect();
    cached_agrees(&p, &args, &[&main]);
    assert!(cached_agrees(&p, &args, &[&main]).contains("null-link"));
    std::fs::create_dir_all(root.join(dir("host").strip_prefix("/").unwrap())).unwrap();
    assert!(!cached_agrees(&p, &args, &[&main]).contains("null-link"));
}

#[cfg(unix)]
#[test]
fn a_retargeted_framework_version_does_not_null_link() {
    let Some(Moved { p, main, f1, .. }) = Moved::new() else { return };
    let dir = |name: &str| p.t.path(name);
    // -framework Foo,_debug follows Foo.framework/Foo to its version.
    let framework = dir("fw/Foo.framework");
    for version in ["A", "B"] {
        let at = |leaf: &str| framework.join("Versions").join(version).join(leaf);
        let install = format!("/F/Foo.framework/Versions/{version}/Foo");
        search_dylib(&p, &at("Foo"), &install, &[&f1], &[]);
        search_dylib(&p, &at("Foo_debug"), &format!("{install}_debug"), &[&f1], &[]);
    }
    std::os::unix::fs::symlink("A", framework.join("Versions/Current")).unwrap();
    std::os::unix::fs::symlink("Versions/Current/Foo", framework.join("Foo")).unwrap();
    let fw = os(&dir("fw"));
    let args = ["-F".as_ref(), fw.as_os_str(), "-framework".as_ref(), "Foo,_debug".as_ref()];
    cached_agrees(&p, &args, &[&main]);
    std::fs::remove_file(framework.join("Versions/Current")).unwrap();
    std::os::unix::fs::symlink("B", framework.join("Versions/Current")).unwrap();
    assert!(!cached_agrees(&p, &args, &[&main]).contains("null-link"));
}

/// `-dylib_file` splits its value at the first colon, which a drive letter has.
#[cfg(unix)]
#[test]
fn a_dylib_file_replacement_appearing_does_not_null_link() {
    let Some(Moved { p, main, f1, f2, other, .. }) = Moved::new() else { return };
    let dir = |name: &str| p.t.path(name);
    // A -dylib_file replacement, missing at first, then present.
    let lib_b = dir("dylib_file/libB.dylib");
    let lib_a = dir("dylib_file/libA.dylib");
    search_dylib(&p, &lib_b, &lib_b.to_string_lossy(), &[&f1], &[]);
    let reexport = ["-reexport_library", &lib_b.to_string_lossy()];
    search_dylib(&p, &lib_a, &lib_a.to_string_lossy(), &[&other], &reexport);
    let replacement = dir("dylib_file/repl.dylib");
    let pair = os(format!("{}:{}", lib_b.display(), replacement.display()).as_ref());
    let args = ["-dylib_file".as_ref(), pair.as_os_str()];
    cached_agrees(&p, &args, &[&main, &lib_a]);
    assert!(cached_agrees(&p, &args, &[&main, &lib_a]).contains("null-link"));
    search_dylib(&p, &replacement, "/repl/libB.dylib", &[&f2], &[]);
    assert!(!cached_agrees(&p, &args, &[&main, &lib_a]).contains("null-link"));
}

#[cfg(unix)]
#[test]
fn a_moved_loader_path_source_does_not_null_link() {
    let Some(Moved { p, main, f1, f2, other, .. }) = Moved::new() else { return };
    let dir = |name: &str| p.t.path(name);
    // An @loader_path re-export beside a symlinked, then a renamed, source.
    for d in ["d1", "d2"] {
        let b = dir(&format!("{d}/libB.dylib"));
        search_dylib(&p, &b, "@loader_path/libB.dylib", &[if d == "d1" { &f1 } else { &f2 }], &[]);
    }
    let b1 = dir("d1/libB.dylib");
    search_dylib(&p, &dir("d1/libA.dylib"), "/x/libA.dylib", &[&other], &["-reexport_library", &b1.to_string_lossy()]);
    std::fs::copy(dir("d1/libA.dylib"), dir("d2/libA.dylib")).unwrap();
    let link = dir("libA.dylib");
    std::os::unix::fs::symlink(dir("d1/libA.dylib"), &link).unwrap();
    cached_agrees(&p, &[], &[&main, &link]);
    std::fs::remove_file(&link).unwrap();
    std::os::unix::fs::symlink(dir("d2/libA.dylib"), &link).unwrap();
    assert!(!cached_agrees(&p, &[], &[&main, &link]).contains("null-link"));
    cached_agrees(&p, &[], &[&main, &dir("d1/libA.dylib")]);
    assert!(!cached_agrees(&p, &[], &[&main, &dir("d2/libA.dylib")]).contains("null-link"));
}

/// An order file naming an object (`a.o:_f`) depends on that name: the
/// object renamed with identical bytes is no longer ordered.
#[test]
fn order_file_object_names_veto_renames() {
    let Some(p) = Project::new() else { return };
    let source = "int printf(const char *, ...);\nint g1(void) { return 1; }\nint g2(void) { return 2; }\n\
                  int g3(void) { return 3; }\nint main(void) { printf(\"%d\\n\", g1() + g2() + g3()); return 0; }\n";
    let first = renamed_object(&p, "s1.o", "s.c", source);
    let second = p.t.path("s2.o");
    std::fs::copy(&first, &second).unwrap();
    let order = p.t.path("order.txt");
    std::fs::write(&order, "s1.o:_g3\ns1.o:_g2\n").unwrap();
    let args = ["-order_file".as_ref(), order.as_os_str()];
    cached_agrees(&p, &args, &[&first]);
    assert!(cached_agrees(&p, &args, &[&first]).contains("null-link"));
    assert!(!cached_agrees(&p, &args, &[&second]).contains("null-link"));
}

/// A final image reads nothing of an object's debug sections but its
/// source path: an object rebuilt with other debug bytes alone (here the
/// producer named in `__debug_str`) leaves an incremental link a null link.
#[test]
fn debug_only_edits_leave_an_incremental_link_null() {
    let Some(p) = Project::new() else { return };
    let [main, scale_o, offset_o] = p.original_objects();
    let inputs = [main.as_path(), &scale_o, &offset_o];
    let (out, _) = link_incremental(&p, &inputs, false);
    let before = std::fs::read(&out).unwrap();
    p.settle();
    let mut bytes = std::fs::read(&scale_o).unwrap();
    let found: Vec<usize> = (0..bytes.len()).filter(|&at| bytes[at..].starts_with(b"clang version")).collect();
    let [at] = found[..] else { panic!("one producer string in {found:?}") };
    bytes[at] = b'C';
    std::fs::write(&scale_o, &bytes).unwrap();
    let (out, stats) = link_incremental(&p, &inputs, false);
    assert!(stats.contains("null-link"), "{stats}");
    assert!(std::fs::read(&out).unwrap() == before, "{stats}");
    check_stdout(&out, "122\n");
}

/// `-l` finding an archive that is also given by path names it again, and
/// `-all_load` loads it once. Renamed, the direct one is an archive of its
/// own, and one renamed to it is not.
#[test]
fn renames_that_join_or_part_archives_do_not_null_link() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", "int n; int main(void) { return n; }\n");
    let init = p.object("i.c", "extern int n; __attribute__((constructor)) static void once(void) { n++; }\n");
    let (z, q) = (p.archive("libz.a", &[&init]), p.t.path("libq.a"));
    std::fs::copy(&z, &q).unwrap();
    let search = os(format!("-L{}", z.parent().unwrap().display()).as_ref());
    let args = [search.as_os_str(), "-lz".as_ref(), "-all_load".as_ref()];
    for (first, second) in [(&z, &q), (&q, &z)] {
        cached_agrees(&p, &args, &[&main, first]);
        assert!(cached_agrees(&p, &args, &[&main, first]).contains("null-link"));
        assert!(!cached_agrees(&p, &args, &[&main, second]).contains("null-link"));
    }
}

/// `-sub_library` re-exports the dylib whose file has its name.
#[test]
fn renamed_sub_libraries_do_not_null_link() {
    let Some(Moved { p, main, f1, other, .. }) = Moved::new() else { return };
    let dir = |name: &str| p.t.path(name);
    let [one, two] = ["a/libe.dylib", "a/libx.dylib"].map(dir);
    search_dylib(&p, &one, "/z/one.dylib", &[&f1], &[]);
    search_dylib(&p, &two, "/z/two.dylib", &[&other], &[]);
    let swapped = ["b/libx.dylib", "b/libe.dylib"].map(dir);
    std::fs::create_dir_all(dir("b")).unwrap();
    std::fs::copy(&one, &swapped[0]).unwrap();
    std::fs::copy(&two, &swapped[1]).unwrap();
    let args = ["-dylib", "-install_name", "/z/all.dylib", "-sub_library", "libe"].map(std::ffi::OsStr::new);
    cached_agrees(&p, &args, &[&main, &one, &two]);
    assert!(cached_agrees(&p, &args, &[&main, &one, &two]).contains("null-link"));
    assert!(!cached_agrees(&p, &args, &[&main, &swapped[0], &swapped[1]]).contains("null-link"));
}

/// A patched link writes the last link's map again, so it takes no edit the
/// map would show: a member rustc renamed, or a dead literal's new text.
#[test]
fn patches_leave_no_stale_names_in_the_link_map() {
    let Some(p) = Project::new() else { return };
    let main = p.object("main.c", CALL_F);
    let map = p.t.path("app.map");
    let args = ["-dead_strip".as_ref(), "-map".as_ref(), map.as_os_str()];
    let step = |unit: &str, by: u32, text: &str| {
        let name = format!("foo-1f2e.02d829b2u57j508eutiwnebzm.{unit}.rcgu.o");
        let source = format!(
            "int f(int x) {{ return x + {by}; }}\nint puts(const char *);\nvoid dead(void) {{ puts(\"{text}\"); }}\n"
        );
        let member = renamed_object(&p, &name, "f.c", &source);
        let lib = p.archive("libf.rlib", &[&member]);
        let stats = cached_agrees(&p, &args, &[&main, &lib]);
        // The scratch link wrote the map last: link once more from the cache.
        let fresh = std::fs::read_to_string(&map).unwrap();
        assert!(cached_agrees_map(&p, &args, &[&main, &lib]) == fresh, "a stale map:\n{stats}");
        assert!(fresh.contains(unit) && fresh.contains(text), "{fresh}");
        stats
    };
    step("0ei4v51", 3, "hello");
    assert!(step("0ei4v51", 4, "hello").contains("patch-link"));
    assert!(!step("0ei4v51", 4, "world").contains("patch-link"));
    assert!(!step("1ab4v52", 5, "world").contains("patch-link"));
}

/// The map a link through the cache leaves, its output's own path aside.
fn cached_agrees_map(p: &Project, extra: &[&std::ffi::OsStr], inputs: &[&Path]) -> String {
    let out = p.t.path("cached").join("app");
    let mut command = p.app_command(&["--no-fork", "--stats"], None, &out, inputs);
    link_stats(command.args(extra), Some(p.t.path("relink-cache")), "bald");
    let map = std::fs::read_to_string(extra.last().unwrap()).unwrap();
    map.replace(&*out.to_string_lossy(), &p.t.path("scratch").join("app").to_string_lossy())
}
