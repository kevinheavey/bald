use bald_test_support_incremental::{PATCHES_MACHO, compile, fixture, fresh_equal, link, relocated};
use bald_test_support_macho::image::{read_at_vmaddr, symbol_table};

/// The values `kind`'s site at `_field` resolves to, decoded from `image`,
/// each with the value it must resolve to there.
fn site_values(image: &[u8], arm: bool, kind: &str) -> Vec<(u64, u64)> {
    let address = |name: &str| symbol_table(image).iter().find(|symbol| symbol.name == name).unwrap().n_value;
    let (site, target, base) = (address("_field"), address("_target"), address("_base"));
    let bytes = read_at_vmaddr(image, site, 12).unwrap();
    let word = u32::from_le_bytes(bytes[..4].try_into().unwrap());
    let quad = u64::from_le_bytes(bytes[..8].try_into().unwrap());
    let sign = |value: u64, bits: u32| ((value << (64 - bits)) as i64 >> (64 - bits)) as u64;
    match kind {
        "difference" => {
            let long = u32::from_le_bytes(bytes[8..].try_into().unwrap());
            let distance = target.wrapping_sub(base);
            vec![(quad, distance), (u64::from(long), distance & 0xffff_ffff)]
        }
        "pageoff" => vec![(u64::from(word >> 10 & 0xfff), target & 0xfff)],
        "page" => {
            let page = sign(u64::from((word >> 5 & 0x7ffff) << 2 | word >> 29 & 3), 21) << 12;
            vec![((site & !0xfff).wrapping_add(page), target & !0xfff)]
        }
        "branch" if arm => vec![(site.wrapping_add(sign(u64::from(word & 0x3ff_ffff), 26) << 2), target)],
        "branch" => {
            let rel = u32::from_le_bytes(bytes[1..5].try_into().unwrap());
            vec![(site.wrapping_add(5).wrapping_add(sign(u64::from(rel), 32)), target)]
        }
        _ => vec![(quad, target)],
    }
}

fn moved_site(arm: bool, kind: &str) {
    // The cached link's output matches a fresh link's byte for byte; -no_uuid
    // keeps it a full link, since a patch places grown atoms in reserve.
    moved_site_on(arm, kind, false);
    // Patches leave every site resolving to its target. Imports here are
    // left to full links: their dylib is undefined_dynamic_lookup.
    if kind != "dylib" {
        moved_site_on(arm, kind, true);
    }
}

fn moved_site_on(arm: bool, kind: &str, patched: bool) {
    let temp = fixture();
    let dir = temp.path();
    let (triple, arch) = if arm { ("arm64-apple-macos11", "arm64") } else { ("x86_64-apple-macos11", "x86_64") };
    let section = if matches!(kind, "pageoff" | "branch" | "page") {
        ".section __TEXT,__site,regular,pure_instructions"
    } else {
        ".data"
    };
    let field = match kind {
        "difference" => ".quad _target - _base\n.long _target - _base",
        "pageoff" => "add x0, x0, _target@PAGEOFF",
        "page" => "adrp x0, _target@PAGE",
        "branch" if arm => "bl _target; ret",
        "branch" => "call _target; ret",
        "dylib" => ".quad _undefined_target",
        _ => ".quad _target",
    };
    let mut args = vec![
        "--no-fork",
        "--stats",
        "--incremental",
        "-static",
        "-arch",
        arch,
        "-e",
        "_entry",
        "-no_uuid",
        "-no_adhoc_codesign",
        "-platform_version",
        "macos",
        "11",
        "11",
        "prefix.o",
        "edit.o",
    ];
    if patched {
        args.retain(|&arg| arg != "-no_uuid");
    }
    if kind == "dylib" {
        args.retain(|&arg| arg != "-static");
        args.extend([
            "-dylib",
            "-undefined",
            "dynamic_lookup",
            "-fixup_chains",
            "-install_name",
            "/test/libsite.dylib",
        ]);
    }
    for step in 0..4 {
        // Keep the page-offset fixture on layouts with the same target
        // low bits; a changed low offset must still invalidate the atom.
        let prefix_size = if kind == "pageoff" { [0, 4096, 8192, 16384][step] } else { step * 4096 };
        compile(dir, triple, "prefix", &format!("{section}\n.space {}\n", prefix_size), false);
        let target_section =
            if kind == "difference" { ".section __TEXT,__target,regular,pure_instructions" } else { "" };
        compile(
            dir,
            triple,
            "edit",
            &format!(
                ".text\n.globl _entry\n_entry: ret\n.globl _base\n_base: ret\n{target_section}\n.space {}\n.globl _target\n_target: ret\n{section}\n.globl _field\n_field: {field}\n",
                if step == 2 { 16 } else { 0 }
            ),
            false,
        );
        if kind == "dylib" && step == 2 {
            let source = std::fs::read_to_string(dir.join("edit.s")).unwrap();
            compile(dir, triple, "edit", &source.replace("_undefined_target", "_other_import"), false);
        }
        let log = link(dir, &args, false);
        if kind != "dylib" {
            for (value, expected) in site_values(&std::fs::read(dir.join("out")).unwrap(), arm, kind) {
                assert_eq!(value, expected, "step={step}: {value:#x} != {expected:#x}");
            }
        }
        if patched {
            // The last step's prefix outgrows its section's reserve.
            assert_eq!(log.contains("patch-link:"), PATCHES_MACHO && matches!(step, 1 | 2), "step={step}: {log}");
            continue;
        }
        // Mach-O applies relocations directly: nothing is replayed, and every
        // moved site must still match a fresh link.
        assert_eq!(relocated(&log), 0, "step={step}: {log}");
        fresh_equal(dir, &args);
    }
}
#[test]
fn x86_absolute_pointers_ignore_the_output_site() {
    moved_site(false, "absolute");
}
#[test]
fn arm64_absolute_pointers_ignore_the_output_site() {
    moved_site(true, "absolute");
}
#[test]
fn x86_symbol_differences_ignore_the_output_site() {
    moved_site(false, "difference");
}
#[test]
fn arm64_symbol_differences_ignore_the_output_site() {
    moved_site(true, "difference");
}
#[test]
fn arm64_page_offsets_ignore_the_output_site() {
    moved_site(true, "pageoff");
}

#[test]
fn x86_relative_fields_keep_the_output_site() {
    moved_site(false, "branch");
}
#[test]
fn arm64_branches_keep_the_output_site() {
    moved_site(true, "branch");
}
#[test]
fn arm64_page_relative_fields_keep_the_output_site() {
    moved_site(true, "page");
}
#[test]
fn x86_import_pointers_rebuild_chains_at_the_current_site() {
    moved_site(false, "dylib");
}
#[test]
fn arm64_import_pointers_rebuild_chains_at_the_current_site() {
    moved_site(true, "dylib");
}
