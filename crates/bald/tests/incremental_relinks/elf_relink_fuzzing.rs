#![cfg(target_os = "linux")]
use crate::support::{gcc, write};
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::available;
use bald_test_support_incremental::read_output;
use std::path::Path;

fn gnu_dir(lld: bool) -> tempfile::TempDir {
    let temp = tempfile::tempdir().unwrap();
    let linker = temp.path().join(if lld { "ld.lld" } else { "ld.bfd" });
    std::os::unix::fs::symlink(bald_executable(), &linker).unwrap();
    std::fs::write(temp.path().join("ld"), format!("#!/bin/sh\nexec \"{}\" \"$@\"\n", linker.display())).unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(temp.path().join("ld"), std::fs::Permissions::from_mode(0o755)).unwrap();
    temp
}

/// The lines of the link map `map` that describe `a.o`.
fn map_lines(dir: &Path, map: &str) -> Vec<String> {
    std::fs::read_to_string(dir.join(map))
        .unwrap()
        .lines()
        .filter(|line| line.contains("a.o"))
        .map(str::to_owned)
        .collect()
}

fn map_text_size(lines: &[String], lld: bool) -> u64 {
    let line =
        lines
            .iter()
            .find(|line| {
                if lld { line.ends_with("a.o:(.text)") } else { line.split_ascii_whitespace().next() == Some(".text") }
            })
            .unwrap();
    u64::from_str_radix(line.split_ascii_whitespace().nth(2).unwrap().trim_start_matches("0x"), 16).unwrap()
}

/// `-Map` does not force a full link, so an in-place patch must rewrite the map.
#[test]
fn in_slot_patch_writes_the_current_section_sizes_to_the_map() {
    bald_test_support_host_tools::skip_unless!(available("gcc"), "skipping: gcc not available");
    check_map(false);
    check_map(true);
}

fn check_map(lld: bool) {
    let temp = gnu_dir(lld);
    let dir = temp.path();
    write(dir, "m.c", "#include <stdio.h>\nint work(int);\nint main(void) { printf(\"%d\\n\", work(3)); return 0; }\n");
    write(
        dir,
        "a.c",
        "int work(int x) { __asm__ volatile(\"nop;nop;nop;nop\"); x = x * 21 + 31; x = x * 42 + 554; return x; }\n",
    );
    gcc(dir, "0", &["-O1", "-c", "m.c", "a.c"]);
    let cache = dir.join("app.cache");
    let cache = cache.to_str().unwrap();
    let link = ["-Wl,--stats,--no-fork,--incremental", "m.o", "a.o"];
    gcc(dir, cache, &[&link[..], &["-Wl,-Map=app.map", "-o", "app"]].concat());
    let previous = map_lines(dir, "app.map");
    write(dir, "a.c", "int work(int x) { __asm__ volatile(\"nop;nop;nop;nop\"); x = x * 21 + 31; return x; }\n");
    gcc(dir, "0", &["-O1", "-c", "a.c"]);
    let stats = gcc(dir, cache, &[&link[..], &["-Wl,-Map=app.map", "-o", "app"]].concat());
    assert!(stats.contains("patch-link:"), "the in-slot edit must retain the patch path\n{stats}");
    gcc(dir, "0", &[&link[..], &["-Wl,-Map=fresh.map", "-o", "fresh"]].concat());
    assert!(
        std::fs::read(dir.join("app")).unwrap() == std::fs::read(dir.join("fresh")).unwrap(),
        "the patched executable should match the fresh link\n{stats}"
    );
    let fresh = map_lines(dir, "fresh.map");
    assert!(!fresh.is_empty(), "fresh map: {fresh:?}");
    assert_ne!(previous, fresh, "edit must change section size");
    assert!(map_text_size(&fresh, lld) < map_text_size(&previous, lld), "previous: {previous:?}, fresh: {fresh:?}");
    assert!(stats.contains("patch-link"), "edit must patch in place: {stats}");
    let patched = map_lines(dir, "app.map");
    assert_eq!(patched, fresh, "the patched link's map keeps the old section sizes\n{stats}");
    assert_eq!(std::fs::read(dir.join("app.map")).unwrap(), std::fs::read(dir.join("fresh.map")).unwrap());
}

#[cfg(target_arch = "x86_64")]
#[test]
fn lld_map_refreshes_resized_contributions_and_symbols() {
    bald_test_support_host_tools::skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir(true);
    let dir = temp.path();
    write(dir, "m.c", "int work(int);\nint main(void) { return work(3); }\n");
    write(dir, "a.c", "int work(int x) { x = x * 21 + 31; x = x * 42 + 554; return x; }\n");
    gcc(dir, "0", &["-O1", "-fcf-protection=branch", "-c", "m.c", "a.c"]);
    let cache = dir.join("app.cache");
    let cache = cache.to_str().unwrap();
    let link = ["-fuse-ld=lld", "-Wl,--stats,--no-fork,--incremental", "m.o", "a.o"];
    gcc(dir, cache, &[&link[..], &["-Wl,-Map=app.map", "-o", "app"]].concat());
    let before = map_lines(dir, "app.map");
    write(dir, "a.c", "int work(int x) { x = x * 21 + 31; return x; }\n");
    gcc(dir, "0", &["-O1", "-fcf-protection=branch", "-c", "a.c"]);
    let stats = gcc(dir, cache, &[&link[..], &["-Wl,-Map=app.map", "-o", "app"]].concat());
    assert!(stats.contains("patch-link:"), "the in-slot edit must retain the patch path\n{stats}");
    gcc(dir, "0", &[&link[..], &["-Wl,-Map=fresh.map", "-o", "fresh"]].concat());
    assert_eq!(std::fs::read(dir.join("app")).unwrap(), std::fs::read(dir.join("fresh")).unwrap(), "{stats}");
    let size = |lines: &[String]| {
        let row = lines.iter().find(|line| line.ends_with("a.o:(.text)")).unwrap();
        u64::from_str_radix(row.split_ascii_whitespace().nth(2).unwrap(), 16).unwrap()
    };
    let fresh = map_lines(dir, "fresh.map");
    assert!(size(&fresh) < size(&before), "before: {before:?}, fresh: {fresh:?}");
    assert_eq!(map_lines(dir, "app.map"), fresh, "the input contribution must have its current size\n{stats}");
    let symbol = |map: &str| {
        std::fs::read_to_string(dir.join(map)).unwrap().lines().find(|line| line.ends_with(" work")).unwrap().to_owned()
    };
    assert_eq!(symbol("app.map"), symbol("fresh.map"), "the symbol must have its current size\n{stats}");
}

/// A stale cache may first become visible on the edit after a successful patch.
/// The unchanged object also contains references that must follow a new strong definition.
#[cfg(target_arch = "x86_64")]
#[test]
fn fixed_layout_edits_match_fresh_links_across_a_binding_change() {
    bald_test_support_host_tools::skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir(false);
    let dir = temp.path();
    write(
        dir,
        "entry.s",
        r#"
.text
.globl _start
_start:
    call *slot(%rip)
    add value(%rip), %eax
    mov %eax, %edi
    mov $60, %eax
    syscall
.weak target
target:
    mov $7, %eax
    ret
.data
slot: .quad target
"#,
    );
    gcc(dir, "0", &["-c", "entry.s", "-o", "entry.o"]);
    let cache = dir.join("app.cache");
    let cache = cache.to_str().unwrap();
    let link = |cache: &str, out: &str| {
        gcc(
            dir,
            cache,
            &[
                "-nostdlib",
                "-no-pie",
                "-Wl,--stats,--incremental,--no-fork,--build-id=sha1",
                "entry.o",
                "edit.o",
                "-o",
                out,
            ],
        )
    };
    // Each variant has a cache-disabled executable as its oracle. Assemble
    // under the same input name so filenames cannot change the symbol table.
    let mut variants = Vec::new();
    for variant in 0..8 {
        let code = 11 + (variant & 1);
        let data = 21 + ((variant >> 1) & 1);
        let strong = variant & 4 != 0;
        let binding = if strong { ".globl target\n.set target,work" } else { "" };
        write(
            dir,
            "edit.s",
            &format!(
                r#"
.text
.globl work
work:
    lea value(%rip), %rcx
    mov ${code}, %eax
    ret
.data
.globl value
value: .long {data}
.quad work
{binding}
"#
            ),
        );
        gcc(dir, "0", &["-c", "edit.s", "-o", "edit.o"]);
        link("0", "fresh");
        let status = std::process::Command::new(dir.join("fresh")).status().unwrap();
        assert_eq!(status.code(), Some((if strong { code } else { 7 }) + data));
        variants.push((std::fs::read(dir.join("edit.o")).unwrap(), std::fs::read(dir.join("fresh")).unwrap()));
    }

    // Visit every directed edge with the same live cache, including returns
    // to an earlier input and edits immediately following a binding change.
    let mut previous: Option<usize> = None;
    for from in 0..variants.len() {
        for to in 0..variants.len() {
            for current in [from, to] {
                let (input, cold) = &variants[current];
                std::fs::write(dir.join("edit.o"), input).unwrap();
                let stats = link(cache, "app");
                let patch = previous.is_some_and(|old| old != current && old / 4 == current / 4);
                assert_eq!(stats.contains("patch-link:"), patch, "{previous:?} -> {current}: {stats}");
                assert_eq!(
                    stats.contains("null-link:"),
                    previous == Some(current),
                    "{previous:?} -> {current}: {stats}"
                );
                // Other tests fork concurrently. Keep the output descriptor
                // out of their children so the next patch can take its lease.
                assert!(read_output(dir.join("app")).unwrap() == *cold, "{previous:?} -> {current}: {stats}");
                previous = Some(current);
            }
        }
    }
}
