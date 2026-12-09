//! Batch b51: linker-script layout bugs a review found in Bald itself
//! (GNU ld PRs 11219 and 12565, and PHDRS segment permissions).

use super::*;

/// The three personalities: GNU ld, LLD and gold.
fn b51_linkers(t: &TestDir) -> Vec<(&'static str, Command)> {
    let lld = bald_as(t.dir.path(), "ld.lld");
    let gold = bald_as(t.dir.path(), "ld.gold");
    vec![("ld.bfd", gnu()), ("ld.lld", Command::new(lld)), ("ld.gold", Command::new(gold))]
}

/// The `readelf -lW` program header lines of type `kind`.
fn b51_segments(out: &Path, kind: &str) -> Vec<String> {
    let headers = readelf_ok(&["-lW"], out);
    headers.lines().filter(|line| line.split_whitespace().next() == Some(kind)).map(str::to_owned).collect()
}

/// `(sh_type, sh_offset)` of section `name`, from `readelf -SW`.
fn b51_section(out: &Path, name: &str) -> (String, u64) {
    let headers = readelf_ok(&["-SW"], out);
    let line = headers
        .lines()
        .find(|line| line.split_whitespace().any(|word| word == name))
        .unwrap_or_else(|| panic!("no {name}:\n{headers}"));
    let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
    (fields[1].to_owned(), u64::from_str_radix(fields[3], 16).unwrap())
}

/// A PT_LOAD declared in PHDRS without FLAGS() takes its permissions from
/// the sections it holds. With only code (and the inputs' empty `.data` and
/// `.bss` placed after it as orphans) it must be R E, not RWE: an empty
/// section puts nothing in the segment to write to.
#[test]
fn phdrs_load_without_flags_takes_its_sections_permissions() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".text\n.globl _start\n_start: ret\n.section .rodata\n.long 1\n");
    write(&t, "s.ld", "PHDRS { text PT_LOAD; note PT_NOTE; }\nSECTIONS { . = 0x400000; .text : { *(.text) } :text }\n");
    let script = t.path("s.ld");
    for (name, linker) in b51_linkers(&t) {
        let out = t.path(name);
        assert_success(&link_with(linker, &["-T", script.to_str().unwrap()], &[&object], &out));
        let loads = b51_segments(&out, "LOAD");
        assert_eq!(loads.len(), 1, "{name}: {loads:?}");
        assert!(loads[0].contains(" R E "), "{name}: {}", readelf_ok(&["-lSW"], &out));
    }
}

/// PR ld/12565: `.debug_info 0 (NOLOAD)` gave a PROGBITS `.debug_info`
/// of the right size filled with zeros, which is corrupt DWARF. NOLOAD
/// means "not loaded", which a non-allocated section never is: its
/// contents (relocated) must survive, or at most it becomes NOBITS, never
/// fabricated zeros.
#[test]
fn pr_12565_nonalloc_noload_section_keeps_its_contents() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "a.s",
        ".text\n.globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.ascii \"DWARF\"\n.quad _start\n",
    );
    write(&t, "s.ld", "SECTIONS { . = 0x400000; .text : { *(.text) } .debug_info 0 (NOLOAD) : { *(.debug_info) } }\n");
    let script = t.path("s.ld");
    for (name, linker) in b51_linkers(&t) {
        let out = t.path(name);
        assert_success(&link_with(linker, &["-T", script.to_str().unwrap()], &[&object], &out));
        let (kind, offset) = b51_section(&out, ".debug_info");
        if kind == "NOBITS" {
            continue;
        }
        let bytes = std::fs::read(&out).unwrap();
        let offset = usize::try_from(offset).unwrap();
        assert_eq!(&bytes[offset..offset + 5], b"DWARF", "{name}: {kind}");
        assert_eq!(bytes[offset + 5..offset + 13], 0x40_0000u64.to_le_bytes(), "{name}: the relocation");
    }
}

/// PR ld/11219: `secA 0 : AT(3)` and `secB ALIGN(2) : AT(4)` in one PHDRS
/// LOAD cannot both hold: the loader maps the segment linearly, so secB's
/// byte (file position from its load address 4) lands at address 1 while
/// secB says 2. The linker must keep the explicit AT() and say that secB
/// cannot be allocated in the segment, as GNU ld does, rather than write it
/// silently (or move its load address).
#[test]
fn pr_11219_section_that_cannot_fit_its_segment_is_diagnosed() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".section secA,\"aw\"\n.byte 1\n.section secB,\"aw\"\n.byte 2\n");
    write(
        &t,
        "s.ld",
        "PHDRS { all PT_LOAD; }\nSECTIONS { secA 0 : AT(3) { *(secA) } :all\n secB ALIGN(2) : AT(4) { *(secB) } :all }\n",
    );
    let script = t.path("s.ld");
    for (name, linker) in b51_linkers(&t) {
        let out = t.path(name);
        let result = link_with(linker, &["-T", script.to_str().unwrap(), "-e", "0"], &[&object], &out);
        let stderr = no_crash(&result);
        assert!(stderr.contains("secB") && stderr.contains("can't be allocated in segment"), "{name}: {stderr}");
        if !result.status.success() {
            continue;
        }
        let (_, a) = b51_section(&out, "secA");
        let (_, b) = b51_section(&out, "secB");
        assert_eq!(b - a, 1, "{name}: secB's AT(4) was not kept");
    }
}
