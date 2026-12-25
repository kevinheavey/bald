#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_elf_types::{
    DT_NULL, DT_RELA, DT_RELACOUNT, DT_RELAENT, DT_RELASZ, DT_RELR, DT_RELRENT, DT_RELRSZ, R_X86_64_RELATIVE,
};
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::elf_symbols::PT_DYNAMIC;
use bald_test_support_incremental::{SERIAL_STATS, cache, checked, read_output, x86_64_asm};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

const LOADER: &str = "/lib64/ld-linux-x86-64.so.2";
const SLOTS: usize = 1031;
const NAMES: [&str; 2] = ["left", "right"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Empty,
    Dense,
    Periodic,
    Split,
    Islands,
}

// Two tables with different alignment modulo eight. An edit can move a
// bitmap boundary, change a surviving pointer's addend, or open a gap
// larger than a whole bitmap without moving any input section.
fn offsets(shape: Shape, side: usize) -> Vec<Option<usize>> {
    (0..SLOTS)
        .map(|i| {
            let (active, salt) = match shape {
                Shape::Empty => return None,
                Shape::Dense => (true, 13),
                Shape::Periodic => (i % 5 < 2, 26),
                Shape::Split => (!(200..778).contains(&i) && !i.is_multiple_of(3), 39),
                Shape::Islands => (i.is_multiple_of(193), 52),
            };
            active.then_some((7 * i + salt + 23 * side) % 8192)
        })
        .collect()
}

fn assemble(dir: &Path, side: usize, slots: &[Option<usize>]) {
    let name = NAMES[side];
    let mut source = String::from(".data\n.p2align 3\n");
    if side == 1 {
        source.push_str(".short 42\n");
    }
    writeln!(source, ".globl {name}\n{name}:").unwrap();
    for offset in slots {
        if let Some(n) = offset {
            writeln!(source, ".quad target+{n}").unwrap();
        } else {
            source.push_str(".quad 37\n");
        }
    }
    source.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    x86_64_asm(dir, name, &source);
}

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

// Discover both tables through PT_DYNAMIC and translate all addresses
// through PT_LOAD. The section headers are cross-checks only.
fn relocations(image: &Image, packed: bool, has_table: bool) -> BTreeMap<u64, u64> {
    let dynamic = image.segments.iter().find(|p| p.kind == PT_DYNAMIC).unwrap();
    let mut tags = BTreeMap::new();
    for entry in image.bytes_at(dynamic.vaddr, dynamic.filesz).as_chunks::<16>().0 {
        let tag = word(entry) as i64;
        assert!(tags.insert(tag, word(&entry[8..])).is_none());
        if tag == DT_NULL {
            break;
        }
    }
    assert!(tags.contains_key(&DT_NULL));
    let table = |name, address, length, stride, width| {
        let section = image.expect(name);
        assert_eq!((tags[&address], tags[&length], tags[&stride]), (section.addr, section.size, width));
        assert_eq!(section.size % width, 0);
        let data = image.bytes_at(tags[&address], tags[&length]);
        assert!(data == image.contents(section), "{name} differs from its PT_LOAD mapping");
        data
    };

    let mut sites = BTreeMap::new();
    for row in table(".rela.dyn", DT_RELA, DT_RELASZ, DT_RELAENT, 24).as_chunks::<24>().0 {
        let place = word(row);
        assert_eq!(word(&row[8..]), u64::from(R_X86_64_RELATIVE));
        assert!(!packed || place & 1 != 0, "unpacked even site {place:#x}");
        assert!(sites.insert(place, word(&row[16..])).is_none());
    }
    assert_eq!(tags[&DT_RELACOUNT], sites.len() as u64);
    assert_eq!(image.has(".relr.dyn"), has_table);
    for tag in [DT_RELR, DT_RELRSZ, DT_RELRENT] {
        assert_eq!(tags.contains_key(&tag), has_table);
    }
    if has_table {
        // A direct entry names one site. A bitmap then consumes all 63
        // positions, including trailing holes, before the next bitmap.
        let mut cursor = None;
        let mut add = |place| {
            let value = word(image.bytes_at(place, 8));
            assert!(sites.insert(place, value).is_none(), "duplicate site {place:#x}");
        };
        for row in table(".relr.dyn", DT_RELR, DT_RELRSZ, DT_RELRENT, 8).as_chunks::<8>().0 {
            let entry = word(row);
            if entry & 1 == 0 {
                add(entry);
                cursor = Some(entry + 8);
            } else {
                let next = cursor.as_mut().expect("bitmap before address");
                for bit in 1..64 {
                    if entry & (1 << bit) != 0 {
                        add(*next);
                    }
                    *next += 8;
                }
            }
        }
    }
    sites
}

// Clean links and re-placements can have different layouts. Compare each
// with the same source-level model at several independent load biases.
fn check(image: &Image, slots: &[Vec<Option<usize>>; 2], packed: bool, has_table: bool) {
    let symbols = image.symbols();
    let mut sites = relocations(image, packed, has_table);
    assert_eq!(symbols["odd"] % 2, 1);
    assert_eq!((symbols["left"] % 8, symbols["right"] % 8), (0, 2));
    if packed && sites.len() == 1 + 2 * SLOTS {
        let words = image.contents(image.expect(".relr.dyn")).as_chunks::<8>().0;
        assert_eq!(words.iter().filter(|&row| word(row) == u64::MAX).count(), 32);
    }
    let mut check_word = |place, offset: Option<usize>| {
        let addend = sites.remove(&place);
        assert_eq!(addend.is_some(), offset.is_some(), "relocation at {place:#x}");
        let initial = word(image.bytes_at(place, 8));
        for bias in [0x10000u64, 0x5555_7000_0000, 0x7f08_b421_0000] {
            let loaded = addend.map_or(initial, |value| bias + value);
            let expected = offset.map_or(37, |n| bias + symbols["target"] + n as u64);
            assert_eq!(loaded, expected, "word at {place:#x}, bias {bias:#x}");
        }
    };
    check_word(symbols["odd"], Some(789));
    for (name, row) in NAMES.into_iter().zip(slots) {
        for (i, &offset) in row.iter().enumerate() {
            check_word(symbols[name] + 8 * i as u64, offset);
        }
    }
    assert!(sites.is_empty(), "stale sites: {sites:?}");
}

// The program reports the runtime address of target via PC-relative LEA,
// followed by all actual pointer words after the system loader ran.
fn entry(dir: &Path) {
    let mut code =
        String::from(".text\n.globl entry\nentry: .cfi_startproc\nlea target(%rip),%rax\npush %rax\nmov $1,%edi\n");
    for (source, len) in [("(%rsp)", 8), ("odd(%rip)", 8), ("left(%rip)", SLOTS * 8), ("right(%rip)", SLOTS * 8)] {
        writeln!(code, "lea {source},%rsi\nmov ${len},%edx\nmov $1,%eax\nsyscall").unwrap();
    }
    code.push_str(
        "mov $60,%eax\nxor %edi,%edi\nsyscall\n.cfi_endproc\n\
         .globl target\n.hidden target\n.section .rodata,\"a\"\n.p2align 3\ntarget: .fill 8192,1,47\n\
         .data\n.p2align 3\n.byte 42\n.globl odd\nodd: .quad target+789\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    x86_64_asm(dir, "entry", &code);
}

fn run(path: &Path, slots: &[Vec<Option<usize>>; 2]) {
    let output = Command::new(path).output().unwrap();
    assert!(output.status.success(), "{:?}: {}", output.status, String::from_utf8_lossy(&output.stderr));
    assert_eq!(output.stdout.len(), (2 + 2 * SLOTS) * 8);
    let mut words = output.stdout.as_chunks::<8>().0.iter().copied().map(u64::from_le_bytes);
    let target = words.next().unwrap();
    assert_eq!(words.next(), Some(target + 789));
    for (i, (loaded, offset)) in words.zip(slots.iter().flatten()).enumerate() {
        assert_eq!(loaded, offset.map_or(37, |n| target + n as u64), "runtime word {i}");
    }
}

#[test]
fn relative_loader_view_after_edits() {
    use Shape::{Dense, Empty, Islands, Periodic, Split};
    let history = [
        [Empty, Empty],
        [Dense, Empty],
        [Dense, Periodic],
        [Split, Periodic],
        [Split, Islands],
        [Empty, Islands],
        [Empty, Empty],
        [Empty, Dense],
        [Periodic, Dense],
        [Periodic, Split],
        [Dense, Split],
        [Dense, Empty],
        [Dense, Dense],
    ];
    for packed in [true, false] {
        let dir = &bald_test_support_drivers::scratch_dir();
        // Unwind information enables re-placement. The odd word keeps
        // .rela.dyn present even when all even sites disappear.
        entry(dir);
        for (step, shapes) in history.into_iter().enumerate() {
            let slots = std::array::from_fn(|side| offsets(shapes[side], side));
            for (side, row) in slots.iter().enumerate() {
                if step == 0 || shapes[side] != history[step - 1][side] {
                    assemble(dir, side, row);
                }
            }
            for fresh in [false, true] {
                let mut cmd = Command::new(bald_test_support_base::bald_bfd_executable());
                cmd.current_dir(dir).env("BALD_CACHE", cache(dir, fresh)).args(SERIAL_STATS);
                if !fresh {
                    cmd.arg("--incremental");
                }
                if packed {
                    cmd.args(["-z", "pack-relative-relocs"]);
                }
                cmd.args(["-pie", "--dynamic-linker", LOADER, "--eh-frame-hdr"]);
                cmd.args(["--build-id=none", "-e", "entry", "entry.o", "left.o", "right.o"]);
                let out = if fresh { "fresh" } else { "out" };
                let stats = checked(cmd.args(["-o", out]));
                if !fresh && step != 0 {
                    if step == 1 {
                        // More relocations than so small a program is given room for, or the first packed ones.
                        let reason = if packed {
                            "a relative relocation needs the packed table"
                        } else {
                            "the moved .rela.dyn is full"
                        };
                        assert!(stats.contains(reason), "{stats}");
                        assert!(!stats.contains("replace-link:"), "{stats}");
                    } else {
                        assert!(stats.contains("replace-link:"), "{step} {shapes:?} packed={packed}: {stats}");
                    }
                }
                // Keep the original output free for the next writer's lease.
                let snapshot = dir.join("snapshot");
                std::fs::write(&snapshot, read_output(dir.join(out)).unwrap()).unwrap();
                // A patched, emptied table can be filled again. A clean
                // link omits the corresponding dynamic entries entirely.
                let has_table = packed && step != 0 && (!fresh || shapes != [Empty, Empty]);
                check(&Image::read(&snapshot), &slots, packed, has_table);
                if Path::new(LOADER).exists() {
                    run(&dir.join(out), &slots);
                }
            }
        }
    }
}
