//! Random ARM64 branch layouts: every B, BL, B.cond, CBZ and TBZ must land on
//! its target, directly or through one range-extension thunk.
//!
//! Each seed builds COFF objects in Rust: code sections of random alignment,
//! names and padding, holding target blocks and branches to them with inline
//! addends. Markers make the image self-checking. A target block's words are
//! `movz x17, #id` for the five addends -8..=8, and each branch follows a
//! `movz x18, #id` naming the word it must reach. Each section starts with a
//! `movz x16, #n` where it is 2^n-aligned, which a thunk before it must not
//! change.
//!
//! `BALD_ARM64_BRANCH_SEEDS` (default 64) and `BALD_ARM64_BRANCH_FIRST_SEED`
//! (default 0) select the seeds; a failure names its seed.
//! `BALD_ARM64_BRANCH_DIRECTORY` keeps the objects and images there.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::coff_object::{RawSection, RawSymbol, TEXT, coff_object, section, sym};
use bald_test_support_pe::pe::{arm64_veneer_target, bald_msvc, run};
use bald_test_support_relink_rng::Rng;
use std::path::Path;

const ARM64: u16 = 0xaa64;
const EXTERNAL: u8 = 2;
const BRANCH26: u16 = 3;
const BRANCH19: u16 = 0xf;
const BRANCH14: u16 = 0x10;
const RET: u32 = 0xd65f_03c0;
const BR_X16: u32 = 0xd61f_0200;
/// Addends from -8 to 8 bytes: a target block's five words.
const SLOTS: u32 = 5;

#[derive(Clone)]
enum Item {
    Target(u32),
    Pad(usize),
    /// A branch of random kind to a random target block word.
    Branch,
}

#[derive(Clone, Copy, Debug)]
enum Kind {
    B,
    Bl,
    BCond,
    Cbz,
    Tbz,
}

impl Kind {
    fn relocation(self) -> u16 {
        match self {
            Kind::B | Kind::Bl => BRANCH26,
            Kind::BCond | Kind::Cbz => BRANCH19,
            Kind::Tbz => BRANCH14,
        }
    }

    /// The instruction with `addend` in its offset field and random
    /// condition, register and bit fields.
    fn encode(self, addend: i32, rng: &mut Rng) -> u32 {
        let words = (addend >> 2) as u32;
        match self {
            Kind::B => 0x1400_0000 | words & 0x3ff_ffff,
            Kind::Bl => 0x9400_0000 | words & 0x3ff_ffff,
            Kind::BCond => 0x5400_0000 | (words & 0x7_ffff) << 5 | rng.range(0, 14),
            Kind::Cbz => 0xb400_0000 | (words & 0x7_ffff) << 5 | rng.range(0, 31),
            Kind::Tbz => 0x3600_0000 | rng.range(0, 32) << 19 | (words & 0x3fff) << 5 | rng.range(0, 31),
        }
    }
}

/// The signed byte offset an immediate branch encodes, if `word` is one.
fn branch_offset(word: u32) -> Option<i64> {
    let signed = |value: u32, bits: u32| i64::from(((value << (32 - bits)) as i32) >> (32 - bits)) * 4;
    match word {
        _ if word & 0x7c00_0000 == 0x1400_0000 => Some(signed(word & 0x3ff_ffff, 26)),
        _ if word & 0xff00_0010 == 0x5400_0000 || word & 0x7e00_0000 == 0x3400_0000 => {
            Some(signed(word >> 5 & 0x7_ffff, 19))
        }
        _ if word & 0x7e00_0000 == 0x3600_0000 => Some(signed(word >> 5 & 0x3fff, 14)),
        _ => None,
    }
}

const fn movz(register: u32, id: u32) -> u32 {
    0xd280_0000 | id << 5 | register
}

fn is_thunk(image: &[u8], at: usize) -> bool {
    let word = |offset: usize| Le::get_at::<u32>(image, at + offset);
    image.len() >= at + 12
        && word(0) & 0x9f00_001f == 0x9000_0010
        && word(4) & 0xffc0_03ff == 0x9100_0210
        && word(8) == BR_X16
}

/// Section names: several merge into `.text`, the rest into two other output
/// sections, so branches cross both contributions and output sections.
const NAMES: &[&str] = &[".text$a", ".text$m", ".text$z", ".code1", ".code2$a", ".code2$b"];

/// The objects of one seed and the number of branches in them.
fn generate(seed: u64) -> (Vec<Vec<u8>>, usize) {
    let mut rng = Rng::new(seed);
    let objects = rng.range(1, 3) as usize;
    let mut layouts: Vec<Vec<(&str, u32, Vec<Item>)>> = vec![Vec::new(); objects];
    let mut targets = 0;
    let mut budget = 6 << 20;
    for layout in &mut layouts {
        for _ in 0..rng.range(2, 6) {
            let name = NAMES[rng.range(0, NAMES.len() as u32) as usize];
            // 4, 16, 64 or 4096 byte aligned.
            let align = [0x0030_0000, 0x0050_0000, 0x0070_0000, 0x00d0_0000][rng.range(0, 4) as usize];
            let mut items = Vec::new();
            let mut target = |items: &mut Vec<Item>| {
                items.push(Item::Target(targets));
                targets += 1;
            };
            if rng.chance(30) {
                // Distance, past BRANCH14's 32 KiB or BRANCH19's 1 MiB reach,
                // in a section of its own: linkers put thunks between input
                // sections, so a branch needs a section boundary in reach.
                let size = (rng.range(0x2000, 0x60000) as usize * 4).min(budget);
                budget -= size;
                if rng.chance(50) {
                    target(&mut items);
                }
                items.push(Item::Pad(size));
                if rng.chance(50) {
                    target(&mut items);
                }
            } else {
                // At most 11 * (2 KiB + 24 bytes), in reach of either end.
                for _ in 0..rng.range(1, 12) {
                    match rng.range(0, 10) {
                        0..3 => target(&mut items),
                        3..5 => items.push(Item::Pad(rng.range(0, 0x200) as usize * 4)),
                        _ => items.push(Item::Branch),
                    }
                }
            }
            layout.push((name, TEXT & !0x00f0_0000 | align, items));
        }
    }
    if targets == 0 {
        layouts[0][0].2.push(Item::Target(0));
        targets = 1;
    }
    let kinds = [Kind::B, Kind::Bl, Kind::BCond, Kind::Cbz, Kind::Tbz];
    let mut branches = 0;
    let mut objects = Vec::new();
    for (index, layout) in layouts.iter().enumerate() {
        let mut symbols: Vec<RawSymbol> = Vec::new();
        let symbol = |name: String, symbols: &mut Vec<RawSymbol>, value, section| {
            if let Some(at) = symbols.iter().position(|known| known.name == name) {
                if section != 0 {
                    symbols[at] = sym(&name, value, section, EXTERNAL);
                }
                return at as u32;
            }
            symbols.push(sym(&name, value, section, EXTERNAL));
            symbols.len() as u32 - 1
        };
        let mut sections: Vec<RawSection> = Vec::new();
        if index == 0 {
            symbol("entry".to_owned(), &mut symbols, 0, 1);
            sections.push(section(".text$e", &RET.to_le_bytes(), TEXT & !0x00f0_0000 | 0x0030_0000, &[]));
        }
        for (name, chars, items) in layout {
            let number = sections.len() as i16 + 1;
            let mut body = movz(16, (chars >> 20 & 15) - 1).to_le_bytes().to_vec();
            let mut relocations = Vec::new();
            for item in items {
                match *item {
                    Item::Target(target) => {
                        for slot in 0..SLOTS {
                            if slot == SLOTS / 2 {
                                symbol(format!("T{target}"), &mut symbols, body.len() as u32, number);
                            }
                            body.extend(movz(17, target * SLOTS + slot).to_le_bytes());
                        }
                        body.extend(RET.to_le_bytes());
                    }
                    Item::Pad(size) => body.resize(body.len() + size, 0),
                    Item::Branch => {
                        let kind = kinds[rng.range(0, kinds.len() as u32) as usize];
                        let target = rng.range(0, targets);
                        let slot = rng.range(0, SLOTS);
                        let id = target * SLOTS + slot;
                        let addend = (slot as i32 - (SLOTS / 2) as i32) * 4;
                        body.extend(movz(18, id).to_le_bytes());
                        let at = body.len() as u32;
                        let index = symbol(format!("T{target}"), &mut symbols, 0, 0);
                        relocations.push((at, index, kind.relocation()));
                        body.extend(kind.encode(addend, &mut rng).to_le_bytes());
                        branches += 1;
                    }
                }
            }
            sections.push(section(name, &body, *chars, &relocations));
        }
        objects.push(coff_object(&sections, &symbols, ARM64));
    }
    (objects, branches)
}

/// Follow every marked branch in `image` and its thunk, if any; return how
/// many there were and how many went through a thunk. Every marked section
/// start must be aligned.
fn check(image: &[u8], seed: u64) -> (usize, usize) {
    let word = |at: usize| Le::get_at::<u32>(image, at);
    let (mut seen, mut thunked) = (0, 0);
    for site in (4..image.len() - 3).step_by(4) {
        let marker = word(site - 4);
        if marker & 0xffff_fe1f == movz(16, 0) {
            let align = 1usize << (marker >> 5 & 15);
            assert!((site - 4).is_multiple_of(align), "seed {seed}: {align}-aligned section at {:#x}", site - 4);
        }
        if marker & 0xffe0_001f != movz(18, 0) {
            continue;
        }
        let id = marker >> 5 & 0xffff;
        let branch = word(site);
        let Some(offset) = branch_offset(branch) else {
            panic!("seed {seed}: no branch after the marker for {id} at {site:#x}: {branch:#010x}");
        };
        let mut landed = (site as i64 + offset) as usize;
        if is_thunk(image, landed) {
            landed = arm64_veneer_target(0, image, landed) as usize;
            thunked += 1;
        }
        assert!(
            landed + 4 <= image.len() && word(landed) == movz(17, id),
            "seed {seed}: branch {branch:#010x} at {site:#x} to {id} landed at {landed:#x}"
        );
        seen += 1;
    }
    (seen, thunked)
}

/// The image as the loader maps it: every section's raw bytes at its RVA.
fn mapped_image(exe: &Path) -> Vec<u8> {
    let file = std::fs::read(exe).unwrap();
    let field = |at: usize| Le::get_at::<u32>(&file, at) as usize;
    let half = |at: usize| usize::from(Le::get_at::<u16>(&file, at));
    let coff = field(0x3c) + 4;
    let mut image = Vec::new();
    for index in 0..half(coff + 2) {
        let header = coff + 20 + half(coff + 16) + index * 40;
        let (size, rva, raw) = (field(header + 8), field(header + 12), field(header + 20));
        let backed = size.min(field(header + 16));
        image.resize(image.len().max(rva + size), 0);
        image[rva..rva + backed].copy_from_slice(&file[raw..raw + backed]);
    }
    image
}

fn seeds(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().unwrap_or_else(|_| panic!("{name}={value}")))
}

fn link(dir: &Path, seed: u64, objects: &[Vec<u8>], flags: &[&str]) -> Vec<u8> {
    let mut inputs = Vec::new();
    for (index, object) in objects.iter().enumerate() {
        let path = dir.join(format!("s{seed}_{index}.obj"));
        std::fs::write(&path, object).unwrap();
        inputs.push(path);
    }
    let exe = dir.join(format!("s{seed}.exe"));
    run(bald_msvc("entry", &exe).arg("/machine:arm64").args(flags).args(&inputs));
    mapped_image(&exe)
}

#[test]
fn arm64_random_branches_reach_their_targets() {
    let temporary = tempfile::tempdir().unwrap();
    let kept = std::env::var_os("BALD_ARM64_BRANCH_DIRECTORY").map(std::path::PathBuf::from);
    let dir = kept.as_deref().unwrap_or(temporary.path());
    std::fs::create_dir_all(dir).unwrap();
    let first = seeds("BALD_ARM64_BRANCH_FIRST_SEED", 0);
    let count = seeds("BALD_ARM64_BRANCH_SEEDS", 64);
    let mut thunked = 0;
    for seed in first..first + count {
        let (objects, branches) = generate(seed);
        // Incremental layouts add tail reserves between output sections.
        let flags: &[&str] = if seed % 2 == 0 { &["/incremental:no"] } else { &["/incremental"] };
        let image = link(dir, seed, &objects, flags);
        let (seen, through) = check(&image, seed);
        assert_eq!(seen, branches, "seed {seed}: marked branches");
        thunked += through;
    }
    assert!(count < 16 || thunked > 0, "no branch needed a thunk");
}

/// `/incremental` appends a reserve to each output section after thunks are
/// planned. A small image's TBZ from `.text` to `.code1` reaches before it,
/// but not across `.text`'s reserve, so it needs a thunk all the same.
#[test]
fn arm64_branches_across_incremental_tail_reserves_use_thunks() {
    let dir = tempfile::tempdir().unwrap();
    let mut text = RET.to_le_bytes().to_vec();
    text.extend(movz(18, SLOTS / 2).to_le_bytes());
    text.extend(Kind::Tbz.encode(0, &mut Rng::new(0)).to_le_bytes());
    let target: Vec<u8> = (0..SLOTS).flat_map(|slot| movz(17, slot).to_le_bytes()).collect();
    let object = coff_object(
        &[section(".text", &text, TEXT, &[(8, 1, BRANCH14)]), section(".code1", &target, TEXT, &[])],
        &[sym("entry", 0, 1, EXTERNAL), sym("T0", 8, 2, EXTERNAL)],
        ARM64,
    );
    for flags in [["/incremental:no"], ["/incremental"]] {
        let image = link(dir.path(), 0, std::slice::from_ref(&object), &flags);
        assert_eq!(check(&image, 0).0, 1, "{flags:?}");
    }
}

/// A growth slot after the padding takes `T0` past the B.cond's 1 MiB reach,
/// and `.text$h` is too large for a thunk past its end to be in reach either.
#[test]
fn arm64_short_branches_far_from_their_sections_end_reach_without_growth_slots() {
    let dir = tempfile::tempdir().unwrap();
    let mut near = RET.to_le_bytes().to_vec();
    near.extend((0..SLOTS).flat_map(|slot| movz(17, slot).to_le_bytes()));
    near.resize(near.len() + 576_416, 0);
    let mut far = movz(18, SLOTS / 2).to_le_bytes().to_vec();
    far.extend(Kind::BCond.encode(0, &mut Rng::new(0)).to_le_bytes());
    far.resize(1 << 20, 0);
    let object = coff_object(
        &[section(".text$f", &near, TEXT, &[]), section(".text$h", &far, TEXT, &[(4, 1, BRANCH19)])],
        &[sym("entry", 0, 1, EXTERNAL), sym("T0", 12, 1, EXTERNAL)],
        ARM64,
    );
    for flags in [["/incremental:no"], ["/incremental"]] {
        let image = link(dir.path(), 0, std::slice::from_ref(&object), &flags);
        assert_eq!(check(&image, 0), (1, 0), "{flags:?}");
    }
}
