//! Common symbols that several objects declare with different sizes and
//! `-aligncomm` directives: the largest size wins, and with it the alignment
//! that size gets, unless a directive asks for more.

use crate::lld_link_fixture::{Fixture, Image, LINKERS, le};
use crate::support::{gnu_ld, have_mingw_tools};
use bald_test_support_base::bald_as;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_pe::coff_object::{RawSymbol, TEXT, section, sym};
use bald_test_support_relink_rng::Rng;
use std::path::{Path, PathBuf};
use std::process::Command;

const DATA: u32 = 0xc040_0040;
const DIRECTIVES: u32 = 0x0010_0a00;
const NAMES: usize = 6;
const SIZES: &[u32] = &[1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 24, 31, 32, 33, 63, 64, 100, 4096];

/// Two or three objects, each with some of the commons in its own order and
/// sizes; now and then one defines a name. The first holds a table of every
/// name's address. Also returns each common's largest size, 0 once defined,
/// and the largest alignment asked for.
fn objects(f: &Fixture, seed: u64) -> (Vec<PathBuf>, [(u32, u32); NAMES]) {
    let rng = &mut Rng::new(seed);
    let mut defined = [false; NAMES];
    let mut largest = [(0, 1); NAMES];
    let inputs = (0..rng.range(2, 4))
        .map(|object| {
            let mut names: Vec<usize> = (0..NAMES).collect();
            rng.shuffle(&mut names);
            let mut symbols: Vec<RawSymbol> = Vec::new();
            let mut directives = String::new();
            for name in names {
                if object == 0 || rng.chance(70) {
                    let label = format!("common{name}");
                    if object > 0 && !defined[name] && rng.chance(5) {
                        defined[name] = true;
                        symbols.push(sym(&label, rng.range(0, 64), 2, 2));
                    } else {
                        let size = *rng.pick(SIZES);
                        let (known, align) = &mut largest[name];
                        *known = size.max(*known);
                        if rng.chance(20) {
                            let power = rng.range(0, 7);
                            *align = (1 << power).max(*align);
                            directives += &format!(" -aligncomm:\"{label}\",{power}");
                        }
                        symbols.push(sym(&label, size, 0, 2));
                    }
                }
            }
            let mut sections = vec![
                section(".text", &[0xc3], TEXT, &[]),
                section(".defined", &[1; 64], DATA, &[]),
                section(".drectve", directives.as_bytes(), DIRECTIVES, &[]),
            ];
            if object == 0 {
                let index = |name| symbols.iter().position(|symbol| symbol.name == format!("common{name}")).unwrap();
                let references: Vec<_> = (0..NAMES).map(|name| (name as u32 * 8, index(name) as u32, 1)).collect();
                sections.push(section(".table", &[0; NAMES * 8], DATA, &references));
                symbols.push(sym("entry", 0, 1, 2));
            }
            f.object(&format!("commons{object}"), &sections, &symbols, 0x8664)
        })
        .collect();
    for ((size, _), defined) in largest.iter_mut().zip(defined) {
        *size *= u32::from(!defined);
    }
    (inputs, largest)
}

/// [`table`] of a MinGW link.
fn placements(f: &Fixture, linker: &Path, inputs: &[PathBuf]) -> Vec<(Vec<u8>, u32)> {
    let out = f.path("commons.exe");
    let mut command = Command::new(linker);
    command.current_dir(f.t.dir.path()).env("BALD_CACHE", "0").args(["-m", "i386pep", "-e", "entry", "-o"]);
    let output = command.arg(&out).args(inputs).output().unwrap();
    assert!(output.status.success(), "{}: {}", linker.display(), String::from_utf8_lossy(&output.stderr));
    table(&Image::read(&out))
}

/// Each common's section and RVA.
fn table(image: &Image) -> Vec<(Vec<u8>, u32)> {
    (image.section(b".table").as_chunks::<8>().0.iter())
        .map(|address| {
            let rva = (le(address) - image.base) as u32;
            (image.sections[usize::from(image.coordinate(rva).0) - 1].name.clone(), rva)
        })
        .collect()
}

#[test]
fn commons_of_several_sizes_have_the_largest_ones_room_and_alignment() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    if !have_mingw_tools(&[]) {
        return;
    }
    let lld = reference_lld_path(Flavor::LdLld);
    let [bald_gnu, bald_lld] = ["x86_64-w64-mingw32-ld", "ld.lld"].map(|flavor| bald_as(f.t.dir.path(), flavor));
    // GNU ld aligns to four bytes at most without a directive.
    let linkers = [(&gnu_ld(), 4), (&bald_gnu, 16), (&lld, 16), (&bald_lld, 16)];
    for seed in 0..24 {
        let (inputs, largest) = objects(&f, seed);
        for (linker, natural) in linkers {
            let name = linker.display();
            let mut commons = Vec::new();
            for ((section, at), (size, align)) in placements(&f, linker, &inputs).into_iter().zip(largest) {
                assert_eq!(section == b".defined", size == 0, "{name} seed {seed}");
                if size > 0 {
                    let align = size.next_power_of_two().min(natural).max(align);
                    assert!(at.is_multiple_of(align), "{name} seed {seed}: {size} bytes at {at:#x}, not {align}");
                    commons.push(at..at + size);
                }
            }
            commons.sort_by_key(|common| common.start);
            let overlap = commons.windows(2).find(|pair| pair[0].end > pair[1].start);
            assert_eq!(overlap, None, "{name} seed {seed}");
        }
    }
}

#[test]
fn commons_of_several_sizes_are_placed_like_lld_link() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for seed in 0..24 {
        let inputs = objects(&f, seed).0;
        let [bald, lld] = LINKERS.map(|linker| table(&f.link(linker, "commons", &inputs, &["/opt:noref"]).0));
        assert_eq!(bald, lld, "seed {seed}");
    }
}

/// Commons keep the alignment of a directive when `.bss` merges into a table
/// that itself merges elsewhere, however the directive spells the number.
#[test]
fn directive_alignments_survive_merges_of_tables() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for power in ["9", "0x9", "011"] {
        let sections = [
            section(".text", &[0xc3], TEXT, &[]),
            section(".other", &[1], DATA, &[]),
            section(".table", &[0; 8], DATA, &[(0, 1, 1)]),
            section(".drectve", format!("/aligncomm:big,{power}").as_bytes(), DIRECTIVES, &[]),
        ];
        let input = f.object("aligned", &sections, &[sym("entry", 0, 1, 2), sym("big", 64, 0, 2)], 0x8664);
        let options = ["/opt:noref", "/merge:.bss=.edata", "/merge:.edata=.other"];
        for linker in LINKERS {
            let placed = table(&f.link(linker, "aligned", std::slice::from_ref(&input), &options).0);
            assert!(placed[0].1.is_multiple_of(512), "{linker:?} {power}: {placed:?}");
        }
    }
}
