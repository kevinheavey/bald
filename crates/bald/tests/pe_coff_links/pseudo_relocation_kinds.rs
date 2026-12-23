//! Every relocation type a MinGW auto-import can have: after the runtime
//! relocator's work each field must hold what its type asks for, in GNU ld's
//! and LLD's images as in Bald's.

use crate::lld_link_fixture::{ARCHES, Arch, Fixture, Image};
use crate::support::gnu_ld;
use bald_test_support_base::bald_as;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_pe::coff_object::{TEXT, section, sym};
use std::path::{Path, PathBuf};
use std::process::Command;

const DATA: u32 = 0xc040_0040;
/// The image and the imported variable, below 2 GiB where every field fits.
const BASE: u64 = 0x1000_0000;
const VARIABLE: u64 = 0x1234_5678;

/// What a field counts from: nothing, the image's base, or as many bytes
/// past its own start.
#[derive(Clone, Copy)]
enum From {
    Zero,
    Base,
    Site(u64),
}

#[derive(Clone, Copy)]
struct Kind {
    code: u16,
    width: usize,
    from: From,
}

const fn absolute(code: u16, width: usize) -> Kind {
    Kind { code, width, from: From::Zero }
}

const fn relative(code: u16, from: u64) -> Kind {
    Kind { code, width: 4, from: From::Site(from) }
}

fn machine(arch: Arch) -> (u16, &'static str) {
    match arch {
        Arch::X64 => (0x8664, "i386pep"),
        Arch::I386 => (0x14c, "i386pe"),
        Arch::Arm64 => (0xaa64, "arm64pe"),
    }
}

/// The relocation types a pseudo-relocation can stand for; the image-relative
/// one, which only GNU ld takes; and the section and section-relative ones,
/// whose fields the runtime cannot correct.
fn kinds(arch: Arch) -> (Vec<Kind>, u16, [u16; 2]) {
    match arch {
        // REL32_1 to REL32_5 precede an immediate, as in `movl $5, counter(%rip)`.
        Arch::X64 => {
            let relatives = (0..6).map(|after| relative(4 + after, 4 + u64::from(after)));
            ([absolute(1, 8), absolute(2, 4)].into_iter().chain(relatives).collect(), 3, [0xa, 0xb])
        }
        Arch::I386 => (vec![absolute(6, 4), relative(0x14, 4)], 7, [0xa, 0xb]),
        // LLD refuses REL32 (0x11) and leaves ADDR32 (1) without a base
        // relocation; Bald takes both.
        Arch::Arm64 => (vec![absolute(0xe, 8)], 2, [0xd, 8]),
    }
}

/// An object with `kinds` against an imported variable, addends 0, 12 and
/// -4, in both code and data; `.data` starts with the list's bounds.
/// Returns each site's section, offset, kind and addend too.
fn object(f: &Fixture, arch: Arch, kinds: &[Kind]) -> (PathBuf, Vec<(usize, u32, usize, i64)>) {
    let pointer = if arch == Arch::I386 { (6, 4) } else { (absolute_pointer(arch), 8) };
    let mut bodies = [vec![0xc3; 16], vec![0; 16]];
    let mut relocations = [vec![], vec![(0, 2, pointer.0), (pointer.1, 3, pointer.0)]];
    let mut sites = Vec::new();
    for (index, kind) in kinds.iter().enumerate() {
        for addend in [0i64, 12, -4] {
            for (section, body) in bodies.iter_mut().enumerate() {
                let at = body.len() as u32;
                relocations[section].push((at, 4, kind.code));
                body.extend(&addend.to_le_bytes()[..kind.width]);
                body.resize(body.len().next_multiple_of(16), 0);
                sites.push((section, at, index, addend));
            }
        }
    }
    let prefix = arch.prefix();
    let symbols = [
        sym(&format!("{prefix}entry"), 0, 1, 2),
        sym(&format!("{prefix}_pei386_runtime_relocator"), 0, 1, 2),
        sym(&format!("{prefix}__RUNTIME_PSEUDO_RELOC_LIST__"), 0, 0, 2),
        sym(&format!("{prefix}__RUNTIME_PSEUDO_RELOC_LIST_END__"), 0, 0, 2),
        sym(&format!("{prefix}variable"), 0, 0, 2),
    ];
    let sections =
        [section(".text", &bodies[0], TEXT, &relocations[0]), section(".data", &bodies[1], DATA, &relocations[1])];
    (f.object("imports", &sections, &symbols, machine(arch).0), sites)
}

fn absolute_pointer(arch: Arch) -> u16 {
    if arch == Arch::Arm64 { 0xe } else { 1 }
}

fn link(f: &Fixture, linker: &Path, arch: Arch, inputs: &[&Path], out: &Path) -> Result<(), String> {
    let mut command = Command::new(linker);
    command.current_dir(f.t.dir.path()).env("BALD_CACHE", "0").args(["-m", machine(arch).1, "-e"]);
    command.arg(format!("{}entry", arch.prefix())).args(["--enable-auto-import", "--enable-runtime-pseudo-reloc"]);
    let output = command.arg(format!("--image-base={BASE:#x}")).arg("-o").arg(out).args(inputs).output().unwrap();
    if output.status.success() { Ok(()) } else { Err(String::from_utf8_lossy(&output.stderr).into_owned()) }
}

/// What mingw-w64's `_pei386_runtime_relocator` does in the image loaded
/// `delta` above its base. Returns the patched fields' RVAs and widths.
fn relocate(image: &mut Image, name: &str, delta: u64) -> Vec<(u32, usize)> {
    image.rebase(delta);
    let data = image.find(b".data").unwrap().rva;
    let width = if image.pe32 { 4 } else { 8 };
    let [start, end] = [0, width].map(|at| (image.pointer_at(data + at) - image.base) as u32);
    assert_eq!([0, 4, 8].map(|at| image.integer(start + at, 4)), [0, 0, 1], "version 2 header");
    let mut patched = Vec::new();
    for entry in (start + 12..end).step_by(12) {
        let [slot, target, flags] = [0, 4, 8].map(|at| image.integer(entry + at, 4) as u32);
        let imported = &image.memory[image.integer(slot, 4) as usize + 2..];
        assert!(imported.starts_with(name.as_bytes()) && imported[name.len()] == 0, "slot {slot:#x}");
        let width = flags as usize / 8;
        let value = image.integer(target, width).wrapping_sub(image.base + u64::from(slot)).wrapping_add(VARIABLE);
        image.memory[target as usize..target as usize + width].copy_from_slice(&value.to_le_bytes()[..width]);
        patched.push((target, width));
    }
    patched.sort_unstable();
    patched
}

#[test]
fn auto_imported_fields_of_every_type_reach_their_variable() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for arch in ARCHES {
        let (kinds, image_relative, unsupported) = kinds(arch);
        let variable = format!("{}variable", arch.prefix());
        let library = f.imp(&variable, "provider.dll", arch, 1);
        let mut references = vec![(reference_lld_path(Flavor::LdLld), "ld.lld")];
        if arch == Arch::X64 && gnu_ld().is_file() {
            references.push((gnu_ld(), "x86_64-w64-mingw32-ld"));
        }
        for (reference, flavor) in &references {
            let gnu = *flavor != "ld.lld";
            let image_relative = Kind { code: image_relative, width: 4, from: From::Base };
            let kinds: Vec<Kind> = kinds.iter().copied().chain(gnu.then_some(image_relative)).collect();
            let refused = unsupported.iter().copied().chain((!gnu).then_some(image_relative.code));
            for linker in [reference, &bald_as(f.t.dir.path(), flavor)] {
                let name = linker.display();
                let (input, sites) = object(&f, arch, &kinds);
                let out = f.path("imports.exe");
                link(&f, linker, arch, &[&input, &library], &out).unwrap_or_else(|error| panic!("{name}: {error}"));
                for delta in [0, 0x2_0000] {
                    let mut image = Image::load(&out);
                    let starts = [b".text", b".data"].map(|name| image.find(name).unwrap().rva);
                    let patched = relocate(&mut image, &variable, delta);
                    let mut expected: Vec<_> =
                        sites.iter().map(|&(section, at, kind, _)| (starts[section] + at, kinds[kind].width)).collect();
                    expected.sort_unstable();
                    assert_eq!(patched, expected, "{name} {arch:?}");
                    for &(section, at, kind, addend) in &sites {
                        let (kind, rva) = (&kinds[kind], starts[section] + at);
                        let from = match kind.from {
                            From::Zero => 0,
                            From::Base => image.base,
                            From::Site(after) => image.base + u64::from(rva) + after,
                        };
                        let want = VARIABLE.wrapping_add_signed(addend).wrapping_sub(from);
                        let found = image.integer(rva, kind.width);
                        let want = want & (u64::MAX >> (64 - kind.width * 8));
                        assert_eq!(found, want, "{name} {arch:?} type {:#x} addend {addend}", kind.code);
                    }
                }
                // GNU ld links these to images that go wrong when they run.
                for code in refused.clone().filter(|_| !(gnu && linker == reference)) {
                    let (input, _) = object(&f, arch, &[absolute(code, 4)]);
                    let error = link(&f, linker, arch, &[&input, &library], &out).unwrap_err();
                    assert!(error.contains("variable"), "{name} {arch:?} type {code:#x}: {error}");
                }
            }
        }
    }
}
