//! Relinks of generated Mach-O programs against links from scratch. See
//! `bald-test-support-relink-macho`, and the long mode in `scripts/README.md`.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{macho_sections, symbol_table};
use bald_test_support_relink::session::{Format, fuzz, scenario};
use bald_test_support_relink_macho::{Image, Macho};
use bald_test_support_relink_program::edits::Edit;

fn macho() -> Option<Macho> {
    Macho::new(bald_executable())
}

#[test]
fn macho_x86_64_relinks_match_scratch_links() {
    if let Some(macho) = macho() {
        fuzz(&macho.x86_64(), 3, 12);
    }
}

#[test]
fn macho_relinks_match_scratch_links() {
    if let Some(macho) = macho() {
        fuzz(&macho, 3, 12);
    }
}

#[test]
fn macho_cxx_relinks_match_scratch_links() {
    let Some(macho) = macho() else { return };
    for macho in [macho.clone(), macho.x86_64()] {
        fuzz(&macho.cxx(), 2, 12);
    }
}

#[test]
fn macho_dylib_relinks_match_scratch_links() {
    let Some(macho) = macho() else { return };
    for macho in [macho.clone(), macho.x86_64()] {
        fuzz(&macho.cxx().dylib(), 2, 12);
    }
}

/// Each new version of a unit is an object of another name, as rustc's
/// codegen units are when it repartitions a crate: `--incremental` patches
/// remove the old objects and add the new ones.
#[test]
fn macho_codegen_unit_relinks_match_scratch_links() {
    if let Some(macho) = macho() {
        fuzz(&macho.units(), 3, 12);
    }
}

/// The symbolic comparison is not vacuous: retargeting one branch, keeping
/// every byte's position, is a difference.
#[test]
fn symbolic_comparison_sees_a_misdirected_call() {
    let Some(macho) = macho() else { return };
    let dir = tempfile::tempdir().unwrap();
    let path = |name: &str| dir.path().join(name);
    std::fs::create_dir_all(path("aux")).unwrap();
    macho.setup(dir.path()).unwrap();
    std::fs::write(
        path("a.c"),
        "__attribute__((noinline)) int f(int x) { return x + 1; }\n\
         __attribute__((noinline)) int g(int x) { return x + 2; }\n\
         int main(int argc, char **argv) { return f(argc); }\n",
    )
    .unwrap();
    macho.compile(&path("a.c"), &path("a.o"), &["-O1"]).unwrap();
    bald_test_support_macho::macho::link_command()
        .args(["-arch", "arm64", "-syslibroot"])
        .arg(path("aux/sdk"))
        .args(["-lSystem", "-o"])
        .arg(path("prog"))
        .arg(path("a.o"))
        .checked_output();
    let mut bytes = std::fs::read(path("prog")).unwrap();
    let symbols = symbol_table(&bytes);
    let at = |name: &str| symbols.iter().find(|s| s.name == name).unwrap().n_value;
    let text = macho_sections(&bytes).1.into_iter().find(|s| s.name == "__text").unwrap();
    let offset = |address: u64| (address - text.address + u64::from(text.file_offset)) as usize;
    let call = (at("_main")..at("_main") + 64)
        .step_by(4)
        .find(|&pc| Le::get_at::<u32>(&bytes, offset(pc)) & 0x7c00_0000 == 0x1400_0000)
        .unwrap();
    let opcode = Le::get_at::<u32>(&bytes, offset(call)) & 0xfc00_0000;
    let word = opcode | ((at("_g").wrapping_sub(call) >> 2) as u32 & 0x3ff_ffff);
    bytes[offset(call)..offset(call) + 4].copy_from_slice(&word.to_le_bytes());
    std::fs::write(path("misdirected"), bytes).unwrap();
    let (good, bad) = (Image::read(&path("prog")).unwrap(), Image::read(&path("misdirected")).unwrap());
    assert_eq!(good.code_view(), Image::read(&path("prog")).unwrap().code_view());
    assert_ne!(good.code_view(), bad.code_view());
}

const SCENARIO: &[Edit] = &[
    Edit::BodyConstant(0, 0),
    Edit::DataValues(0, 0),
    Edit::ToggleArchive(1),
    Edit::BodyConstant(1, 0),
    Edit::Touch(0),
    Edit::Racy(0, 0),
    Edit::ToggleSymlink(0),
    Edit::BodyConstant(0, 0),
    Edit::Revert(0),
    Edit::Order,
    // --incremental: atoms grow, move and appear.
    Edit::LinkFlag(0),
    Edit::BodyResize(0, 0),
    Edit::BodyResize(1, 0),
    Edit::AddFunc(0),
    Edit::Rewire(0, 0),
    Edit::GlobalResize(0, 0),
    Edit::AddGlobal(1),
    Edit::ToggleWeak(0, 0),
    Edit::Visibility(1, 0),
    Edit::RemoveFunc(1, 0),
    Edit::LinkFlag(2),
    Edit::BodyResize(0, 1),
    Edit::DataValues(1, 0),
];

#[test]
fn macho_scenarios_match_scratch_links() {
    if let Some(macho) = macho() {
        for seed in [401, 402] {
            eprintln!("{:?}", scenario(&macho, seed, SCENARIO));
        }
    }
}

const UNIT_SCENARIO: &[Edit] = &[
    Edit::LinkFlag(0),
    Edit::BodyConstant(0, 0),
    Edit::BodyResize(1, 0),
    Edit::AddUnit,
    Edit::AddFunc(0),
    Edit::RemoveUnit(1),
    Edit::Rewire(0, 0),
    Edit::Revert(0),
    Edit::BodyConstant(0, 0),
];

/// Codegen units that come and go under `--incremental`, as rustc's do.
#[test]
fn macho_codegen_unit_scenarios_match_scratch_links() {
    if let Some(macho) = macho() {
        let macho = macho.units();
        for seed in [411, 412] {
            eprintln!("{:?}", scenario(&macho, seed, UNIT_SCENARIO));
        }
    }
}
