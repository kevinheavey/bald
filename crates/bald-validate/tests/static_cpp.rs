//! An ordinary compiler link with libstdc++, its unwinder and glibc.
//! All three translation units instantiate the same non-inlined template.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_elf::parse;
use std::fs;

const SHARED: &str = r#"
template<typename T> __attribute__((noinline)) T bump(T n) { return n+1; }
extern int count;
int call(int n);
int run(int n);
"#;
const MAIN: &str = r#"
int count;
struct Boot { Boot() { count = bump(4); } };
Boot boot;
int main() {
    int a = run(0);
    int b = run(11);
    int c = run(-1);
    return count != 8 || a != 1 || b != 12 || c != 23;
}
"#;
const CALL: &str = r#"
struct Guard { ~Guard(){ count = bump(count); } };
int call(int n) {
    Guard guard;
    if (n > 0) throw n;
    if (n < 0) throw 'x';
    return bump(n);
}
"#;
const HANDLER: &str = r#"
int run(int n) {
    try { return call(n); }
    catch (int caught) { return bump(caught); }
    catch (...) { return 23; }
}
"#;

#[test]
#[ignore = "requires g++, static libstdc++ and glibc, Bald and the link_snapshot example"]
fn static_constructor_and_cleanup_on_both_exception_paths() {
    check("-static", "-fPIE");
}

#[test]
#[ignore = "requires g++, libstdc++ and glibc, Bald and the link_snapshot example"]
fn hosted_pic_personality_and_typeinfo_imports() {
    check("-pie", "-fPIC");
}

#[test]
#[ignore = "requires g++, libstdc++ and glibc, Bald and the link_snapshot example"]
fn hosted_pie_copies_versioned_typeinfo() {
    check("-pie", "-fPIE");
}

fn check(mode: &str, pic: &str) {
    let dir = tempfile::tempdir().unwrap();
    let unit = |name: &str, body: &str| {
        let path = dir.path().join(name);
        fs::write(&path, format!("{SHARED}{body}")).unwrap();
        path
    };
    let call = unit("call.cc", CALL);
    let handler = unit("handler.cc", HANDLER);
    // Keep an explicit build ID so a damaged field reaches its semantic check.
    let saved = hosted::link(
        "g++",
        "bfd",
        &format!("{SHARED}{MAIN}"),
        &[mode, "-O0", pic, "-Wl,--build-id=0x1234abcd", call.to_str().unwrap(), handler.to_str().unwrap()],
        b"",
    );
    let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(coverage.frames > 0 && coverage.fields > 0);
    let read = if mode == "-pie" { bald_validate_elf::parse_pie } else { parse };
    let image = read(&saved.image).unwrap();
    let symbol = |name: &[u8]| {
        let mut rows = image.symbols.iter().filter(|s| s.name == name);
        let s = *rows.next().unwrap_or_else(|| panic!("missing {:?}", String::from_utf8_lossy(name)));
        assert!(rows.next().is_none());
        s
    };
    let section = |name: &[u8]| *image.sections.iter().find(|s| s.name == name).unwrap();
    let reject = |bad: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, bad).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains(reason)), "{err}");
    };
    let change = |offset: u64, reason: &str| {
        let mut bad = saved.image.clone();
        bad[offset as usize] ^= 1;
        reject(&bad, reason);
    };

    let template = symbol(b"_Z4bumpIiET_S0_");
    let text = section(b".text");
    change(text.offset + template.value - text.addr, "unrelocated byte");
    let startup = section(b".init_array");
    let slot = startup
        .data
        .as_chunks::<8>()
        .0
        .iter()
        .position(|b| {
            image.symbols.iter().any(|s| s.name.starts_with(b"_GLOBAL__sub_I_") && *b == s.value.to_le_bytes())
        })
        .unwrap();
    let pointer_error = if mode == "-pie" { "unexpected RELA site or addend" } else { "relocation type" };
    change(startup.offset + slot as u64 * 8, pointer_error);
    let data = section(b".data");
    for name in [b"DW.ref.__gxx_personality_v0".as_slice(), b"DW.ref._ZTIi"] {
        let why = if pic == "-fPIE" && name == b"DW.ref._ZTIi" { pointer_error } else { "relocation type" };
        change(data.offset + symbol(name).value - data.addr, why);
    }

    if pic == "-fPIC" {
        // Both cells refer to versioned imports. Redirect a loader write
        // to the other valid slot, then swap only its dynamic symbol.
        let rela = section(b".rela.dyn");
        let cells = [b"DW.ref.__gxx_personality_v0".as_slice(), b"DW.ref._ZTIi"].map(|name| {
            let at = symbol(name).value.to_le_bytes();
            let index = rela.data.as_chunks::<24>().0.iter().position(|row| row[..8] == at).unwrap();
            let start = rela.offset as usize + index * 24;
            assert_eq!(saved.image[start + 8..start + 12], 1u32.to_le_bytes());
            start
        });
        let [personality, info] = cells;
        for (start, width) in [(0, 8), (12, 4)] {
            let mut bad = saved.image.clone();
            bad.copy_within(info + start..info + start + width, personality + start);
            reject(&bad, "wrong imported pointer relocation");
        }
        change(personality as u64 + 16, "wrong imported pointer relocation");
        let row = u32::from_le_bytes(saved.image[info + 12..info + 16].try_into().unwrap());
        change(section(b".gnu.version").offset + u64::from(row) * 2, "version");
    } else if mode == "-pie" {
        // A PC-relative use in another object makes the int typeinfo
        // canonical in the executable. Its DW.ref cell must use the
        // executable copy too, even with a matching RELATIVE addend.
        let rela = section(b".rela.dyn");
        let records = rela.data.as_chunks::<24>().0;
        let copy = records.iter().find(|r| r[8..12] == 5u32.to_le_bytes()).unwrap();
        assert_eq!(records.iter().filter(|r| r[8..12] == 5u32.to_le_bytes()).count(), 2);
        let row = u64::from(u32::from_le_bytes(copy[12..16].try_into().unwrap()));
        change(section(b".dynsym").offset + row * 24 + 16, "COPY symbol metadata");
        change(section(b".gnu.version").offset + row * 2, "version");
        let cell = symbol(b"DW.ref._ZTIi").value;
        let index = records.iter().position(|row| row[..8] == cell.to_le_bytes()).unwrap();
        let other = symbol(b"_ZTIc@CXXABI_1.3").value;
        let mut bad = saved.image.clone();
        for at in [data.offset + cell - data.addr, rela.offset + index as u64 * 24 + 16] {
            bad[at as usize..at as usize + 8].copy_from_slice(&other.to_le_bytes());
        }
        reject(&bad, "expected target");
    }

    // Redirect a typed handler to a different valid LSDA from the
    // throwing function. Both FDEs retain their original code ranges.
    let sites = bald_validate_frames::initial_pc_sites(&image).unwrap();
    let reference = |name: &[u8]| {
        let (index, pc) = sites[&symbol(name).value];
        let frame = image.sections[index];
        let field = pc + 9;
        let at = field as usize;
        assert_eq!(frame.data[at - 1], 4);
        let disp = i32::from_le_bytes(frame.data[at..at + 4].try_into().unwrap());
        let addr = frame.addr + field;
        (frame.offset + field, addr, addr.checked_add_signed(disp.into()).unwrap())
    };
    let (offset, addr, typed) = reference(b"_Z3runi");
    let (_, _, cleanup) = reference(b"_Z4calli");
    assert_ne!(typed, cleanup);
    let table = section(b".gcc_except_table");
    change(table.offset + typed - table.addr, "unrelocated byte");
    let mut bad = saved.image.clone();
    let delta = i32::try_from(i128::from(cleanup) - i128::from(addr)).unwrap();
    bad[offset as usize..offset as usize + 4].copy_from_slice(&delta.to_le_bytes());
    reject(&bad, "wrong personality or LSDA");
}
