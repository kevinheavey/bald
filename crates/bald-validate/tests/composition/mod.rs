//! Check the composition of a verified shared library and its actual callers.
use super::{
    Dependency, Error, HashStyle, INTERP, Options, Request, Search, build, dual_provider, parse_pie, request, section,
    validate, validate_library,
};
use std::fs;
use std::path::Path;
use std::process::Command;

#[test]
fn loader_identity_is_checked_before_publishing_a_provider() {
    let tmp = tempfile::tempdir().unwrap();
    let provider = dual_provider(tmp.path(), "V1 {}; V2 {};", true);
    let mut image = provider.image.clone();
    let req = bald_validate_dynsym::Request {
        soname: provider.name.as_bytes(),
        hashes: HashStyle::Both,
        version_script: Some(provider.script.as_bytes()),
        version_symbols: true,
    };
    let check = |image: &[u8]| validate_library(&Options::default(), &[&provider.object], image, req).map(|_| ());
    for abi in [0, 3] {
        image[7] = abi;
        check(&image).unwrap();
        for i in 9..16 {
            let mut bad = image.clone();
            bad[i] = 1;
            assert!(
                matches!(check(&bad), Err(Error::Contradiction(s)) if s.contains("padding")),
                "ABI {abi}, byte {i}"
            );
        }
    }
    image[7..9].copy_from_slice(&[0, 1]);
    assert!(matches!(check(&image), Err(Error::Contradiction(s)) if s.contains("System V ABI version")));
    // GNU ABI extensions depend on the loader. A different OS or new
    // processor flags would also require a different contract.
    for (abi, version, flags) in [(9, 0, 0), (3, 1, 0), (3, 255, 0), (0, 0, 1)] {
        image[7..9].copy_from_slice(&[abi, version]);
        image[48] = flags;
        assert!(matches!(check(&image), Err(Error::Unsupported(s)) if s.contains("x86-64 Linux ABI")));
    }
}

fn displacement(image: &mut [u8], at: usize, target: u64, pc: u64) {
    let offset = i32::try_from(i128::from(target) - i128::from(pc)).unwrap();
    image[at..at + 4].copy_from_slice(&offset.to_le_bytes());
}

#[test]
fn two_imports_can_reorder_stubs_slots_and_records_without_changing_calls() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let supplier = dual_provider(dir, "V1 {}; V2 {};", true);
    let lib = supplier.validate();
    let libs = [Dependency { library: &lib, as_needed: true }];
    let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&libs) };
    let (input, original) = build(
        dir,
        ".symver old,public@V1; call old@PLT; mov %eax,%ebx; call public@PLT; imul $10,%ebx,%edi; add %eax,%edi; mov $60,%eax; syscall",
        req,
    );
    validate(&input, &original, req).unwrap();
    let elf = parse_pie(&original).unwrap();
    let text = section(&elf, b".text");
    let plt = section(&elf, b".plt");
    let got = section(&elf, b".got.plt");
    let rela = section(&elf, b".rela.plt");
    assert_eq!((text.data[0], text.data[7]), (0xe8, 0xe8));
    assert_eq!((plt.size, got.size, rela.size), (48, 40, 48));
    // The two imports have *the same* name. Only the client version
    // requirement linked from each symbol row tells them apart.
    let symbols = section(&elf, b".dynsym").data.as_chunks::<24>().0;
    assert_eq!(symbols[1][4..], symbols[2][4..]);
    let versym = section(&elf, b".gnu.version");
    let needs = section(&elf, b".gnu.version_r");
    assert_eq!((versym.size, needs.size), (6, 48));
    let names = section(&elf, b".dynstr").data;
    // The string table may store the spelling once or once per import.
    for symbol in &symbols[1..=2] {
        let offset = u32::from_le_bytes(symbol[..4].try_into().unwrap()) as usize;
        assert!(names[offset..].starts_with(b"public\0"));
    }
    let aux = [b"V1\0", b"V2\0"].map(|version| {
        let i = [16, 32]
            .into_iter()
            .find(|&at| {
                let offset = u32::from_le_bytes(needs.data[at + 8..at + 12].try_into().unwrap()) as usize;
                names[offset..].starts_with(version)
            })
            .unwrap();
        needs.offset as usize + i + 6
    });

    // Independently choose the order at each edge. Every variant has two
    // calls, two valid stubs, two in-range slots and two distinct imports.
    // The input fixes the versions each call requires. Stub, slot,
    // relocation, import row and version numbering can all vary.
    let mut valid = 0;
    for bits in 0..256u64 {
        let [call, stub, slot, record, push, initial, symbol, version] = std::array::from_fn(|n| (bits >> n) & 1);
        let mut candidate = original.clone();
        for i in 0..2u64 {
            let entry = 16 + 16 * (i ^ stub);
            let word = 24 + 8 * (i ^ slot);
            let site = 7 * (i ^ call);
            let at = (plt.offset + entry) as usize;
            displacement(&mut candidate, (text.offset + site + 1) as usize, plt.addr + entry, text.addr + site + 5);
            displacement(&mut candidate, at + 2, got.addr + word, plt.addr + entry + 6);
            candidate[at + 7..at + 11].copy_from_slice(&((i ^ push) as u32).to_le_bytes());
            let at = (got.offset + word) as usize;
            let fallback = plt.addr + 16 + 16 * (i ^ initial) + 6;
            candidate[at..at + 8].copy_from_slice(&fallback.to_le_bytes());
            let at = (rela.offset + 24 * (i ^ record)) as usize;
            candidate[at..at + 8].copy_from_slice(&(got.addr + word).to_le_bytes());
            candidate[at + 12..at + 16].copy_from_slice(&(i as u32 + 1).to_le_bytes());
            let at = versym.offset as usize + 2 * (i as usize + 1);
            candidate[at..at + 2].copy_from_slice(&(2 + (i ^ symbol) as u16).to_le_bytes());
            let at = aux[i as usize];
            candidate[at..at + 2].copy_from_slice(&(2 + (i ^ version) as u16).to_le_bytes());
        }
        let result = validate(&input, &candidate, req);
        if push != record || initial != stub {
            assert!(
                matches!(&result, Err(Error::Contradiction(s)) if s.contains("lazy PLT dispatch")),
                "{bits}: {result:?}"
            );
            continue;
        }
        // Follow the permutation from the first call through the import
        // row and version index to the provider. Each swap reverses it.
        let correct = call ^ symbol ^ version == 0;
        if correct {
            result.unwrap();
            valid += 1;
        } else {
            assert!(
                matches!(&result, Err(Error::Contradiction(s)) if s.contains("expected target")),
                "{bits}: {result:?}"
            );
        }
        // Observe all internally coherent layouts with glibc, including
        // those that reverse the two calls while retaining both imports.
        if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
            fs::write(dir.join("app"), &candidate).unwrap();
            let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
            assert_eq!(status.code(), Some(if correct { 12 } else { 21 }), "{bits}");
        }
    }
    assert_eq!(valid, 32);
}

#[test]
fn a_zero_version_hash_changes_runtime_lookup_but_never_the_link_requirement() {
    // The two version names differ by a single byte and have SysV hashes
    // zero and one respectively. glibc treats zero as an unversioned use.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (name, hash) in [("hxxxzd0", 0u32), ("hxxxzd1", 1)] {
        assert_eq!(bald_validate_elf::hash::sysv(name.as_bytes()), hash);
        for old_first in [true, false] {
            let script = if old_first { format!("V1 {{}}; {name} {{}};") } else { format!("{name} {{}}; V1 {{}};") };
            let provider = super::named_dual_provider(dir, &script, true, name);
            let lib = provider.validate();
            let deps = [Dependency { library: &lib, as_needed: true }];
            for now in [false, true] {
                let req = Request { now, search: Some(Search::Runpath(b"$ORIGIN")), ..request(&deps) };
                for call in ["call public@PLT", "call *public@GOTPCREL(%rip)"] {
                    let (input, app) = build(dir, &format!("{call}; mov %eax,%edi; mov $60,%eax; syscall"), req);
                    let client = validate(&input, &app, req).unwrap();
                    let [import] = client.imports() else { panic!("expected one import") };
                    let compat = old_first && hash == 0;
                    let expected = if compat { b"V1".as_slice() } else { name.as_bytes() };
                    assert_eq!(import.version, Some(name.as_bytes()));
                    assert_eq!(import.definition, Some((0, lib.lookup(b"public", Some(expected)).unwrap().row)));
                    if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                        let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
                        assert_eq!(status.code(), Some(if compat { 1 } else { 2 }), "{script} {call} now={now}");
                    }

                    // Change both the required name and its hash. The table
                    // is self-consistent but no longer names this provider's version.
                    let elf = parse_pie(&app).unwrap();
                    let needs = section(&elf, b".gnu.version_r");
                    assert_eq!(needs.size, 32);
                    let index = u32::from_le_bytes(needs.data[24..28].try_into().unwrap());
                    let start = section(&elf, b".dynstr").offset as usize + index as usize;
                    let mut bad = app.clone();
                    bad[start + name.len() - 1] ^= 1;
                    bad[needs.offset as usize + 16] ^= 1;
                    assert!(
                        matches!(validate(&input, &bad, req), Err(Error::Contradiction(s)) if s.contains("version"))
                    );
                }
            }
        }
    }
}
