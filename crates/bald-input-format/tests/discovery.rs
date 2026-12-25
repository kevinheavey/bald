use bald_binary_read::endian::{ByteOrder, Le};
use bald_input_format::{DetectFlags, Detection, Files, InputFormat, detect_with_elf_arch, detect_with_remap};
use std::path::{Path, PathBuf};

fn discover(paths: &[PathBuf]) -> Option<InputFormat> {
    let names: Vec<_> = paths.iter().map(|path| path.to_str().unwrap()).collect();
    let args =
        bald_test_support_par::par(|par| bald_args::parse(par, names.into_iter())).unwrap().continue_value().unwrap();
    match bald_test_support_par::par(|par| detect_with_elf_arch(par, None, &args.common.inputs, &[])).0 {
        Detection::Recognized(format) => Some(format),
        Detection::Unknown { .. } | Detection::AmbiguousBitcode { .. } => None,
        Detection::Unreadable(_) => panic!("fixture was not readable"),
    }
}

fn archive(members: &[Vec<u8>]) -> Vec<u8> {
    let mut bytes = b"!<arch>\n".to_vec();
    for (index, member) in members.iter().enumerate() {
        let header =
            format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", format!("m{index}.o/"), 0, 0, 0, "100644", member.len());
        assert_eq!(header.len(), 60);
        bytes.extend_from_slice(header.as_bytes());
        bytes.extend_from_slice(member);
        if member.len() % 2 != 0 {
            bytes.push(b'\n');
        }
    }
    bytes
}

#[test]
fn weak_evidence_never_overrides_concrete_loose_or_archive_headers() {
    let dir = tempfile::tempdir().unwrap();
    let mut elf = vec![0u8; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut elf, 18, 62u16);
    let mut coff = vec![0u8; 20];
    Le::put_at::<u16>(&mut coff, 0, 0x8664u16);
    let macho = 0xfeed_facfu32.to_le_bytes().to_vec();
    let mut weak = vec![b"SECTIONS {}\n".to_vec(), b"BC\xc0\xde".to_vec(), b"\xde\xc0\x17\x0b".to_vec()];
    for size in [0, 1, 2, 4, 19, 20, 21, 64, 127, 4096] {
        weak.push(vec![0; size]);
    }
    for prefix in [b"\x64\x86".as_slice(), b"BC\xc0\xde", b"\x7fEL"] {
        for size in 0..prefix.len() {
            weak.push(prefix[..size].to_vec());
        }
    }
    for (control, expected) in [(elf, InputFormat::Elf), (coff, InputFormat::Coff), (macho, InputFormat::Macho)] {
        let object = dir.path().join("valid.o");
        std::fs::write(&object, &control).unwrap();
        for (index, bytes) in weak.iter().enumerate() {
            let suspect = dir.path().join("suspect");
            std::fs::write(&suspect, bytes).unwrap();
            for paths in [vec![suspect.clone(), object.clone()], vec![object.clone(), suspect.clone()]] {
                core::assert_eq!(discover(&paths), Some(expected), "weak case {index}");
                core::assert_eq!(discover(&paths), Some(expected), "repeat {index}");
            }
            for members in [vec![bytes.clone(), control.clone()], vec![control.clone(), bytes.clone()]] {
                let library = dir.path().join("input.a");
                std::fs::write(&library, archive(&members)).unwrap();
                assert_eq!(discover(&[library]), Some(expected), "archive {index}");
            }
        }
    }
}

#[test]
fn weak_archives_yield_to_the_first_archive_with_concrete_members() {
    let dir = tempfile::tempdir().unwrap();
    let empty = dir.path().join("empty");
    let bitcode = dir.path().join("bc");
    let coff = dir.path().join("coff");
    let wasm = dir.path().join("wasm");
    std::fs::write(&empty, archive(&[])).unwrap();
    std::fs::write(&bitcode, archive(&[b"BC\xc0\xde".to_vec()])).unwrap();
    let mut member = vec![0; 20];
    Le::put_at(&mut member, 0, 0x8664u16);
    std::fs::write(&coff, archive(&[member])).unwrap();
    std::fs::write(&wasm, archive(&[b"\0asm\x01\0\0\0".to_vec()])).unwrap();
    // The archive reread must use the same positional remap as its header.
    let remapped = bald_test_support_par::par(|par| bald_args::parse(par, ["logical"; 17].into_iter()))
        .unwrap()
        .continue_value()
        .unwrap();
    let lookup = |_: &Path, position: usize| Some(if position == 16 { coff.clone() } else { empty.clone() });
    let detect = |open_target| {
        bald_test_support_par::par(|par| {
            detect_with_remap(
                par,
                Files { root: None, memory: None },
                &remapped.common.inputs,
                &[],
                Some(&lookup),
                DetectFlags { lld: true, open_target },
            )
        })
        .0
    };
    assert!(matches!(detect(true), Detection::Recognized(InputFormat::Coff)));
    // A driver that fixes the target keeps the first archive's answer, as
    // the matching LLD driver accepts an unused foreign archive.
    assert!(matches!(detect(false), Detection::Unknown { .. }));
    let weak = [empty.to_str().unwrap(), bitcode.to_str().unwrap(), empty.to_str().unwrap()];
    let parsed =
        bald_test_support_par::par(|par| bald_args::parse(par, weak.into_iter())).unwrap().continue_value().unwrap();
    assert!(matches!(
        bald_test_support_par::par(|par| detect_with_elf_arch(par, None, &parsed.common.inputs, &[])).0,
        Detection::AmbiguousBitcode { path } if path == bitcode
    ));
    for (first, second, format) in [(&wasm, &coff, InputFormat::Wasm), (&coff, &wasm, InputFormat::Coff)] {
        for padding in [0, 1, 16] {
            let mut paths = vec![empty.clone(); padding];
            paths.extend([bitcode.clone(), first.clone(), second.clone()]);
            assert_eq!(discover(&paths), Some(format));
        }
    }
}
