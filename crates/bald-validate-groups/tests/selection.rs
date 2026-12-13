#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, parse};
use bald_validate_groups::select;
use object::elf;
use std::collections::BTreeSet;
use std::fs;
use std::process::Command;

const GROUP: &str = r#"
.section .text.handler,"axG",@progbits,key,comdat
.globl handler
handler: ret
.section .data.ptr,"awG",@progbits,key,comdat
.quad handler
.section .rodata.meta,"ao",@progbits,.text.handler
.quad handler
"#;

fn assemble(tool: &str, source: &str) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("input.s"), source).unwrap();
    let mut command = Command::new(tool);
    if tool == "clang" {
        command.arg("-c");
    }
    let result = command.current_dir(dir.path()).args(["-o", "input.o", "input.s"]).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    fs::read(dir.path().join("input.o")).unwrap()
}

fn index(obj: &Elf<'_>, name: &[u8]) -> usize {
    obj.sections.iter().position(|s| s.name == name).unwrap()
}

#[test]
fn first_occurrence_per_signature_keeps_its_whole_group() {
    // The local signature, not the global definition or section names,
    // determines whether two groups compete.
    let a = assemble("as", GROUP);
    let b = assemble("clang", GROUP);
    let c = assemble("as", &GROUP.replace("key", "other_key"));
    for bytes in [[&a, &b, &c, &a], [&b, &a, &c, &b]] {
        let objects = bytes.map(|input| parse(input).unwrap());
        let selection = select(&objects).unwrap();
        let mut discarded = BTreeSet::new();
        for (file, obj) in objects.iter().enumerate() {
            let code = (file, index(obj, b".text.handler"));
            let data = (file, index(obj, b".data.ptr"));
            let meta = (file, index(obj, b".rodata.meta"));
            if file == 0 || file == 2 {
                let peers: BTreeSet<_> = selection.associated(code).collect();
                assert_eq!(peers, BTreeSet::from([data, meta]));
                assert_eq!(selection.associated(data).collect::<Vec<_>>(), [code]);
                assert_eq!(selection.associated(meta).count(), 0);
            } else {
                assert_eq!(selection.associated(code).count(), 0);
                discarded.extend([
                    code,
                    data,
                    meta,
                    (file, index(obj, b".rela.data.ptr")),
                    (file, index(obj, b".rela.rodata.meta")),
                ]);
            }
        }
        assert_eq!(selection.discarded, discarded);
    }
}

#[test]
fn every_group_record_including_duplicates_must_be_well_formed() {
    let bytes = assemble("as", GROUP);
    let input = parse(&bytes).unwrap();
    let g = index(&input, b".group");
    let group = input.sections[g];
    let code = index(&input, b".text.handler");
    let ordinary = index(&input, b".text");
    let data = index(&input, b".data.ptr");
    let rela = index(&input, b".rela.data.ptr");
    let outside = index(&input, b".rela.rodata.meta");
    let sig = group.info;
    for mutation in 0..15 {
        let mut obj = parse(&bytes).unwrap();
        match mutation {
            0 => obj.sections[g].link = code,
            1 => obj.sections[g].info = 0,
            2 => obj.sections[g].info = obj.symbols.len(),
            3 => obj.sections[g].entsize = 8,
            4 => obj.sections[g].size -= 1,
            5 => obj.sections[g].flags = 2,
            6 => obj.symbols[sig].name = b"",
            7 => obj.symbols[sig].section = ordinary,
            8 => obj.symbols[sig].value = 1,
            9 => obj.sections[code].flags &= !u64::from(elf::SHF_GROUP),
            10 => obj.sections[ordinary].flags |= u64::from(elf::SHF_GROUP),
            11 => obj.sections[rela].info = ordinary,
            12 => obj.sections[outside].info = data,
            13 => obj.sections[rela].link = code,
            14 => obj.symbols[0].section = g,
            _ => unreachable!(),
        }
        assert!(select(&[parse(&bytes).unwrap(), obj]).is_err(), "mutation {mutation}");
    }
    for (word, value) in [(0, 0), (0, 3), (1, 0), (1, g as u32), (1, u32::MAX), (2, code as u32)] {
        let mut words = group.data.to_vec();
        words[word * 4..][..4].copy_from_slice(&value.to_le_bytes());
        let mut obj = parse(&bytes).unwrap();
        obj.sections[g].data = &words;
        assert!(select(&[parse(&bytes).unwrap(), obj]).is_err(), "word {word} value {value}");
    }
}

#[test]
fn associations_must_be_valid_before_selection_and_after_placement() {
    let bytes = assemble("as", GROUP);
    let other = assemble("as", &GROUP.replace("key", "other"));
    let obj = parse(&bytes).unwrap();
    let meta = index(&obj, b".rodata.meta");
    let code = index(&obj, b".text.handler");
    for link in [0, index(&obj, b".data.ptr"), meta, obj.sections.len()] {
        let mut malformed = parse(&bytes).unwrap();
        malformed.sections[meta].link = link;
        assert!(select(&[malformed]).is_err());
    }
    let selection = select(&[obj, parse(&other).unwrap(), parse(&bytes).unwrap()]).unwrap();
    // Two live ordered sections with distinct owners. A third, otherwise
    // identical, set of locations would resurrect a discarded group.
    let mut image = parse(&bytes).unwrap();
    image.sections = vec![image.sections[0], image.sections[code], image.sections[meta]];
    image.sections[1].name = b".text";
    image.sections[1].flags = 6;
    image.sections[2].name = b".rodata";
    image.sections[2].link = 1;
    let location = |(file, idx): (usize, usize)| match idx {
        i if i == code => Some((1, 0x1000 + file as u64)),
        i if i == meta => Some((2, 0x2000 + 8 * file as u64)),
        _ => None,
    };
    let live = |id: (usize, usize)| location(id).filter(|_| id.0 < 2);
    selection.check_output(&image, live).unwrap();
    assert!(selection.check_output(&image, location).is_err());
    assert!(selection.check_output(&image, |id| live(id).filter(|_| id.1 != meta)).is_err());
    assert!(selection.check_output(&image, |id| live(id).filter(|_| id.1 != code)).is_err());
    assert!(
        selection
            .check_output(&image, |id| match id {
                (file @ 0..=1, idx) if idx == meta => live((1 - file, idx)),
                _ => live(id),
            })
            .is_err()
    );
    image.sections[2].link = 2;
    assert!(selection.check_output(&image, live).is_err());
}

#[test]
fn unnamed_section_signatures_distinguish_different_comdats() {
    // GCC's libstdc++ uses the section itself as a SystemTap base signature.
    let source = r#"
.section .stapsdt.base,"aG",@progbits,.stapsdt.base,comdat
.weak _.stapsdt.base
.hidden _.stapsdt.base
_.stapsdt.base: .byte 0
"#;
    let bytes = assemble("as", source);
    let other = assemble("as", &source.replace(".stapsdt.base", ".rodata.other"));
    let obj = parse(&bytes).unwrap();
    let base = index(&obj, b".stapsdt.base");
    let sig = obj.sections[index(&obj, b".group")].info;
    assert_eq!(obj.symbols[sig].kind, elf::STT_SECTION);
    assert_eq!(bald_validate_groups::signatures(&obj).unwrap()[base], Some(b".stapsdt.base".as_slice()));
    let result = select(&[obj, parse(&other).unwrap(), parse(&bytes).unwrap()]).unwrap();
    assert_eq!(result.discarded, BTreeSet::from([(2, base)]));
    let mut bad = parse(&bytes).unwrap();
    bad.symbols[sig].value = 1;
    assert!(select(&[bad]).is_err());
}
