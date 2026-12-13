use bald_binary_read::endian::{ByteOrder, Le};
use bald_pdb_dbi::{DbiExtra, DbiModule, dbi_stream};
use std::collections::BTreeMap;

fn put16(out: &mut [u8], at: usize, value: u16) {
    Le::put_at::<u16>(out, at, value);
}
fn put32(out: &mut [u8], at: usize, value: u32) {
    Le::put_at::<u32>(out, at, value);
}

fn expected(machine: u16, modules: &[DbiModule<'_>], extra: &DbiExtra<'_>) -> Vec<u8> {
    let mut module_bytes = Vec::new();
    let mut counts = Vec::new();
    let mut offsets = Vec::new();
    let mut names = Vec::new();
    let mut seen = BTreeMap::new();
    for module in modules {
        let length = 64 + module.module_name.len() + module.obj_name.len() + 2;
        let mut record = vec![0; length.next_multiple_of(4)];
        if let Some(first) = module.first {
            record[4..32].copy_from_slice(&first);
        }
        put16(&mut record, 34, module.stream.as_ref().map_or(u16::MAX, |s| s.index.get()));
        put32(&mut record, 36, module.stream.as_ref().map_or(0, |s| s.symbols_size));
        put32(&mut record, 44, module.stream.as_ref().map_or(0, |s| s.c13_size));
        put16(&mut record, 48, module.sources.len() as u16);
        put32(&mut record, 60, module.ec_name);
        let end = 64 + module.module_name.len();
        record[64..end].copy_from_slice(module.module_name.as_bytes());
        record[end + 1..length - 1].copy_from_slice(module.obj_name.as_bytes());
        module_bytes.extend(record);
        counts.push(module.sources.len() as u16);
        for source in module.sources {
            let offset = *seen.entry(source.as_str()).or_insert_with(|| {
                let offset = names.len() as u32;
                names.extend_from_slice(source.as_bytes());
                names.push(0);
                offset
            });
            offsets.extend_from_slice(&offset.to_le_bytes());
        }
    }
    let mut files = Vec::new();
    files.extend_from_slice(&(modules.len() as u16).to_le_bytes());
    files.extend_from_slice(&(seen.len().min(u16::MAX as usize) as u16).to_le_bytes());
    for index in 0..modules.len() {
        files.extend_from_slice(&(index as u16).to_le_bytes());
    }
    for count in counts {
        files.extend_from_slice(&count.to_le_bytes());
    }
    files.extend(offsets);
    files.extend(names);
    files.resize(files.len().next_multiple_of(4), 0);
    let ec = extra
        .linker_pdb
        .map(bald_pdb_linker::ec_names)
        .unwrap_or_else(|| vec![0xfe, 0xef, 0xfe, 0xef, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    let mut output = vec![0; 64];
    for (at, value) in [
        (0, u32::MAX),
        (4, 19990903),
        (8, 1),
        (24, module_bytes.len() as u32),
        (28, extra.section_contributions.len() as u32),
        (32, extra.section_map.len() as u32),
        (36, files.len() as u32),
        (48, 22),
        (52, ec.len() as u32),
    ] {
        put32(&mut output, at, value);
    }
    for (at, value) in [
        (12, extra.indexes.globals()),
        (14, 0x8e0b),
        (16, extra.indexes.globals() + 1),
        (20, extra.indexes.globals() + 2),
        (58, machine),
    ] {
        put16(&mut output, at, value);
    }
    output.extend(module_bytes);
    output.extend_from_slice(extra.section_contributions);
    output.extend_from_slice(extra.section_map);
    output.extend(files);
    output.extend(ec);
    for index in 0..11 {
        let value = match index {
            0 => extra.old_fpo.unwrap_or(u16::MAX),
            5 if !extra.section_map.is_empty() => extra.indexes.globals() + 3,
            9 => extra.new_fpo.unwrap_or(u16::MAX),
            _ => u16::MAX,
        };
        output.extend_from_slice(&value.to_le_bytes());
    }
    output
}

#[test]
fn full_dbi_stream_preserves_module_alignment_headers_and_substreams() {
    for count in [0, 1, 2, 17, 1024] {
        for padding in 0..4 {
            let names: Vec<_> = (0..count)
                .map(|i| (format!("模块{i}{}", "m".repeat(padding)), format!("obj{}.o", "o".repeat(i % 4))))
                .collect();
            let sources: Vec<_> = (0..count)
                .map(|i| {
                    if i % 3 == 0 {
                        vec![]
                    } else {
                        vec!["same.h".to_owned(), format!("unit{i}.cpp"), "same.h".to_owned(), String::new()]
                    }
                })
                .collect();
            let mut modules: Vec<_> = names
                .iter()
                .zip(&sources)
                .enumerate()
                .map(|(i, ((m, o), s))| DbiModule {
                    module_name: m,
                    obj_name: o,
                    sources: s,
                    stream: (i % 2 == 0).then_some(bald_pdb_dbi::ModuleStream {
                        index: bald_pdb_dbi::ModuleStreamIndex::new(i as u16).unwrap(),
                        symbols_size: i as u32 * 17,
                        c13_size: i as u32 * 19,
                    }),
                    first: (i % 2 == 0).then_some([i as u8; 28]),
                    ec_name: (i % 2) as u32,
                })
                .collect();
            let extra = DbiExtra {
                indexes: bald_pdb_dbi::IndexStreams::new(4).unwrap(),
                section_contributions: &[0x3c; 28],
                section_map: if padding % 2 == 0 { &[] } else { &[0x5a; 24] },
                linker_pdb: if padding % 2 == 0 { None } else { Some("目录/out.pdb") },
                new_fpo: Some(17),
                old_fpo: None,
            };
            for machine in [0x14c, 0x8664] {
                assert_eq!(
                    bald_test_support_par::par(|par| dbi_stream(par, machine, &modules, &extra)).unwrap(),
                    expected(machine, &modules, &extra),
                    "count={count} padding={padding}"
                );
            }
            // Stripping keeps every record boundary, name and contribution.
            let stripped = bald_pdb_dbi::stripped_dbi_stream(0x8664, &modules, &extra).unwrap();
            for module in &mut modules {
                module.stream = None;
                module.sources = &[];
                module.ec_name = 0;
            }
            let public = expected(0x8664, &modules, &extra);
            let size = Le::get_at::<u32>(&public, 24);
            assert_eq!(Le::get_at::<u32>(&stripped, 24), size);
            let end = 64 + size as usize;
            assert_eq!(&stripped[64..end], &public[64..end]);
        }
    }
}

#[test]
fn source_names_preserve_first_offsets_and_saturate_the_unique_count() {
    let names: Vec<_> = (0..65_537)
        .map(|i| match i {
            0 => String::new(),
            1 => "目录/".repeat(100),
            _ => format!("src/unit{i:08}.cpp"),
        })
        .collect();
    let sources: Vec<_> = names
        .chunks(32_768)
        .map(|part| {
            let mut part = part.to_vec();
            part.extend([names[1].clone(), names[0].clone(), names[1].clone()]);
            part
        })
        .collect();
    let modules: Vec<_> = sources
        .iter()
        .map(|sources| DbiModule { module_name: "m", obj_name: "o", stream: None, sources, first: None, ec_name: 0 })
        .collect();
    let extra = DbiExtra {
        indexes: bald_pdb_dbi::IndexStreams::new(4).unwrap(),
        section_contributions: &[],
        section_map: &[],
        linker_pdb: None,
        new_fpo: None,
        old_fpo: None,
    };
    let actual = bald_test_support_par::par(|par| dbi_stream(par, 0x8664, &modules, &extra)).unwrap();
    assert_eq!(actual, expected(0x8664, &modules, &extra));
    let modules_size = Le::get_at::<u32>(&actual, 24) as usize;
    assert_eq!(&actual[64 + modules_size + 2..64 + modules_size + 4], &[0xff, 0xff]);
}
