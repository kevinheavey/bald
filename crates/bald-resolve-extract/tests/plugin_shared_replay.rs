mod lto;
use bald_binary_read::endian::{ByteOrder, Le};
mod script_opening_fixture;
use bald_dynamic::SharedObject;
use bald_input_materialize::materialize_raw;
use bald_input_storage::LinkStorage;
use bald_input_types::{LazySym, LtoUnit, RawInput};
use bald_lto_abi::IrFacts;
use bald_resolve_extract::select_live_pipelined_globs;
use bald_resolve_extract_types::{LtoObjects, Roots};

#[test]
fn relocated_ir_shared_history_still_obeys_archive_order_and_surviving_codegen_demand() {
    for archive in [0, 1, 2] {
        for referenced in [false, true] {
            for settled in [false, true] {
                let storage = LinkStorage::new();
                let generated = usize::from(archive == 0);
                let provider = if archive == 2 { 1 } else { 2 };
                let definition = [LazySym::StrongDef(b"target")];
                let reference = [LazySym::StrongUndef(b"target")];
                let symbols = if referenced { &reference[..] } else { &[] };
                let mut images = [script_opening_fixture::image(symbols), script_opening_fixture::image(&definition)];
                // A function is a real archive provider, but cannot upgrade COMMON storage.
                let symtab =
                    u64::from_le_bytes(images[1][64 + 3 * 64 + 24..64 + 3 * 64 + 32].try_into().unwrap()) as usize;
                images[1][symtab + 24 + 4] = 0x12;
                let units: Vec<_> = images
                    .iter()
                    .enumerate()
                    .map(|(index, data)| {
                        let at = if index == 0 { generated } else { archive };
                        let rank = at as u32 * 2 + 2;
                        if index == 0 {
                            LtoUnit { read_until: rank, ..lto::unit("generated.o", data, symbols, &[], rank) }
                        } else {
                            LtoUnit {
                                read_until: if archive > generated { u32::MAX } else { rank },
                                ..lto::unit("lib.a(member.o)", data, &definition, &[], rank)
                            }
                        }
                    })
                    .collect();
                let mut shared = script_opening_fixture::image(&definition);
                Le::put_at(&mut shared, 16, 3u16);
                Le::put_at(&mut shared, 64 + 3 * 64 + 4, 11u32);
                let mut dso = bald_test_support_par::par(|par| {
                    SharedObject::parse(par, &storage, "lib.so".into(), "lib.so", &shared, false)
                })
                .unwrap();
                dso.rank = provider as u32 * 2 + 2;
                let mut raw = vec![RawInput::Lto(&units[0]), RawInput::Lto(&units[1])];
                raw.insert(provider, RawInput::Dso(Box::new(dso)));
                if archive == 0 {
                    raw.swap(0, 1);
                }
                let native = bald_test_support_par::par(|par| materialize_raw(par, &storage, raw, false)).unwrap();
                if archive > generated {
                    let bald_input_types::LoadedFile::Lazy(member) = &native[archive] else {
                        panic!("archive expected")
                    };
                    member.read_until.store(u32::MAX, std::sync::atomic::Ordering::Relaxed);
                }
                let history = IrFacts {
                    shared_definitions: vec![b"target".to_vec()],
                    replayed_shared: if settled { vec![] } else { vec![(b"target".to_vec(), "lib.so".into())] },
                    ..Default::default()
                };
                let references = ["target".into()];
                let roots = Roots {
                    lto: LtoObjects {
                        ir: Some(&history),
                        start: generated,
                        count: 1,
                        references: &references,
                        library_rescan: Some(3),
                        ..Default::default()
                    },
                    ..Default::default()
                };
                let selected = bald_test_support_par::par(|par| {
                    select_live_pipelined_globs(par, &storage, &native, roots, None, None, None, None)
                })
                .unwrap();
                assert_eq!(
                    selected.live[archive],
                    referenced && !settled && archive == 1,
                    "archive={archive} generated={generated} provider={provider} referenced={referenced} settled={settled}"
                );
            }
        }
    }
}
