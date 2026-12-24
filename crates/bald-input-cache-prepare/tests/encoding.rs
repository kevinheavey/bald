use bald_input_cache_fingerprint::{PatchBlobInputs, PatchBlobPlan};
use bald_input_cache_prepare::{OutputGeometry, Prepared, fresh};
use bald_input_cache_records::Record;
use bald_input_cache_types::{SectionCopyRecord, SymbolSlot};
use bald_input_fingerprint::fingerprint_for_cache;
use bald_input_types::{DynamicSymbolId, SymbolId, SymbolTableId};
use std::process::Command;

fn object(relocations: usize, sized: bool) -> Vec<u8> {
    assemble(relocations, sized, false)
}

fn assemble(relocations: usize, sized: bool, progbits_eh_frame: bool) -> Vec<u8> {
    let directory = tempfile::tempdir().unwrap();
    let size = if sized { ".quad entry@SIZE\n" } else { "" };
    std::fs::write(
        directory.path().join("input.s"),
        format!(
            ".text\n.globl entry\nentry: .cfi_startproc\nret\n.cfi_endproc\n.data\n.rept {relocations}\n.quad entry\n.endr\n{size}.fill 4096,1,42\n.section .note.GNU-stack,\"\",@progbits\n"
        ),
    )
    .unwrap();
    let output = Command::new("clang")
        .current_dir(directory.path())
        .args(["-target", "x86_64-linux-gnu", "-c", "input.s", "-o", "input.o"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    if progbits_eh_frame {
        // GNU as marks .eh_frame SHT_PROGBITS (1). Exercise that encoding on every host.
        let output = Command::new("llvm-objcopy")
            .current_dir(directory.path())
            .args(["--set-section-type=.eh_frame=1", "input.o"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    }
    std::fs::read(directory.path().join("input.o")).unwrap()
}

fn record(data: &[u8]) -> Record<'_> {
    Record {
        path: "input.o",
        size: data.len() as u64,
        mtime_ns: 1,
        stamp: 2,
        nsyms: 0,
        first_global: 0,
        strtab_len: 0,
        symtab_hash: 0,
        meta: &[],
        sig: &[],
        seclens: &[],
        gcpre: None,
        mergescan: Vec::new(),
        data,
        jobs: Vec::new(),
        opaque: Box::default(),
        deletions: Vec::new(),
        sym_slots: Vec::new(),
        fde_slots: Vec::new(),
        dynsym_slots: Vec::new(),
    }
}

#[test]
fn direct_encoding_matches_the_existing_wire_bytes_and_bounds_memory() {
    for relocations in [0, 513] {
        let data = object(relocations, false);
        let mut record = record(&data);
        let input = fingerprint_for_cache(&data, true, &|_| false, &[]).unwrap();
        let (section, body) =
            input.secs.iter().enumerate().find(|(_, section)| section.eligible && section.body.len >= 4096).unwrap();
        record.jobs.push(SectionCopyRecord::new(
            bald_input_types::SectionId::from_usize_unchecked(section),
            0x1000,
            body.body.len as u64,
        ));
        record.sym_slots.push(SymbolSlot::new(SymbolId::from_u32(1), SymbolTableId::from_u32(9)));
        for incremental in [false, true] {
            for has_dynsym in [false, true] {
                record.dynsym_slots = if has_dynsym {
                    vec![SymbolSlot::new(SymbolId::from_u32(1), DynamicSymbolId::from_u32(4))]
                } else {
                    Vec::new()
                };
                let geometry =
                    OutputGeometry { incremental, slots: true, symtab_off: 123, dynsym_off: has_dynsym.then_some(456) };
                let fingerprint = fingerprint_for_cache(
                    &data,
                    incremental,
                    &|i| record.jobs.iter().any(|job| job.section.index() == i),
                    &[],
                )
                .unwrap();
                let plan = PatchBlobPlan::new(PatchBlobInputs {
                    fingerprint: &fingerprint,
                    jobs: &record.jobs,
                    deletions: &record.deletions,
                    symtab_slots: &record.sym_slots,
                    dynsym_slots: &record.dynsym_slots,
                    fde_slots: &record.fde_slots,
                    incremental,
                    data: &data,
                    has_dynsym,
                    symtab_off: geometry.symtab_off,
                    dynsym_off: geometry.dynsym_off.unwrap_or(0),
                    opaque: false,
                })
                .unwrap();
                let mut expected = vec![0; plan.encoded_len()];
                plan.encode_into(&mut expected).unwrap();
                for immutable in [false, true] {
                    let (prepared, sized) = fresh(&record, &data, geometry, immutable).unwrap();
                    let prepared = prepared.unwrap();
                    assert!(!sized);
                    assert_eq!(
                        matches!(prepared, Prepared::Deferred { .. }),
                        immutable && incremental && relocations == 513
                    );
                    let mut actual = vec![0; prepared.encoded_len()];
                    prepared.encode_into(&record, geometry, &mut actual).unwrap();
                    assert_eq!(actual, expected);
                    assert!(prepared.encode_into(&record, geometry, &mut actual[..1]).is_none());
                }
            }
        }
    }
}

#[test]
fn borrowed_inputs_encode_eagerly_and_keep_symbol_size_dependencies() {
    let data = object(513, true);
    let record = record(&data);
    let geometry = OutputGeometry { incremental: true, slots: true, symtab_off: 123, dynsym_off: None };
    for immutable in [false, true] {
        let (prepared, sized) = fresh(&record, &data, geometry, immutable).unwrap();
        assert!(sized);
        assert_eq!(matches!(prepared.unwrap(), Prepared::Deferred { .. }), immutable);
    }
    let (prepared, sized) = fresh(&record, b"not an ELF object", geometry, true).unwrap();
    assert!(prepared.is_none());
    assert!(sized);
}

/// An unchanged object's blob, carried to another link's placement, is
/// the blob that link encodes for it.
#[test]
fn a_blob_moved_to_another_placement_is_that_placements_encoding() {
    use bald_input_cache_fingerprint::geometry::{Placement, write_placement};
    let replace_placement = |old: &[u8], placement: &Placement<'_>| {
        let mut blob = vec![0; old.len()];
        write_placement(old, placement, &mut blob).map(|()| blob)
    };
    use bald_input_cache_types::FdeOutputSlot;
    let encode = |record: &Record<'_>, data: &[u8], geometry: OutputGeometry| {
        let prepared = fresh(record, data, geometry, false).unwrap().0.unwrap();
        let mut bytes = vec![0; prepared.encoded_len()];
        prepared.encode_into(record, geometry, &mut bytes).unwrap();
        bytes
    };
    fn placement<'a>(record: &'a Record<'_>, geometry: OutputGeometry) -> Placement<'a> {
        Placement {
            jobs: &record.jobs,
            symtab_slots: &record.sym_slots,
            dynsym_slots: &record.dynsym_slots,
            fde_slots: &record.fde_slots,
            has_dynsym: geometry.dynsym_off.is_some(),
            symtab_off: geometry.symtab_off,
            dynsym_off: geometry.dynsym_off.unwrap_or(0),
        }
    }
    for (relocations, sized, progbits_eh_frame) in [(0, false, false), (513, false, true), (513, true, false)] {
        let data = assemble(relocations, sized, progbits_eh_frame);
        let fingerprint = fingerprint_for_cache(&data, true, &|_| false, &[]).unwrap();
        let (section, body) = fingerprint
            .secs
            .iter()
            .enumerate()
            .find(|(_, section)| section.eligible && section.body.len >= 4096)
            .unwrap();
        let section = bald_input_types::SectionId::from_usize_unchecked(section);
        // The unwind entry of `entry`, where the fingerprint reads one.
        assert_eq!(fingerprint.eh.is_some(), progbits_eh_frame);
        let fde = fingerprint.eh.as_ref().and_then(|eh| eh.fdes.first()).map_or(0, |fde| fde.in_off);
        for has_dynsym in [false, true] {
            let mut before = record(&data);
            before.jobs.push(SectionCopyRecord::new(section, 0x1000, body.body.len as u64));
            before.sym_slots.push(SymbolSlot::new(SymbolId::from_u32(1), SymbolTableId::from_u32(9)));
            before.fde_slots.push(FdeOutputSlot::new(fde, bald_address_domains::FileOffset::new(0x5000)));
            let mut after = record(&data);
            after.sym_slots.push(SymbolSlot::new(SymbolId::from_u32(1), SymbolTableId::from_u32(77)));
            if has_dynsym {
                before.dynsym_slots.push(SymbolSlot::new(SymbolId::from_u32(1), DynamicSymbolId::from_u32(4)));
                after.dynsym_slots.push(SymbolSlot::new(SymbolId::from_u32(1), DynamicSymbolId::from_u32(5)));
            }
            let was = OutputGeometry {
                incremental: true,
                slots: false,
                symtab_off: 123,
                dynsym_off: has_dynsym.then_some(456),
            };
            let now = OutputGeometry { symtab_off: 999, dynsym_off: has_dynsym.then_some(888), ..was };
            let old = encode(&before, &data, was);
            let slots = bald_input_cache_fingerprint::geometry::symtab_slots(&old).unwrap();
            assert_eq!(slots.collect::<Vec<_>>(), [(1, 9)]);
            // Moved, its unwind entry dropped; or its section dropped too.
            for offset in [0x8000, u64::MAX] {
                after.jobs = vec![SectionCopyRecord::new(section, offset, body.body.len as u64)];
                let expected = encode(&after, &data, now);
                assert_eq!(replace_placement(&old, &placement(&after, now)).as_deref(), Some(&expected[..]));
                // And back.
                let back = replace_placement(&expected, &placement(&before, was)).unwrap();
                assert_eq!(back, old);
            }
            // Another shape is no placement of this blob.
            let shorter = vec![SectionCopyRecord::new(section, 0x8000, body.body.len as u64 - 1)];
            let other = Record { jobs: shorter, ..record(&data) };
            assert!(
                replace_placement(&old, &Placement { symtab_slots: &after.sym_slots, ..placement(&other, now) })
                    .is_none()
            );
            assert!(replace_placement(&old, &Placement { jobs: &[], ..placement(&after, now) }).is_none());
            assert!(
                replace_placement(&old, &Placement { has_dynsym: !has_dynsym, ..placement(&after, now) }).is_none()
            );
            assert!(replace_placement(&old, &Placement { symtab_slots: &[], ..placement(&after, now) }).is_none());
            // Nor are a blob of sections a link took as opaque, a link
            // without `--incremental`'s, or a torn one.
            let mut opaque = record(&data);
            opaque.jobs.clone_from(&before.jobs);
            opaque.sym_slots.clone_from(&before.sym_slots);
            opaque.dynsym_slots.clone_from(&before.dynsym_slots);
            opaque.opaque = vec![section].into_boxed_slice();
            assert!(replace_placement(&encode(&opaque, &data, was), &placement(&after, now)).is_none());
            let full = OutputGeometry { incremental: false, ..was };
            assert!(replace_placement(&encode(&before, &data, full), &placement(&after, now)).is_none());
            assert!(replace_placement(&old[..old.len() / 2], &placement(&after, now)).is_none());
        }
    }
}
