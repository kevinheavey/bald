//! Procedure references found through the globals hash.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::u32_at;
use bald_pdb_globals::globals::{GlobalsHash, patch_procedure_references};
use bald_pdb_index::index::{Entry, MAX_RECORD_NAME, hash_stream, named_record_size, procedure_patches, record_name};

fn procref(name: &str, module: u16) -> Vec<u8> {
    let size = named_record_size(name.as_bytes());
    let mut record = vec![0; size];
    Le::put_at(&mut record, 0, (size - 2) as u16);
    Le::put_at::<u16>(&mut record, 2, 0x1125u16);
    Le::put_at::<u16>(&mut record, 12, module);
    record[14..14 + name.len()].copy_from_slice(name.as_bytes());
    record
}

/// A module stream of one procedure named `name`, behind a record no
/// global names when `moved`, which moves the procedure.
fn module(name: &[u8], moved: bool) -> Vec<u8> {
    let record = |kind: u16, prefix: usize, name: &[u8]| {
        let size = (4 + prefix + name.len() + usize::from(!name.is_empty())).next_multiple_of(4);
        let mut record = vec![0; size];
        Le::put_at(&mut record, 0, (size - 2) as u16);
        Le::put_at::<u16>(&mut record, 2, kind);
        record[4 + prefix..4 + prefix + name.len()].copy_from_slice(name);
        record
    };
    let filler = if moved { record(0x1101, 4, b"object") } else { Vec::new() };
    [4u32.to_le_bytes().as_slice(), &filler, &record(0x1110, 35, name), &record(0x0006, 0, b"")].concat()
}

/// Procedure references are found by name in the hash, each module's
/// patched or, when one does not match, left as it was.
#[test]
fn procedure_references_patch_by_name_or_stay() {
    let long = "p".repeat(MAX_RECORD_NAME + 100);
    let (old_a, new_a) = (module(long.as_bytes(), false), module(long.as_bytes(), true));
    let (old_b, new_b) = (module(b"b", false), module(b"b", true));
    let size = |s: &[u8]| s.len() as u32;
    let patches = [
        (0, procedure_patches(&old_a, size(&old_a), &new_a, size(&new_a)).unwrap()),
        (1, procedure_patches(&old_b, size(&old_b), &new_b, size(&new_b)).unwrap()),
    ];
    // S_PROCREF holds a long name cut short; module 1's reference names
    // another procedure, so module 1 stays as it was.
    let cut = String::from_utf8(record_name(long.as_bytes()).to_vec()).unwrap();
    let (first, second) = (procref(&cut, 1), procref("c", 2));
    let mut global = [first.as_slice(), &second].concat();
    // Both reference their module's procedure at offset 4.
    Le::put_at::<u32>(&mut global, 8, 4);
    Le::put_at::<u32>(&mut global, first.len() + 8, 4);
    let entries = [Entry { name: long.as_bytes(), offset: 0 }, Entry { name: b"c", offset: first.len() as u32 }];
    let hash = GlobalsHash::parse(&bald_test_support_par::par(|par| hash_stream(par, &entries)).unwrap()).unwrap();
    assert_eq!(
        bald_test_support_par::par(|par| patch_procedure_references(par, &mut global, &patches, &hash)),
        [true, false]
    );
    let moved = 4 + module(b"", true).len() as u32 - module(b"", false).len() as u32;
    assert_eq!(u32_at(&global, 8).unwrap(), moved);
    assert_eq!(u32_at(&global, first.len() + 8).unwrap(), 4);
}

#[test]
fn procedure_sizes_can_grow_and_shrink_inside_identical_padded_buffers() {
    let (mut small, mut large) = (module(b"hook", false), module(b"hook", true));
    let (a, b) = (small.len() as u32, large.len() as u32);
    small.resize(128, 0xff);
    large.resize(128, 0xff);
    assert!(procedure_patches(&small, a, &large, b).is_ok());
    assert!(procedure_patches(&large, b, &small, a).is_ok());
    assert!(procedure_patches(&small, b, &large, a).is_err());
}
