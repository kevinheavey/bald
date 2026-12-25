use bald_elf_crel::CrelTable;
use bald_input_relocations::lazy::{LazyEncoding, LazyRelocations, ScratchRelocations};
use bald_input_storage::LinkStorage;
use bald_reloc_records::Relocations;
const TABLE: &[u8] = &[30, 7, 2, 4, 0x7c, 9, 0x7f, 0x8e, 1, 0x7d, 8];
fn fields(relas: Relocations<'_>) -> Vec<(u64, u32, u32, i64)> {
    relas.iter().map(|r| (r.r_offset, r.sym(), r.rtype(), r.r_addend)).collect()
}
#[test]
fn profile_lazy_rows_decode_their_records() {
    let storage = LinkStorage::new();
    let mut bytes = [0u8; 16];
    bytes[12] = 1;
    let table = LazyRelocations::new(&storage, 3, LazyEncoding::Profile(&bytes, std::num::NonZeroU32::new(2).unwrap()));
    assert_eq!(table.count(), 1);
    assert_eq!(table.scratch().unwrap().iter().next().unwrap().sym(), 1);
    assert_eq!(table.decoded().unwrap().iter().next().unwrap().sym(), 1);
}
#[test]
fn implicit_addend_stays_with_its_target() {
    let storage = LinkStorage::new();
    // R_386_32 at offset zero, symbol one.
    let bytes = [0, 0, 0, 0, 1, 1, 0, 0];
    let target = (-19i32).to_le_bytes();
    let wire = bald_reloc_wire::Wire::Rel32 { big: false };
    let lazy = LazyRelocations::new(
        &storage,
        7,
        LazyEncoding::Wire { bytes: &bytes, count: 1, wire, machine: bald_elf_types::EM_386, target: &target },
    );
    assert_eq!(lazy.target(), 7);
    assert_eq!(fields(lazy.scratch().unwrap().view()), [(0, 1, 1, -19)]);
    assert_eq!(fields(*lazy.decoded().unwrap()), [(0, 1, 1, -19)]);
    assert_eq!(lazy.target(), 7);
}

#[test]
fn scratch_and_retained_decodes_agree() {
    let storage = LinkStorage::new();
    let lazy = LazyRelocations::new(&storage, 3, LazyEncoding::Crel(CrelTable::parse(TABLE).unwrap()));
    let expected = [(0, 2, 4, -4), (4, 1, 4, -4), (72, 1, 1, 4)];
    // Scratch decoding leaves nothing retained, and repeats identically.
    assert_eq!(fields(lazy.scratch().unwrap().view()), expected);
    assert_eq!(fields(lazy.scratch().unwrap().view()), expected);
    let kept = lazy.decoded().unwrap();
    assert_eq!(fields(*kept), expected);
    assert!(std::ptr::eq(lazy.decoded().unwrap(), kept));
    assert!(matches!(
        lazy.scratch().unwrap(),
        ScratchRelocations::Kept(relas) if std::ptr::eq(relas, kept)
    ));
}
#[test]
fn malformed_tables_fail_on_use() {
    let storage = LinkStorage::new();
    let lazy = LazyRelocations::new(&storage, 3, LazyEncoding::Crel(CrelTable::parse(&[12, 7, 0x80]).unwrap()));
    assert!(lazy.scratch().is_err());
    assert!(lazy.decoded().is_err());
}

#[test]
fn concurrent_first_retained_users_publish_one_stable_arena_view() {
    let storage = LinkStorage::new();
    let lazy = LazyRelocations::new(&storage, 1, LazyEncoding::Crel(CrelTable::parse(TABLE).unwrap()));
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..8)
            .map(|_| {
                scope.spawn(|| {
                    let rows = lazy.decoded().unwrap();
                    assert_eq!(fields(*rows), [(0, 2, 4, -4), (4, 1, 4, -4), (72, 1, 1, 4)]);
                    std::ptr::from_ref(rows) as usize
                })
            })
            .collect();
        let addresses: Vec<_> = handles.into_iter().map(|handle| handle.join().unwrap()).collect();
        assert!(addresses.iter().all(|address| *address == addresses[0]));
    });
}
