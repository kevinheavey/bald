use bald_input_types::GlobalId;
use bald_layout_types::ImportKind;
use bald_reloc_scan_loop::demands::Demands;

#[test]
fn import_filter_keeps_every_global_kind_pair_distinct() {
    let kinds = [
        ImportKind::WeakCodeZero,
        ImportKind::Direct,
        ImportKind::Got,
        ImportKind::Tls,
        ImportKind::PltCall,
        ImportKind::AbsRef,
        ImportKind::Size,
        ImportKind::TextWord,
        ImportKind::NotextDirect,
        ImportKind::PltAddress,
    ];
    let mut demands = Demands::new();
    demands.filter_imports();
    let mut expected = Vec::new();
    for index in 0..4 {
        for kind in kinds {
            let global = GlobalId::from_usize_unchecked(index);
            expected.push((global, kind));
            demands.import(global, kind);
            demands.import(global, kind);
        }
    }
    assert!(demands.imports == expected, "kind bits must not alias another global or kind");
}

#[test]
fn slots_keep_entry_order_and_bind_only_the_requested_imports() {
    use bald_got_types::{GotEntry, GotTarget};
    let id = GlobalId::from_u32(7);
    let target = GotTarget::Global(id);
    let entries = [
        GotEntry::Addr(target),
        GotEntry::AuthAddr(target),
        GotEntry::TpOff(target),
        GotEntry::NegTpOff(target),
        GotEntry::TlsIndex(target),
        GotEntry::TlsDesc(target),
        GotEntry::AuthTlsDesc(target),
    ];
    let mut demands = Demands::new();
    for entry in entries {
        demands.slot(entry, None);
        demands.slot(entry, Some(id));
    }
    assert!(demands.got.iter().copied().eq(entries.into_iter().flat_map(|entry| [entry; 2])));
    assert_eq!(demands.imports.len(), entries.len());
    assert!(demands.imports[..2] == [(id, ImportKind::Got); 2]);
    assert!(demands.imports[2..] == [(id, ImportKind::Tls); 5]);
}
