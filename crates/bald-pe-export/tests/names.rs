use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_export::{Entry, plan, write};
use rustc_hash::FxHashMap;
fn entry(name: &str, ordinal: u16) -> Entry {
    Entry { name: name.into(), target: None, ordinal, noname: false, forwarder: None }
}
#[test]
fn nul_in_export_name() {
    let mut e = entry("foo", 1);
    e.name = "foo\0bar".into();
    assert!(plan(&[e], "valid.dll").is_err());
}
#[test]
fn empty_export_name() {
    let mut e = entry("foo", 1);
    e.name.clear();
    assert!(plan(&[e], "valid.dll").is_err());
}
#[test]
fn nul_in_ordinal_only_target() {
    let mut e = entry("foo", 1);
    e.noname = true;
    e.name = "foo\0bar".into();
    assert!(plan(&[e], "valid.dll").is_err());
}
#[test]
fn nul_in_forwarder() {
    let mut e = entry("foo", 1);
    e.forwarder = Some("other.foo\0bar".into());
    assert!(plan(&[e], "valid.dll").is_err());
}
#[test]
fn empty_forwarder() {
    let mut e = entry("foo", 1);
    e.forwarder = Some(String::new().into());
    assert!(plan(&[e], "valid.dll").is_err());
}

#[test]
fn nul_in_dll_name() {
    assert!(plan(&[], "x.dll\0y.dll").is_err());
}
#[test]
fn empty_dll_name() {
    assert!(plan(&[], "").is_err());
}
#[test]
fn duplicate_export_names() {
    assert!(plan(&[entry("foo", 1), entry("foo", 2)], "x.dll").is_err());
}
#[test]
fn empty_exports_have_no_phantom_function() {
    let edata = plan(&[], "x.dll").unwrap();
    let bytes = write(&edata, 0x1000, &FxHashMap::default()).unwrap();
    assert_eq!(Le::get_at::<u32>(&bytes, 20), 0);
    assert_eq!(Le::get_at::<u32>(&bytes, 24), 0);
}
#[test]
fn ordinal_only_exports_can_share_a_target() {
    let mut a = entry("foo", 1);
    a.noname = true;
    let mut b = entry("foo", 2);
    b.noname = true;
    assert!(plan(&[a, b], "x.dll").is_ok());
}

#[test]
fn rekey_changes_every_local_export_with_a_key() {
    let mut exports: Vec<_> = (1..=60_000u16).map(|ordinal| entry(&format!("f{ordinal}"), ordinal)).collect();
    exports[2].forwarder = Some("other.f3".into());
    let mut edata = plan(&exports, "x.dll").unwrap();
    let keys: FxHashMap<Vec<u8>, u64> = (2..=60_000u64).map(|at| (format!("f{at}").into_bytes(), at)).collect();
    edata.rekey(|name| keys.get(name).map(|at| format!("key{at}").into_bytes().into()));
    let mut addresses: FxHashMap<bstr::BString, u64> =
        keys.values().map(|&at| (format!("key{at}").into(), 0x10_0000 + at)).collect();
    addresses.insert("f1".into(), 0x10_0001);
    let bytes = write(&edata, 0x1000, &addresses).unwrap();
    for at in [1u16, 2, 4, 60_000] {
        let cell = edata.cell_offset(at).unwrap() as usize;
        assert_eq!(bytes[cell..cell + 4], (0x10_0000 + u32::from(at)).to_le_bytes());
    }
}
