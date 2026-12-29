use bald_pe_msvc_ltcg::reuse::Inlinees;
const INLINEES: u16 = 0x1168;
const CALLERS: u16 = 0x115b;
const SYMBOLS: &[u8] = b".debug$S";
fn put(data: &mut [u8], at: usize, n: u32) {
    data[at..at + 4].copy_from_slice(&n.to_le_bytes());
}
fn object(tag: u16, name: u8) -> Vec<u8> {
    let mut obj = vec![0; 128];
    obj[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
    obj[20..28].copy_from_slice(SYMBOLS);
    put(&mut obj, 36, 68);
    put(&mut obj, 40, 60);
    put(&mut obj, 60, 4);
    put(&mut obj, 64, 0xf1);
    put(&mut obj, 68, 56);
    obj[72..76].copy_from_slice(&[42, 0, 0x47, 0x11]);
    obj[111] = name;
    obj[116..118].copy_from_slice(&10u16.to_le_bytes());
    obj[118..120].copy_from_slice(&tag.to_le_bytes());
    put(&mut obj, 120, 1);
    put(&mut obj, 124, 0x80000003);
    obj
}

#[test]
fn rebase_only_previously_tagged_procedures() {
    let mut previous = object(INLINEES, b'f');
    let map = Inlinees::prepare(&mut previous).unwrap();
    assert_eq!(previous, object(CALLERS, b'f'));
    let mut output = previous.clone();
    put(&mut output, 124, 0x80100006);
    map.restore(&mut output).unwrap();
    let mut expected = object(INLINEES, b'f');
    put(&mut expected, 124, 0x80100006);
    assert_eq!(output, expected);
    let map = Inlinees::prepare(&mut expected).unwrap();
    let mut new = object(CALLERS, b'g');
    map.restore(&mut new).unwrap();
    assert_eq!(new, object(CALLERS, b'g'));
    Inlinees::prepare(&mut new).unwrap().restore(&mut new).unwrap();
    assert_eq!(new, object(CALLERS, b'g'));
    assert!(Inlinees::prepare(&mut previous[..125]).is_none());
}

#[test]
fn real_callers_and_inlinees_can_coexist_but_ambiguous_sites_miss() {
    let pair = |other| {
        let mut bytes = object(INLINEES, b'f');
        bytes.extend_from_slice(&object(CALLERS, other)[72..]);
        put(&mut bytes, 36, 124);
        put(&mut bytes, 68, 112);
        bytes
    };
    let original = pair(b'g');
    let mut staged = original.clone();
    let map = Inlinees::prepare(&mut staged).unwrap();
    assert_eq!(&staged[118..120], &CALLERS.to_le_bytes());
    map.restore(&mut staged).unwrap();
    assert_eq!(staged, original);
    let mut ambiguous = pair(b'f');
    assert!(Inlinees::prepare(&mut ambiguous).is_none());
    assert_eq!(ambiguous, pair(b'f'));
}
