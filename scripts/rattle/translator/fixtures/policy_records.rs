//! Layout-sensitive records must retain source-level derive order.
use bald_pe_export_request::{ExportNumbering, ExportRequest};
use bald_pe_write_types::{ExportRenames, ExportTarget};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::num::NonZeroU16;

fn fingerprint(value: &ExportRequest) -> u64 {
    let mut state = DefaultHasher::new();
    value.hash(&mut state);
    state.finish()
}

fn main() {
    for i in 0..4 {
        for b in 0u8..=255 {
            let raw = [b, b'"', b'\\', 255 - b, 0];
            let target = if i & 1 == 0 { ExportTarget::Local(raw.into()) } else { ExportTarget::Forwarder(raw.into()) };
            let ordinal = if i >= 2 { NonZeroU16::new(1 + u16::from(b)) } else { None };
            let numbering = ExportNumbering::gnu(ordinal, i & 1 != 0);
            let mut record = ExportRequest::new(raw.into(), target, numbering);
            record.private = b & 1 != 0;
            record.data = b & 2 != 0;
            record.constant = b & 4 != 0;
            if b & 8 == 0 {
                record.renames = Some(Box::new(ExportRenames {
                    killed: true,
                    export_as: Some(raw.into()),
                    import_name: None,
                    mangled_from: Some(b"entry"[..].into()),
                    unprefixed: false,
                }));
            }
            let mut copy = record.clone();
            assert_eq!(record, copy);
            assert_ne!(record.name.as_ptr(), copy.name.as_ptr());
            if let (Some(a), Some(b)) = (&record.renames, &copy.renames) {
                assert!(!std::ptr::eq(&**a, &**b));
                assert_ne!(a.export_as.as_ref().unwrap().as_ptr(), b.export_as.as_ref().unwrap().as_ptr());
            }
            let h = fingerprint(&record);
            assert_eq!(h, fingerprint(&copy));
            copy.data = !copy.data;
            assert_ne!(record, copy);
            let shown = if b & 16 == 0 { format!("{record:?}") } else { format!("{record:#?}") };
            println!("{i} {b} {h} {} {shown:?}", fingerprint(&copy));
        }
    }
}
