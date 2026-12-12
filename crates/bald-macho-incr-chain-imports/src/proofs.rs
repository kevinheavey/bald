use super::{Identity, Record, encode_records, read_record};

fn record(name: &'static [u8]) -> Record<'static> {
    let ordinal = kani::any_where(|n| (-15..=65520).contains(n));
    Record { identity: Identity { name, ordinal, weak: kani::any(), addend: kani::any() }, name_offset: kani::any() }
}

fn check(bytes: &[u8], format: u32, at: usize, r: &Record<'_>) {
    let id = r.identity;
    assert_eq!(
        read_record(bytes, at, super::Format::parse(format).unwrap()).unwrap(),
        (id.ordinal, id.weak, r.name_offset, id.addend)
    );
    // Check the wire layout independently of the decoder, including the
    // reserved bits in a wide record.
    if format == 3 {
        let word = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        assert_eq!(
            word,
            (u64::from(r.name_offset) << 32) + (u64::from(id.weak) << 16) + id.ordinal.rem_euclid(65536) as u64
        );
        assert_eq!(i64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap()), id.addend);
    } else {
        let word = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        assert_eq!(word, (r.name_offset << 9) + (u32::from(id.weak) << 8) + id.ordinal.rem_euclid(256) as u32);
        if format == 2 {
            assert_eq!(i32::from_le_bytes(bytes[at + 4..at + 8].try_into().unwrap()) as i64, id.addend);
        }
    }
}

fn required(r: &Record<'_>) -> u32 {
    let id = r.identity;
    if id.ordinal > 240 || r.name_offset >= 1 << 23 || id.addend as i32 as i64 != id.addend {
        3
    } else if id.addend != 0 {
        2
    } else {
        1
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn all_formats_preserve_the_wire_fields() {
    let records = [record(b"a")];
    let format = super::record_format(&records, super::Format::Plain);
    let bytes = encode_records(&records, format);
    let format = format as u32;
    assert_eq!(format, required(&records[0]));
    assert_eq!(bytes.len(), 2 << format);
    check(&bytes, format, 0, &records[0]);
    kani::cover!(format == 1 && records[0].identity.ordinal == 240, "largest compact ordinal");
    kani::cover!(format == 2 && records[0].identity.addend == i64::from(i32::MIN), "minimum signed compact addend");
    kani::cover!(format == 3 && records[0].identity.ordinal == 65520, "last positive wide ordinal");
}

// The encoder receives the original rows followed by newly interned
// rows. Pointers still use the old indices after a width change.
#[kani::proof]
#[kani::unwind(4)]
fn format_selection_only_widens_when_needed() {
    let old = kani::any_where(|f| (1..=3).contains(f));
    let rows = [record(b"a"), record(b"b"), record(b"a")];
    kani::assume(required(&rows[0]) <= old && required(&rows[1]) <= old);
    let format = super::record_format(&rows, super::Format::parse(old).unwrap()) as u32;
    assert_eq!(format, old.max(required(&rows[2])));
    kani::cover!(old == 1 && format == 2, "signed addend upgrade");
    kani::cover!(old == 2 && format == 3, "wide upgrade");
}

// Keep the physical stride fixed per proof, independently of promotion.
fn upgraded<const FORMAT: u32>() {
    let rows = [record(b"a"), record(b"b"), record(b"a")];
    kani::assume(required(&rows[0]) < FORMAT && required(&rows[1]) < FORMAT && required(&rows[2]) == FORMAT);
    let bytes = encode_records(&rows, super::Format::parse(FORMAT).unwrap());
    let width = 2usize << FORMAT;
    assert_eq!(bytes.len(), 3 * width);
    for i in 0..3 {
        check(&bytes, FORMAT, i * width, &rows[i]);
    }
    kani::cover!(rows[0].identity.weak != rows[2].identity.weak, "same name, distinct binding");
}

#[kani::proof]
#[kani::unwind(4)]
fn upgrade_to_signed_addends() {
    upgraded::<2>();
}

#[kani::proof]
#[kani::unwind(4)]
fn upgrade_to_wide_addends() {
    upgraded::<3>();
}
