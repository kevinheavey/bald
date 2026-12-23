use bald_binary_read::leb128::{Leb128Error, read_uleb128};
use bald_eh_frame_read::augmentation::DataAlignment;
use std::num::TryFromIntError;
pub mod cfi;

/// Native address size. Explicit DW_EH_PE encodings can specify a
/// different operand width, including a two-byte field.
#[derive(Clone, Copy)]
pub enum AddressWidth {
    Bits32 = 4,
    Bits64 = 8,
}

impl AddressWidth {
    pub const fn from_elf32(elf32: bool) -> Self {
        if elf32 { Self::Bits32 } else { Self::Bits64 }
    }
}

#[derive(Clone)]
pub struct Record {
    pub width: usize,
    /// The converted pointer's numeric format; ranges keep that format too.
    pub signed: bool,
    pub bytes: Vec<u8>,
    /// Insertions in input coordinates. Every original byte remains present.
    insertions: Vec<(usize, usize)>,
    /// Absolute initial-location / DW_CFA_set_loc fields, in input coordinates.
    pub fields: Vec<usize>,
}
impl Record {
    pub fn offset(&self, input: usize) -> usize {
        input + self.insertions.iter().filter(|&&(at, _)| at <= input).map(|&(_, len)| len).sum::<usize>()
    }
    pub fn relative(&self, input: usize) -> bool {
        self.fields.binary_search(&input).is_ok()
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Augmentation {
    InsertSize,
    ExistingZ,
    Unprefixed,
}
#[derive(Clone)]
pub struct Cie {
    pub record: Record,
    pub encoding: u8,
    augmentation: Augmentation,
    pub width: usize,
}
#[derive(Clone, Default)]
pub struct Plan {
    pub records: Vec<(u64, Record)>,
}
impl Plan {
    pub fn record(&self, offset: u64) -> Option<&Record> {
        self.records.binary_search_by_key(&offset, |row| row.0).ok().map(|i| &self.records[i].1)
    }
}
/// Why a record cannot be converted.
enum Failure {
    Missing(&'static str),
    Invalid(&'static str),
    TooLarge(TryFromIntError, &'static str),
    Opcode(u8),
}
impl Failure {
    #[cold]
    fn report(self) -> anyhow::Error {
        match self {
            Self::Missing(text) => bald_error::implementation::missing(text),
            Self::Invalid(text) => bald_error::implementation::literal(text),
            Self::TooLarge(error, text) => bald_error::implementation::integer_context(error, text),
            Self::Opcode(op) => bald_error::implementation::message(format!(
                "eh_frame: unknown CFI instruction {op:#x} in absolute conversion"
            )),
        }
    }
}

fn leb_error(error: Leb128Error) -> Failure {
    match error {
        Leb128Error::Truncated => Failure::Missing("eh_frame: truncated augmentation"),
        Leb128Error::Overflow | Leb128Error::TooLong => Failure::Invalid("eh_frame: augmentation LEB overflow"),
    }
}
fn leb(bytes: &[u8], at: &mut usize) -> Result<u64, Failure> {
    read_uleb128(bytes, at).map_err(leb_error)
}
fn skip(bytes: &[u8], at: usize, width: usize) -> Result<usize, Failure> {
    let end = at.checked_add(width).ok_or(Failure::Missing("eh_frame: augmentation offset overflow"))?;
    if end > bytes.len() {
        return Err(Failure::Missing("eh_frame: truncated augmentation"));
    }
    Ok(end)
}
fn encoded(bytes: &[u8], mut at: usize, encoding: u8, word: usize) -> Result<usize, Failure> {
    match encoding & 15 {
        0 | 8 => skip(bytes, at, word),
        2 | 10 => skip(bytes, at, 2),
        3 | 11 => skip(bytes, at, 4),
        4 | 12 => skip(bytes, at, 8),
        1 | 9 => {
            leb(bytes, &mut at)?;
            Ok(at)
        }
        _ => Err(Failure::Invalid("eh_frame: unsupported augmentation encoding")),
    }
}
/// Pad the record to four bytes and store its length.
fn finish(bytes: &mut Vec<u8>, big: bool) -> Result<(), Failure> {
    while !bytes.len().is_multiple_of(4) {
        bytes.push(0);
    }
    let size = u32::try_from(bytes.len() - 4)
        .map_err(|error| Failure::TooLarge(error, "eh_frame: rewritten record exceeds u32"))?;
    bytes[..4].copy_from_slice(&if big { size.to_be_bytes() } else { size.to_le_bytes() });
    Ok(())
}

/// Parse a validated CIE. Ordinary PC-relative encodings return without copying.
pub fn cie(bytes: &[u8], address: AddressWidth, big: bool) -> anyhow::Result<Option<Cie>> {
    convert(bytes, address as usize, big).map_err(Failure::report)
}

fn convert(bytes: &[u8], word: usize, big: bool) -> Result<Option<Cie>, Failure> {
    let Some(fields) = parse(bytes, word)? else {
        return Ok(None);
    };
    let Some((width, relative)) = conversion(fields.encoding, word) else {
        return Ok(None);
    };
    let mut record =
        Record { width, signed: relative & 8 != 0, bytes: bytes.to_vec(), insertions: Vec::new(), fields: Vec::new() };
    if let Some(at) = fields.encoding_at {
        record.bytes[at] = relative;
    } else {
        insert_encoding(&mut record, fields.mode, fields.size_at, fields.data_start, fields.data_end, relative);
    }
    record.fields = cfi::offsets(bytes, fields.cfi_at, width)?;
    finish(&mut record.bytes, big)?;
    Ok(Some(Cie { record, encoding: relative, augmentation: fields.mode, width }))
}

/// The width of a pointer with this encoding, and the encoding of the same
/// pointer relative to its place. None if it needs no conversion.
fn conversion(encoding: u8, word: usize) -> Option<(usize, u8)> {
    if encoding & 0x70 != 0 || encoding == 255 {
        return None;
    }
    let relative =
        if encoding & 0x7f == 0 { (encoding & 128) | 0x10 | if word == 8 { 12 } else { 11 } } else { encoding | 0x10 };
    match encoding & 15 {
        0 | 8 => Some((word, relative)),
        2 | 10 => Some((2, relative)),
        3 | 11 => Some((4, relative)),
        4 | 12 => Some((8, relative)),
        _ => None,
    }
}

/// Where the parts of a CIE are.
struct Fields {
    mode: Augmentation,
    /// The augmentation length, or the place for one.
    size_at: usize,
    data_start: usize,
    data_end: usize,
    cfi_at: usize,
    encoding: u8,
    encoding_at: Option<usize>,
}

/// None if a version 4 CIE has other addresses than the target.
fn parse(bytes: &[u8], word: usize) -> Result<Option<Fields>, Failure> {
    let version = *bytes.get(8).ok_or(Failure::Missing("eh_frame: truncated CIE"))?;
    let end = terminator(bytes)?;
    let letters = &bytes[9..end];
    let Some(at) = address_layout(bytes, end + 1, version, word)? else {
        return Ok(None);
    };
    let size_at = factors(bytes, at, version)?;
    if letters.first() == Some(&b'z') {
        return Ok(Some(sized(bytes, &letters[1..], size_at, word)?));
    }
    let (cfi_at, encoding, encoding_at) = data(bytes, letters, size_at, word)?;
    let mode = if letters.is_empty() { Augmentation::InsertSize } else { Augmentation::Unprefixed };
    Ok(Some(Fields { mode, size_at, data_start: size_at, data_end: bytes.len(), cfi_at, encoding, encoding_at }))
}

/// The parts after the return address register if the augmentation data has a
/// length. It can hold more than the letters say.
fn sized(bytes: &[u8], letters: &[u8], size_at: usize, word: usize) -> Result<Fields, Failure> {
    let mut data_start = size_at;
    let size = usize::try_from(leb(bytes, &mut data_start)?)
        .map_err(|error| Failure::TooLarge(error, "eh_frame: augmentation size overflow"))?;
    let data_end = data_start.checked_add(size).ok_or(Failure::Missing("eh_frame: augmentation size overflow"))?;
    let (at, encoding, encoding_at) = data(bytes, letters, data_start, word)?;
    if at > data_end || data_end > bytes.len() {
        return Err(Failure::Invalid("eh_frame: invalid augmentation bounds"));
    }
    let mode = Augmentation::ExistingZ;
    Ok(Fields { mode, size_at, data_start, data_end, cfi_at: data_end, encoding, encoding_at })
}

/// The end of the augmentation string.
#[expect(clippy::needless_range_loop, reason = "Aeneas cannot translate a position in a slice of a slice")]
fn terminator(bytes: &[u8]) -> Result<usize, Failure> {
    for at in 9..bytes.len() {
        if bytes[at] == 0 {
            return Ok(at);
        }
    }
    Err(Failure::Missing("eh_frame: unterminated augmentation"))
}

/// The address and segment sizes of version 4 precede both alignment factors.
/// The relocation scanner can visit these bytes before CIE validation.
fn address_layout(bytes: &[u8], at: usize, version: u8, word: usize) -> Result<Option<usize>, Failure> {
    if version != 4 {
        return Ok(Some(at));
    }
    let end = skip(bytes, at, 2)?;
    if usize::from(bytes[at]) != word || bytes[at + 1] != 0 {
        return Ok(None);
    }
    Ok(Some(end))
}

/// Pass over the alignment factors and the return address register.
fn factors(bytes: &[u8], mut at: usize, version: u8) -> Result<usize, Failure> {
    leb(bytes, &mut at)?; // code alignment factor
    let _: DataAlignment = DataAlignment::read(bytes, &mut at).map_err(leb_error)?;
    if version == 1 {
        return skip(bytes, at, 1);
    }
    leb(bytes, &mut at)?;
    Ok(at)
}

/// Read the field that each letter stands for. Returns their end, and the
/// last FDE encoding with its offset.
fn data(bytes: &[u8], letters: &[u8], mut at: usize, word: usize) -> Result<(usize, u8, Option<usize>), Failure> {
    let mut encoding = 0;
    let mut encoding_at = None;
    for &letter in letters {
        match letter {
            b'R' => {
                encoding_at = Some(at);
                encoding = *bytes.get(at).ok_or(Failure::Missing("eh_frame: truncated R augmentation"))?;
                at += 1;
            }
            b'L' => at = skip(bytes, at, 1)?,
            b'P' => {
                let enc = *bytes.get(at).ok_or(Failure::Missing("eh_frame: truncated P augmentation"))?;
                at = encoded(bytes, at + 1, enc, word)?;
            }
            b'S' | b'B' | b'G' => {}
            _ => return Err(Failure::Invalid("eh_frame: unsupported augmentation in absolute conversion")),
        }
    }
    Ok((at, encoding, encoding_at))
}

#[inline(always)]
fn insert_encoding(
    record: &mut Record,
    mode: Augmentation,
    size_at: usize,
    data_start: usize,
    data_end: usize,
    relative: u8,
) {
    // An empty augmentation becomes zR; FDEs also gain a zero augmentation
    // length. Existing z-augmentations gain R at the front, so their old
    // data fields and relocations need only an insertion translation.
    if mode == Augmentation::InsertSize {
        record.insertions = vec![(9, 2), (size_at, 2)];
        record.bytes.splice(size_at..size_at, [1, relative]);
        record.bytes.splice(9..9, *b"zR");
    } else if mode == Augmentation::ExistingZ {
        let mut size = data_end - data_start + 1;
        let mut prefix = Vec::new();
        loop {
            let low = (size & 127) as u8;
            size >>= 7;
            prefix.push(low | if size != 0 { 128 } else { 0 });
            if size == 0 {
                break;
            }
        }
        // Valid LEBs need not be minimal. Keep their encoded width so
        // adding R never deletes bytes or creates a negative translation.
        while prefix.len() < data_start - size_at {
            let last = prefix.len() - 1;
            prefix[last] |= 128;
            prefix.push(0);
        }
        let extra = prefix.len() - (data_start - size_at) + 1;
        prefix.push(relative);
        record.bytes.splice(size_at..data_start, prefix);
        record.insertions = vec![(10, 1), (data_start, extra)];
        record.bytes.insert(10, b'R');
    } else {
        record.insertions = vec![(9, 1), (size_at, 1)];
        record.bytes.insert(size_at, relative);
        record.bytes.insert(9, b'R');
    }
}

pub fn fde(bytes: &[u8], cie: &Cie, big: bool) -> anyhow::Result<Record> {
    convert_fde(bytes, cie, big).map_err(Failure::report)
}

fn convert_fde(bytes: &[u8], cie: &Cie, big: bool) -> Result<Record, Failure> {
    let mut at = 8 + 2 * cie.width;
    if cie.augmentation == Augmentation::ExistingZ {
        let size = usize::try_from(leb(bytes, &mut at)?)
            .map_err(|error| Failure::TooLarge(error, "eh_frame: FDE augmentation size overflow"))?;
        at = skip(bytes, at, size)?;
    }
    let mut fields = vec![8];
    fields.extend(cfi::offsets(bytes, at, cie.width)?);
    let mut record =
        Record { width: cie.width, signed: cie.record.signed, bytes: bytes.to_vec(), insertions: Vec::new(), fields };
    if cie.augmentation == Augmentation::InsertSize {
        record.insertions.push((at, 1));
        record.bytes.insert(at, 0);
    }
    finish(&mut record.bytes, big)?;
    Ok(record)
}
#[cfg(test)]
/// Identify an input absolute PC field for the cold relocation scanner.
pub(crate) fn field(section: &[u8], offset: usize, address: AddressWidth, big: bool) -> anyhow::Result<bool> {
    let read = |at: usize| -> Option<u32> {
        let raw: [u8; 4] = section.get(at..at + 4)?.try_into().ok()?;
        Some(if big { u32::from_be_bytes(raw) } else { u32::from_le_bytes(raw) })
    };
    let mut at = 0;
    while let Some(size) = read(at) {
        if size == 0 || size == u32::MAX {
            return Ok(false);
        }
        let end = at
            .checked_add(4 + size as usize)
            .ok_or_else(|| bald_error::implementation::missing("eh_frame: record size overflow"))?;
        let record =
            section.get(at..end).ok_or_else(|| bald_error::implementation::missing("eh_frame: truncated record"))?;
        if offset >= at && offset < end {
            let id = read(at + 4).ok_or_else(|| bald_error::implementation::missing("eh_frame: truncated CIE id"))?;
            if id == 0 {
                return Ok(cie(record, address, big)?.is_some_and(|c| c.record.relative(offset - at)));
            }
            let parent = (at + 4)
                .checked_sub(id as usize)
                .ok_or_else(|| bald_error::implementation::missing("eh_frame: invalid CIE pointer"))?;
            let size =
                read(parent).ok_or_else(|| bald_error::implementation::missing("eh_frame: missing CIE"))? as usize;
            let parent = section
                .get(parent..parent + 4 + size)
                .ok_or_else(|| bald_error::implementation::missing("eh_frame: truncated CIE"))?;
            return match cie(parent, address, big)? {
                Some(cie) => Ok(fde(record, &cie, big)?.relative(offset - at)),
                None => Ok(false),
            };
        }
        at = end;
    }
    Ok(false)
}

/// All absolute pointer fields converted in a section, in original coordinates.
/// Called only by the lazy absolute-relocation scanner; normal CFI never visits it.
pub fn fields(section: &[u8], address: AddressWidth, big: bool) -> anyhow::Result<Vec<u64>> {
    let read = |at: usize| -> Option<u32> {
        let raw: [u8; 4] = section.get(at..at + 4)?.try_into().ok()?;
        Some(if big { u32::from_be_bytes(raw) } else { u32::from_le_bytes(raw) })
    };
    let mut cies = Vec::new();
    let mut fields = Vec::new();
    let mut at = 0usize;
    while let Some(size) = read(at) {
        if size == 0 || size == u32::MAX {
            break;
        }
        let end = at
            .checked_add(size as usize + 4)
            .ok_or_else(|| bald_error::implementation::missing("EH record bounds overflow"))?;
        let bytes =
            section.get(at..end).ok_or_else(|| bald_error::implementation::missing("EH record exceeds section"))?;
        let id = read(at + 4).ok_or_else(|| bald_error::implementation::missing("EH record lacks id"))?;
        if id == 0 {
            let parsed = cie(bytes, address, big)?.filter(|cie| cie.width == address as usize);
            if let Some(parsed) = &parsed {
                fields.extend(parsed.record.fields.iter().map(|&field| (at + field) as u64));
            }
            cies.push((at, parsed));
        } else {
            let parent = (at + 4)
                .checked_sub(id as usize)
                .ok_or_else(|| bald_error::implementation::missing("EH CIE pointer underflows"))?;
            if let Ok(index) = cies.binary_search_by_key(&parent, |row| row.0)
                && let Some(parent) = &cies[index].1
            {
                fields.extend(fde(bytes, parent, big)?.fields.iter().map(|&field| (at + field) as u64));
            }
        }
        at = end;
    }
    Ok(fields)
}

#[cfg(test)]
mod tests {
    use super::{AddressWidth, cie, fde, field};
    fn record(mut body: Vec<u8>, big: bool) -> Vec<u8> {
        let length = body.len() as u32;
        let mut result = if big { length.to_be_bytes() } else { length.to_le_bytes() }.to_vec();
        result.append(&mut body);
        result
    }
    #[test]
    fn explicit_and_implicit_cies_preserve_coordinates_in_both_word_sizes_and_orders() {
        for address in [AddressWidth::Bits32, AddressWidth::Bits64] {
            let word = address as usize;
            for big in [false, true] {
                for explicit in [false, true] {
                    let mut body = vec![0; 4];
                    body.push(1);
                    body.extend_from_slice(if explicit { b"zR\0" } else { b"\0" });
                    body.extend_from_slice(&[1, 0x78, 16]);
                    if explicit {
                        body.extend_from_slice(&[1, 0]);
                    }
                    body.extend_from_slice(&[0x0c, 7, 8]);
                    let original = record(body, big);
                    let plan = cie(&original, address, big).unwrap().unwrap();
                    assert_eq!(plan.encoding, if word == 8 { 0x1c } else { 0x1b });
                    let mut body = vec![0; 4 + 2 * word];
                    if explicit {
                        body.push(0);
                    }
                    let pointer = 4 + body.len() + 1;
                    body.push(1);
                    body.extend_from_slice(&vec![0; word]);
                    body.extend_from_slice(&[0x0e, 16]);
                    let fde = fde(&record(body, big), &plan, big).unwrap();
                    assert!(fde.relative(8));
                    assert!(fde.relative(pointer));
                    assert_eq!(fde.bytes[fde.offset(pointer) - 1], 1);
                    assert_eq!(fde.bytes[fde.offset(pointer) + word..][..2], [0x0e, 16]);
                    assert_eq!(fde.offset(pointer) - pointer, usize::from(!explicit));
                    assert_eq!(fde.bytes.len() % 4, 0);
                    let mut section = original.clone();
                    let at = section.len();
                    let mut input = vec![0; 8 + 2 * word];
                    input[4..8].copy_from_slice(&if big {
                        ((at + 4) as u32).to_be_bytes()
                    } else {
                        ((at + 4) as u32).to_le_bytes()
                    });
                    let size = (input.len() - 4) as u32;
                    input[..4].copy_from_slice(&if big { size.to_be_bytes() } else { size.to_le_bytes() });
                    if explicit {
                        input.push(0);
                        let size = (input.len() - 4) as u32;
                        input[..4].copy_from_slice(&if big { size.to_be_bytes() } else { size.to_le_bytes() });
                    }
                    section.extend(input);
                    assert!(field(&section, at + 8, address, big).unwrap());
                    assert!(!field(&section, at + 8 + word, address, big).unwrap());
                }
            }
        }
    }
    #[test]
    fn missing_r_in_sized_augmentation_handles_uleb_growth() {
        let mut body = vec![0; 4];
        body.extend_from_slice(b"\x01zS\0\x01\x78\x10\x7f");
        body.extend_from_slice(&[0; 127]);
        body.extend_from_slice(&[0x0e, 8]);
        let old = record(body, false);
        let plan = cie(&old, AddressWidth::Bits64, false).unwrap().unwrap();
        assert_eq!(&plan.record.bytes[9..13], b"zRS\0");
        assert_eq!(&plan.record.bytes[16..19], &[0x80, 1, 0x1c]);
        assert_eq!(&plan.record.bytes[plan.record.offset(old.len() - 2)..][..2], &[0x0e, 8]);
    }
    #[test]
    fn valid_overlong_augmentation_lengths_preserve_their_field_width() {
        for width in [2, 3, 10] {
            let mut body = vec![0; 4];
            body.extend_from_slice(b"\x01zS\0\x01\x78\x10");
            body.push(0x81);
            body.extend(std::iter::repeat_n(0x80, width - 2));
            body.extend_from_slice(&[0, 0, 0x0e, 8]);
            let old = record(body, false);
            let plan = cie(&old, AddressWidth::Bits64, false).unwrap().unwrap();
            let mut prefix = vec![0x82];
            prefix.extend(std::iter::repeat_n(0x80, width - 2));
            prefix.extend_from_slice(&[0, 0x1c]);
            assert_eq!(&plan.record.bytes[16..16 + width + 1], prefix);
            assert!(plan.record.bytes.len() >= old.len());
            assert_eq!(&plan.record.bytes[plan.record.offset(old.len() - 2)..][..2], &[0x0e, 8]);
        }
    }

    #[test]
    fn already_relative_records_need_no_owned_plan_and_truncation_is_checked() {
        let mut body = vec![0; 4];
        body.extend_from_slice(b"\x01zR\0\x01\x78\x10\x01\x1b");
        let old = record(body, false);
        assert!(cie(&old, AddressWidth::Bits64, false).unwrap().is_none());
        assert!(cie(&old[..12], AddressWidth::Bits64, false).is_err());
    }
}
