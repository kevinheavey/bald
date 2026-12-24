use bald_binary_read::leb128::Leb128Error;
use std::fmt;
// DW_EH_PE pointer encodings
const DW_EH_PE_ABSPTR: u8 = 0x00;
const DW_EH_PE_ULEB128: u8 = 0x01;
const DW_EH_PE_UDATA2: u8 = 0x02;
const DW_EH_PE_UDATA4: u8 = 0x03;
const DW_EH_PE_UDATA8: u8 = 0x04;
const DW_EH_PE_SIGNED: u8 = 0x08;
const DW_EH_PE_SLEB128: u8 = 0x09;
const DW_EH_PE_SDATA2: u8 = 0x0a;
const DW_EH_PE_SDATA4: u8 = 0x0b;
const DW_EH_PE_SDATA8: u8 = 0x0c;

/// A CIE's data alignment is signed, unlike the adjacent code alignment.
///
/// ```compile_fail,E0308
/// use bald_eh_frame_read::augmentation::DataAlignment;
/// let _: DataAlignment = bald_binary_read::leb128::read_uleb128(&[1], &mut 0).unwrap();
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct DataAlignment(i64);
impl DataAlignment {
    #[inline]
    pub fn read(bytes: &[u8], at: &mut usize) -> std::result::Result<Self, Leb128Error> {
        Ok(Self(bald_binary_read::leb128::read_sleb128(bytes, at)?))
    }
    pub const fn value(self) -> i64 {
        self.0
    }
}

/// Why a CIE's augmentation cannot be read, and the byte of the CIE where
/// reading stopped. It is eight bytes, so a parse's `Result` stays in registers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CieError {
    offset: u32,
    kind: CieErrorKind,
}

impl CieError {
    /// Offset into the CIE bytes passed in, saturating at `u32::MAX`.
    #[inline]
    pub const fn offset(&self) -> u32 {
        self.offset
    }

    #[inline]
    pub const fn kind(&self) -> CieErrorKind {
        self.kind
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CieErrorKind {
    /// The CIE ends inside its header or augmentation.
    Truncated,
    /// A CIE version or version-specific address layout the scanner cannot handle.
    UnsupportedVersion(u8),
    /// An augmentation character this parser does not know.
    UnsupportedAugmentation(u8),
    /// A personality pointer encoding this parser cannot skip.
    UnsupportedPointerEncoding(u8),
    /// A LEB128 value does not fit in 64 bits, or has more bytes than a
    /// 64-bit value needs.
    MalformedLeb128,
}

impl CieErrorKind {
    /// Whether the CIE may be valid, but uses something not implemented here.
    #[inline]
    pub const fn is_unsupported(self) -> bool {
        matches!(
            self,
            Self::UnsupportedVersion(_) | Self::UnsupportedAugmentation(_) | Self::UnsupportedPointerEncoding(_)
        )
    }
}

impl fmt::Display for CieError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            CieErrorKind::Truncated => f.write_str("eh_frame: truncated CIE"),
            CieErrorKind::UnsupportedVersion(version) => write!(f, "eh_frame: unsupported CIE version {version}"),
            CieErrorKind::UnsupportedAugmentation(c) => {
                write!(f, "eh_frame: unsupported augmentation character {:?}", c as char)
            }
            CieErrorKind::UnsupportedPointerEncoding(encoding) => {
                write!(f, "eh_frame: unsupported pointer encoding 0x{encoding:02x}")
            }
            CieErrorKind::MalformedLeb128 => f.write_str("eh_frame: malformed LEB128 value"),
        }
    }
}

impl std::error::Error for CieError {}

type Result<T> = std::result::Result<T, CieError>;

/// A reader over part of a CIE that starts `base` bytes into it.
struct Reader<'a> {
    cursor: bald_binary_read::Cursor<'a>,
    base: usize,
}

impl<'a> Reader<'a> {
    fn new(data: &'a [u8], base: usize) -> Self {
        Reader { cursor: bald_binary_read::Cursor::new(data), base }
    }
    fn position(&self) -> usize {
        self.base + self.cursor.position()
    }
    #[cold]
    fn fail(&self, kind: CieErrorKind) -> CieError {
        CieError { offset: u32::try_from(self.position()).unwrap_or(u32::MAX), kind }
    }
    fn u8(&mut self) -> Result<u8> {
        self.cursor.read_u8().ok_or_else(|| self.fail(CieErrorKind::Truncated))
    }
    fn uleb(&mut self) -> Result<u64> {
        self.cursor.read_uleb128().map_err(|error| self.leb_error(error))
    }
    fn data_alignment(&mut self) -> Result<DataAlignment> {
        self.cursor.read_sleb128().map(DataAlignment).map_err(|error| self.leb_error(error))
    }
    fn skip(&mut self, n: usize) -> Result<()> {
        self.cursor.skip(n).ok_or_else(|| self.fail(CieErrorKind::Truncated))
    }
    fn bytes(&mut self, n: usize) -> Result<&'a [u8]> {
        self.cursor.take(n).ok_or_else(|| self.fail(CieErrorKind::Truncated))
    }
    fn skip_cstr(&mut self) -> Result<&'a [u8]> {
        let rest = self.cursor.remaining();
        let len = rest.iter().position(|&b| b == 0).ok_or_else(|| self.fail(CieErrorKind::Truncated))?;
        self.skip(len + 1)?;
        Ok(&rest[..len])
    }
    /// `absptr` is the width of DW_EH_PE_absptr: the target's word.
    fn skip_encoded_ptr<const PATCH: bool>(&mut self, enc: u8, absptr: usize) -> Result<()> {
        match enc & 0x0f {
            DW_EH_PE_ABSPTR => self.skip(absptr),
            DW_EH_PE_SIGNED if !PATCH => self.skip(absptr),
            DW_EH_PE_UDATA8 | DW_EH_PE_SDATA8 => self.skip(8),
            DW_EH_PE_UDATA4 | DW_EH_PE_SDATA4 => self.skip(4),
            DW_EH_PE_UDATA2 | DW_EH_PE_SDATA2 => self.skip(2),
            DW_EH_PE_ULEB128 | DW_EH_PE_SLEB128 => self.uleb().map(|_| ()),
            _ => Err(self.fail(CieErrorKind::UnsupportedPointerEncoding(enc))),
        }
    }
    fn leb_error(&self, error: Leb128Error) -> CieError {
        self.fail(match error {
            Leb128Error::Truncated => CieErrorKind::Truncated,
            Leb128Error::Overflow | Leb128Error::TooLong => CieErrorKind::MalformedLeb128,
        })
    }
}

/// How much of a CIE's augmentation string to read.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum AugmentationScan {
    /// Every character, as GNU ld reads them: an unknown one is an error,
    /// and of several `R`s the last sets the encoding.
    All,
    /// Up to and including the first `R`, as LLD reads them: what follows
    /// is not read at all.
    UntilFirstR,
}

/// The FDE pointer encoding a CIE's augmentation declares. `cie` holds the
/// whole record, length and id included; `pointer_size` is the target's
/// word size, which an absolute personality pointer occupies.
pub fn fde_encoding(cie: &[u8], pointer_size: usize, scan: AugmentationScan) -> Result<u8> {
    // The ubiquitous version-1 zR prefix has two single-byte alignment LEBs
    // and exactly one augmentation byte. These checks prove every read the
    // full decoder would perform; CFA instructions remain untouched.
    if let Some(prefix) = cie.get(8..17)
        && prefix.starts_with(&[1, b'z', b'R', 0])
        && prefix[4] & 0x80 == 0
        && prefix[5] & 0x80 == 0
        && prefix[7] == 1
    {
        return Ok(prefix[8]);
    }
    parse_cie_full(cie, pointer_size, scan)
}

fn parse_cie_full(cie: &[u8], pointer_size: usize, scan: AugmentationScan) -> Result<u8> {
    parse_cie::<false>(cie, pointer_size, scan).map(|cie| cie.fde)
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Cie {
    pub fde: u8,
    pub lsda: Option<u8>,
    /// Byte offset of the personality field from the record start, and encoding.
    pub personality: Option<(usize, u8)>,
    pub augmented: bool,
}

/// Decode the fields an ELF64 replacement needs to move unwind records.
/// It does not check the version, which is left to the caller.
pub fn replacement_cie(cie: &[u8]) -> Result<Cie> {
    parse_cie::<true>(cie, 8, AugmentationScan::All)
}

#[inline(always)]
fn parse_cie<const PATCH: bool>(cie_bytes: &[u8], absptr: usize, scan: AugmentationScan) -> Result<Cie> {
    // Skip length (4) + CIE id (4).
    let body = cie_bytes.get(8..).ok_or(CieError { offset: 0, kind: CieErrorKind::Truncated })?;
    let mut r = Reader::new(body, 8);
    let (version, aug) = version_and_letters::<PATCH>(&mut r, absptr, scan)?;
    factors(&mut r, version)?;
    // Without the 'z' length prefix the data follows inline, as LLD reads it.
    let sized = aug.first() == Some(&b'z');
    if PATCH
        && !sized
        && let Some(&letter) = aug.first()
    {
        return Err(r.fail(CieErrorKind::UnsupportedAugmentation(letter)));
    }
    let mut data = if sized { augmentation_data(&mut r)? } else { r };
    let cie = Cie { fde: DW_EH_PE_ABSPTR, augmented: sized, ..Cie::default() };
    letters::<PATCH>(&aug[usize::from(sized)..], &mut data, absptr, scan, cie)
}

/// The version and the augmentation string, and version 4's address layout.
#[inline]
fn version_and_letters<'a, const PATCH: bool>(
    r: &mut Reader<'a>,
    absptr: usize,
    scan: AugmentationScan,
) -> Result<(u8, &'a [u8])> {
    let version = r.u8()?;
    // LLD accepts only versions 1 and 3. GNU also reads DWARF 4 CIEs.
    let dwarf4 = version == 4 && scan == AugmentationScan::All;
    if !PATCH && !matches!(version, 1 | 3) && !dwarf4 {
        return Err(CieError { offset: 8, kind: CieErrorKind::UnsupportedVersion(version) });
    }
    let aug = r.skip_cstr()?;
    if dwarf4 {
        // The FDE reader expects native addresses with no segment selector.
        let sizes = r.bytes(2)?;
        if usize::from(sizes[0]) != absptr || sizes[1] != 0 {
            return Err(r.fail(CieErrorKind::UnsupportedVersion(version)));
        }
    }
    Ok((version, aug))
}

/// Skip the alignment factors and the return address register.
#[inline]
fn factors(r: &mut Reader<'_>, version: u8) -> Result<()> {
    r.uleb()?; // code alignment factor
    let _: DataAlignment = r.data_alignment()?;
    if version == 1 {
        r.u8()?;
    } else {
        r.uleb()?;
    }
    Ok(())
}

/// The augmentation data, whose length comes first.
#[inline]
fn augmentation_data<'a>(r: &mut Reader<'a>) -> Result<Reader<'a>> {
    // A length beyond usize is longer than the CIE itself.
    let len = usize::try_from(r.uleb()?).map_err(|_| r.fail(CieErrorKind::Truncated))?;
    let base = r.position();
    Ok(Reader::new(r.bytes(len)?, base))
}

/// Read the field that each letter of the augmentation string stands for.
#[inline]
fn letters<const PATCH: bool>(
    aug: &[u8],
    data: &mut Reader<'_>,
    absptr: usize,
    scan: AugmentationScan,
    mut cie: Cie,
) -> Result<Cie> {
    for &letter in aug {
        cie = field::<PATCH>(letter, data, absptr, cie)?;
        if letter == b'R' && scan == AugmentationScan::UntilFirstR {
            break;
        }
    }
    Ok(cie)
}

#[inline]
fn field<const PATCH: bool>(letter: u8, data: &mut Reader<'_>, absptr: usize, cie: Cie) -> Result<Cie> {
    match letter {
        b'L' => Ok(Cie { lsda: Some(data.u8()?), ..cie }),
        b'P' => {
            let enc = data.u8()?;
            let personality = if PATCH { Some((data.position(), enc)) } else { cie.personality };
            data.skip_encoded_ptr::<PATCH>(enc, absptr)?;
            Ok(Cie { personality, ..cie })
        }
        b'R' => Ok(Cie { fde: data.u8()?, ..cie }),
        b'S' | b'B' | b'G' => Ok(cie),
        letter => Err(data.fail(CieErrorKind::UnsupportedAugmentation(letter))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn common_prefix_retains_checked_decoder_semantics() {
        for encoding in 0..=255u8 {
            for code in [0, 1, 127] {
                for data in [0, 0x40, 0x78, 0x7f] {
                    let mut cie = vec![0; 8];
                    cie.extend_from_slice(&[1, b'z', b'R', 0, code, data, 16, 1, encoding]);
                    for word in [4, 8] {
                        assert_eq!(
                            fde_encoding(&cie, word, AugmentationScan::All).unwrap(),
                            parse_cie_full(&cie, word, AugmentationScan::All).unwrap()
                        );
                    }
                }
            }
        }
        let mut cie = vec![0; 8];
        cie.extend_from_slice(&[1, b'z', b'R', 0, 1, 0x78, 16, 1, 0x1b]);
        for length in 0..cie.len() {
            assert!(fde_encoding(&cie[..length], 8, AugmentationScan::All).is_err());
        }
        for body in
            [&[1, b'z', b'R', 0, 0x81, 0, 0x78, 16, 1, 0x1b][..], &[1, b'z', b'R', 0, 1, 0x80, 0, 16, 1, 0x1b][..]]
        {
            let mut cie = vec![0; 8];
            cie.extend_from_slice(body);
            assert_eq!(fde_encoding(&cie, 8, AugmentationScan::All).unwrap(), 0x1b);
        }
        cie[15] = 0; // An empty augmentation cannot borrow the CFA byte as R.
        assert!(fde_encoding(&cie, 8, AugmentationScan::All).is_err());
    }
    #[test]
    fn lld_stops_augmentation_validation_only_after_the_encoding() {
        for sized in [false, true] {
            let mut bytes = vec![0; 8];
            bytes.push(1);
            if sized {
                bytes.push(b'z');
            }
            bytes.extend_from_slice(&[b'R', b'X', 0, 1, 0x78, 16]);
            if sized {
                bytes.push(1);
            }
            bytes.push(0x1b);
            assert_eq!(fde_encoding(&bytes, 8, AugmentationScan::UntilFirstR).unwrap(), 0x1b);
            assert!(fde_encoding(&bytes, 8, AugmentationScan::All).is_err());
            bytes[if sized { 10 } else { 9 }] = b'X';
            assert!(fde_encoding(&bytes, 8, AugmentationScan::UntilFirstR).is_err());
        }
    }
    #[test]
    fn each_failure_reports_its_kind_and_offset() {
        assert_eq!(size_of::<CieError>(), 8);
        assert!(size_of::<Result<u8>>() <= 16);
        let cie = |body: &[u8]| [&[0; 8][..], body].concat();
        let cases = [
            (vec![0; 7], CieErrorKind::Truncated, 0),
            (cie(&[2, 0]), CieErrorKind::UnsupportedVersion(2), 8),
            (cie(&[1, b'z']), CieErrorKind::Truncated, 9),
            (cie(&[1, b'z', b'Q', 0, 1, 0x78, 16, 0]), CieErrorKind::UnsupportedAugmentation(b'Q'), 16),
            (cie(&[1, b'z', b'P', 0, 1, 0x78, 16, 2, 0x05, 0]), CieErrorKind::UnsupportedPointerEncoding(0x05), 17),
            (cie(&[1, b'z', b'R', 0, 1, 0x78, 16, 1]), CieErrorKind::Truncated, 16),
        ];
        for (bytes, kind, offset) in cases {
            let error = fde_encoding(&bytes, 8, AugmentationScan::All).unwrap_err();
            assert_eq!((error.kind(), error.offset()), (kind, offset), "{bytes:?}: {error}");
        }
        assert!(CieErrorKind::UnsupportedVersion(2).is_unsupported());
        assert!(!CieErrorKind::Truncated.is_unsupported());
        assert_eq!(
            fde_encoding(&cie(&[4]), 8, AugmentationScan::UntilFirstR).unwrap_err().to_string(),
            "eh_frame: unsupported CIE version 4"
        );
    }
    #[test]
    fn rejects_leb128_values_wider_than_the_destination() {
        let mut unsigned = [0x80; 10];
        unsigned[9] = 0x02;
        let error = Reader::new(&unsigned, 0).uleb().unwrap_err();
        assert_eq!(error.kind(), CieErrorKind::MalformedLeb128, "{error}");

        let mut signed = [0x80; 10];
        signed[9] = 0x01;
        let error = Reader::new(&signed, 0).data_alignment().unwrap_err();
        assert_eq!(error.kind(), CieErrorKind::MalformedLeb128, "{error}");
    }
}
