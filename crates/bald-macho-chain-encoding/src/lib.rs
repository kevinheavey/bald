use bald_macho_ids::DylibOrdinal;

pub mod error;
pub mod imports;
pub mod relink;
pub mod table;

pub type Diagnostic = bald_error::Diagnostic;
pub type DiagnosticResult<T> = std::result::Result<T, Diagnostic>;

#[cold]
pub fn invariant(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(bald_error_core::ErrorKind::InternalInvariant, message)
}

#[cold]
pub fn unsupported(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(bald_error_core::ErrorKind::UnsupportedFeature, message)
}

/// Rebase/bind targets are runtime offsets from the image base, not vmaddrs.
pub const DYLD_CHAINED_PTR_64_OFFSET: u16 = 6;
/// arm64e userland: the same chain walk, but every slot carries pointer
/// AUTHENTICATION metadata and `next` is one bit narrower. What ld64 emits
/// for `-arch arm64e`, and what dyld requires there — an arm64e image cannot
/// use the plain 64-bit format, because there would be nowhere to put the key
/// and discriminator a PAC-signed pointer needs. Format 12 is dyld's
/// `DYLD_CHAINED_PTR_ARM64E_USERLAND24`, whose binds carry a 24-bit ordinal.
pub const DYLD_CHAINED_PTR_ARM64E_USERLAND: u16 = 12;
/// `dyld_chained_import`: ordinal + weak flag + name offset, packed in 32 bits.
pub const DYLD_CHAINED_IMPORT: u32 = 1;
/// As above plus a separate `int32` addend, for binds whose addend does not
/// fit the 8 bits the packed pointer record allows.
pub const DYLD_CHAINED_IMPORT_ADDEND: u32 = 2;
/// A 16-byte import record with a 16-bit ordinal, 32-bit name offset and
/// 64-bit addend, used when the compact addend record cannot represent one.
pub const DYLD_CHAINED_IMPORT_ADDEND64: u32 = 3;
/// A page with no fixups at all.
pub const DYLD_CHAINED_PTR_START_NONE: u16 = 0xFFFF;
/// The high bit in a page start denotes an overflow list, which this encoder
/// does not emit. Direct chain starts must therefore leave it clear.
pub const DYLD_CHAINED_PTR_START_MULTI: u16 = 0x8000;

/// One fixup site, addressed by its runtime offset from the image base.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fixup {
    pub offset: u64,
    pub kind: FixupKind,
    /// Pointer-authentication metadata, on arm64e. `None` everywhere else,
    /// and on an arm64e slot the compiler did not ask to be signed.
    pub auth: Option<Auth>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FixupKind {
    /// Points at something in this image; `target` is a runtime offset.
    Rebase { target: u64 },
    /// Bound by dyld to `import` (an index into the imports table).
    Bind { import: ImportId, addend: i64 },
}

/// Index into the caller-provided [`Import`] table.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImportId(u32);

impl ImportId {
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// Index into the encoded import-record table. One input import can produce
/// several records when its fixups carry different out-of-line addends.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct ImportRecordId(u32);

impl ImportRecordId {
    pub fn new(index: u32) -> Self {
        Self(index)
    }

    fn raw(self) -> u32 {
        self.0
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The identity domains are resolved before packing a pointer. This private
/// type makes it impossible for the encoder to mistake an input import id for
/// the record ordinal dyld expects in the pointer field.
#[derive(Clone, Copy)]
pub enum PreparedFixupKind {
    Rebase { target: u64 },
    Bind { record: ImportRecordId, addend: i64 },
}

/// The pointer-authentication metadata an arm64e slot carries.
///
/// dyld signs the pointer it writes with `key`, mixing in `diversity` and —
/// when `addr_div` is set — the address of the slot itself, so a signed
/// pointer copied elsewhere no longer authenticates. The compiler chooses all
/// three; the linker only carries them from the relocation to the chain.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Auth {
    key: u8,
    diversity: u16,
    addr_div: bool,
}

impl Auth {
    /// A function pointer signed with key IA and the slot's address, as
    /// libunwind authenticates a personality's GOT slot on arm64e.
    pub const FUNCTION_SLOT: Self = Self { key: 0, diversity: 0, addr_div: true };
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuntimeOffset(pub u64);
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileOffset(pub u64);

/// Number of pointer strides. ARM64e has one fewer bit in this field.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct Stride<const ARM: bool>(u64);
impl<const ARM: bool> Stride<ARM> {
    pub const END: Self = Self(0);
    #[inline]
    pub fn checked(n: u64) -> Option<Self> {
        (n <= next_max(ARM)).then_some(Self(n))
    }
}
/// A segment the fixups blob must describe, in load-command order.
pub struct SegmentSpan {
    pub offset: RuntimeOffset,
    /// Segment size in memory, used only to size the page-start array.
    pub size: u64,
    /// Where the segment's data starts in the file, which a segment after
    /// one with zerofill sections has lower than its runtime offset.
    pub file_offset: FileOffset,
}

/// An imported symbol, in the order the `Bind` fixups index it.
pub struct Import {
    pub name: Vec<u8>,
    /// 1-based `LC_LOAD_DYLIB` index, or a negative special ordinal.
    pub lib_ordinal: DylibOrdinal,
    pub weak: bool,
}

/// What the words of the chains need: whether targets are `absolute`, bytes
/// in a page, whether pointers are signed, and the image's base address.
#[derive(Clone, Copy)]
pub struct Encoding {
    pub absolute: bool,
    pub page_size: u64,
    pub arm64e: bool,
    pub base: u64,
}

impl Encoding {
    pub fn pointer_format(self) -> u16 {
        match (self.arm64e, self.absolute) {
            (true, true) => 1, // DYLD_CHAINED_PTR_ARM64E
            (true, false) => DYLD_CHAINED_PTR_ARM64E_USERLAND,
            (false, true) => 2, // DYLD_CHAINED_PTR_64
            (false, false) => DYLD_CHAINED_PTR_64_OFFSET,
        }
    }
}

/// Both formats' bind records have a 24-bit ordinal.
pub const IMPORT_LIMIT: usize = 1 << 24;

/// The records of an import table, and each fixup's.
pub struct Numbered {
    pub rows: Vec<(ImportId, i64)>,
    pub records: Vec<Option<ImportRecordId>>,
}

const NEXT_SHIFT: u32 = 51;

/// Largest stride count a chain pointer can carry.
#[inline]
pub const fn next_max(arm64e: bool) -> u64 {
    if arm64e { 0x7ff } else { 0xfff }
}

/// Separate the existing pointer payload and link when rebuilding a page.
#[inline]
pub const fn split_link(word: u64, arm64e: bool) -> (u64, u64) {
    let mask = next_max(arm64e) << NEXT_SHIFT;
    (word & !mask, (word & mask) >> NEXT_SHIFT)
}

/// Attach a checked stride count to a payload with its link cleared.
#[inline]
pub const fn join_link<const ARM: bool>(payload: u64, next: Stride<ARM>) -> u64 {
    payload | (next.0 << NEXT_SHIFT)
}

/// Why a pointer record cannot hold a rebase target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unfit {
    /// The target has bits between the format's low `bits` and its top byte.
    Offset { target: u64, bits: u32 },
    /// An authenticated slot has 32 bits for its target.
    Authenticated { target: u64 },
}

impl std::fmt::Display for Unfit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Offset { target, bits } => {
                write!(f, "chained rebase target {target:#x} does not fit the pointer format's {bits}-bit offset")
            }
            Self::Authenticated { target } => {
                write!(f, "authenticated chained rebase target {target:#x} does not fit 32 bits")
            }
        }
    }
}

impl From<Unfit> for bald_error::Diagnostic {
    #[cold]
    fn from(unfit: Unfit) -> Self {
        unsupported(unfit.to_string())
    }
}

/// Pack a fixup into its 64-bit slot value. `next` is a 4-byte stride.
///
/// ```text
///   rebase: target:36  high8:8  reserved:7  next:12  bind:1 (0)
///   bind:   ordinal:24 addend:8 reserved:19 next:12  bind:1 (1)
/// ```
pub fn pack(kind: PreparedFixupKind, next: Stride<false>) -> Result<u64, Unfit> {
    Ok(match kind {
        // `high8` is not padding: the format splits a rebase target into 36
        // low bits and the TOP BYTE, because a pointer may carry a tag there.
        // libc++ puts one in `type_info::__type_name` to mark a name as
        // non-unique, and dropping it makes `typeid(a) == typeid(b)` compare
        // pointers where it should compare strings — which aborts gmock's
        // checked downcast and, before that, silently changes what RTTI means.
        PreparedFixupKind::Rebase { target } => {
            let high8 = (target >> 56) & 0xFF;
            rebase_target_fits::<36>(target)?;
            (target & 0xF_FFFF_FFFF) | (high8 << 36) | (next.0 << 51)
        }
        PreparedFixupKind::Bind { record, addend } => {
            // `cast_unsigned` preserves the two's-complement bit pattern; the
            // mask selects the signed/unsigned inline field used by dyld.
            let a = addend.cast_unsigned() & 0xFF;
            (u64::from(record.raw()) & 0xFF_FFFF) | (a << 24) | (next.0 << 51) | (1 << 63)
        }
    })
}

/// A rebase target is a runtime offset with `BITS` low bits and, outside
/// an authenticated slot, a top-byte tag: anything between is lost, as for
/// a pointer below the image base, whose offset wraps.
fn rebase_target_fits<const BITS: u32>(target: u64) -> Result<(), Unfit> {
    let between = target & ((1 << 56) - 1);
    if between >> BITS != 0 {
        return Err(Unfit::Offset { target, bits: BITS });
    }
    Ok(())
}

/// The arm64e layouts. Different from the plain 64-bit ones in every field
/// that matters: `next` is 11 bits rather than 12, `bind` moves to bit 62 to
/// make room for `auth` at 63, and an authenticated slot spends its upper half
/// on the key and discriminator instead of on the target or the addend.
pub fn pack_arm64e(kind: PreparedFixupKind, auth: Option<Auth>, next: Stride<true>) -> Result<u64, Unfit> {
    let tail = (next.0 << 51) | ((matches!(kind, PreparedFixupKind::Bind { .. }) as u64) << 62);
    Ok(match (kind, auth) {
        // arm64e keeps 43 low bits and the same top byte, at 43.
        (PreparedFixupKind::Rebase { target }, None) => {
            let high8 = (target >> 56) & 0xFF;
            rebase_target_fits::<43>(target)?;
            (target & 0x7FF_FFFF_FFFF) | (high8 << 43) | tail
        }
        (PreparedFixupKind::Bind { record, addend }, None) => {
            let a = addend.cast_unsigned() & 0x7_FFFF;
            (u64::from(record.raw()) & 0xFF_FFFF) | (a << 32) | tail
        }
        // 32 bits of target and no top byte: dyld signs the pointer, and
        // the signature takes the bits a tag would.
        (PreparedFixupKind::Rebase { target }, Some(au)) => {
            if target >> 32 != 0 {
                return Err(Unfit::Authenticated { target });
            }
            target | auth_bits(au) | tail
        }
        // An authenticated bind has no addend field: the space is the
        // discriminator. dyld signs whatever the symbol resolves to.
        (PreparedFixupKind::Bind { record, .. }, Some(au)) => {
            (u64::from(record.raw()) & 0xFF_FFFF) | auth_bits(au) | tail
        }
    })
}

/// An authenticated arm64e slot's upper half: discriminator, address
/// diversity, key, and the `auth` bit.
fn auth_bits(au: Auth) -> u64 {
    ((au.diversity as u64) << 32) | ((au.addr_div as u64) << 48) | ((au.key as u64 & 3) << 49) | (1 << 63)
}

pub fn inline_bind_addend_fits(arm64e: bool, auth: Option<Auth>, addend: i64) -> bool {
    if !arm64e {
        return (0..=0xff).contains(&addend);
    }
    if auth.is_some() {
        return addend == 0;
    }
    (-(1 << 18)..(1 << 18)).contains(&addend)
}

/// Read the signing scheme out of an ARM64_RELOC_AUTHENTICATED_POINTER field.
///
/// The slot arrives carrying the scheme in its top half and the addend in its
/// bottom: bits 0..31 the addend, 32..47 the discriminator, 48
/// address-diversity, 49..50 the key. None of it survives into the image —
/// the chained record replaces the whole word — so it has to be lifted out of
/// the INPUT before relocation overwrites the slot.
pub fn decode_auth(field: u64) -> (Auth, i64) {
    (
        Auth {
            key: ((field >> 49) & 3) as u8,
            diversity: ((field >> 32) & 0xFFFF) as u16,
            addr_div: (field >> 48) & 1 == 1,
        },
        i64::from(((field & 0xFFFF_FFFF) as u32).cast_signed()),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_ordinals_keep_their_twos_complement_bits() {
        use super::imports::{ImportFormat, ImportRow, put_import};
        let encoded = |format, ordinal| {
            let mut out = Vec::new();
            put_import(&mut out, format, ImportRow { ordinal, weak: false, name_offset: 0, addend: 0 });
            out
        };
        assert_eq!(encoded(ImportFormat::Plain, -1), [0xff, 0, 0, 0]);
        assert_eq!(encoded(ImportFormat::Addend, -15), [0xf1, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(encoded(ImportFormat::Wide, -1)[..4], [0xff, 0xff, 0, 0]);
        assert_eq!(encoded(ImportFormat::Wide, -15)[..4], [0xf1, 0xff, 0, 0]);
    }

    #[test]
    fn arm64e_binds_carry_a_24_bit_ordinal() {
        let bind = PreparedFixupKind::Bind { record: ImportRecordId::new(0x12_3456), addend: 0 };
        let auth = Some(Auth::default());
        assert_eq!(pack_arm64e(bind, None, Stride::END).unwrap() & 0xFFFF_FFFF, 0x12_3456);
        assert_eq!(pack_arm64e(bind, auth, Stride::END).unwrap() & 0xFFFF_FFFF, 0x12_3456);
    }

    #[test]
    fn rebase_targets_must_fit_their_field() {
        let rebase = |target| PreparedFixupKind::Rebase { target };
        // The top byte travels as high8; the bits between have no field.
        let tagged = 0xab00_0000_0000_4000;
        assert_eq!(pack(rebase(tagged), Stride::END).unwrap(), 0xab << 36 | 0x4000);
        assert!(pack(rebase(1 << 36), Stride::END).is_err());
        // A pointer below the image base: its offset wraps.
        assert!(pack(rebase(0u64.wrapping_sub(8)), Stride::END).is_err());
        assert!(pack_arm64e(rebase(1 << 42), None, Stride::END).is_ok());
        assert!(pack_arm64e(rebase(1 << 43), None, Stride::END).is_err());
        let auth = Some(Auth::default());
        assert!(pack_arm64e(rebase(0xffff_ffff), auth, Stride::END).is_ok());
        assert!(pack_arm64e(rebase(1 << 32), auth, Stride::END).is_err());
        assert!(pack_arm64e(rebase(tagged), auth, Stride::END).is_err());
    }
}

#[test]
fn stride_limits() {
    assert!(Stride::<true>::checked(2048).is_none());
    assert!(Stride::<false>::checked(4096).is_none());
    assert_eq!(join_link(0, Stride::<false>::checked(2048).unwrap()), 1 << 62);
    assert_eq!(join_link(42, Stride::<true>::END), 42);
}
