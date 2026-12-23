//! What each R_WASM relocation type may name, how it is stored and which
//! numbers it accepts. verification/aeneas/WasmField*.lean proves that this
//! agrees with the table of the Lean linker.
#![no_std]
#![forbid(unsafe_code)]

/// On-disk relocation storage. Signedness affects only the LEB payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RelocEncoding {
    Fixed32,
    Fixed64,
    Leb32,
    Leb64,
}
impl RelocEncoding {
    #[inline]
    pub fn for_kind(kind: u8) -> Self {
        match kind {
            2 | 5 | 8 | 9 | 13 | 23 | 26 => Self::Fixed32,
            16 | 19 | 22 | 27 => Self::Fixed64,
            14 | 15 | 17 | 18 | 24 | 25 => Self::Leb64,
            _ => Self::Leb32,
        }
    }
    #[inline]
    pub const fn width(self) -> usize {
        match self {
            Self::Fixed32 => 4,
            Self::Fixed64 => 8,
            Self::Leb32 => 5,
            Self::Leb64 => 10,
        }
    }
    /// wasm-ld writes the low half of a computed value to 32-bit fields.
    #[inline]
    pub fn truncate(self, value: u64) -> u64 {
        match self {
            Self::Fixed32 | Self::Leb32 => value & 0xffff_ffff,
            Self::Fixed64 | Self::Leb64 => value,
        }
    }
}

/// Whether a LEB field of this type is read as a signed number.
#[inline]
pub fn signed(kind: u8) -> bool {
    // Type indices also occur in signed heaptype/blocktype immediates.
    // Positive signed encodings are valid unsigned LEBs as well; this
    // preserves both forms when compression crosses the 63/64 boundary.
    matches!(kind, 1 | 4 | 6 | 11 | 12 | 15 | 17 | 18 | 21 | 24 | 25)
}

/// Whether a field holds a distance within this module: from the start of its
/// memory, its table or its thread-local block, or from the field itself.
/// Only a definition in the module has one.
#[inline]
pub fn module_relative(kind: u8) -> bool {
    matches!(kind, 11 | 12 | 17 | 21 | 23 | 24 | 25 | 27)
}

/// Fill in a field. A LEB field takes up all of its bytes.
#[inline]
pub fn write(kind: u8, field: &mut [u8], value: u64) -> Result<(), &'static str> {
    let encoding = RelocEncoding::for_kind(kind);
    if field.len() != encoding.width() {
        return Err("invalid relocation field width");
    }
    if encoding.truncate(value) != value {
        return Err("32-bit relocation overflow");
    }
    // Constant-length sources: copying `field.len()` bytes compiles to a
    // memmove call per relocation (2% of a ripgrep link's instructions).
    match encoding {
        RelocEncoding::Fixed32 => field.copy_from_slice(&(value as u32).to_le_bytes()),
        RelocEncoding::Fixed64 => field.copy_from_slice(&value.to_le_bytes()),
        RelocEncoding::Leb32 => {
            let sign = if signed(kind) && value & (1 << 31) != 0 { 0x70 } else { 0 };
            field.copy_from_slice(&[
                value as u8 | 0x80,
                (value >> 7) as u8 | 0x80,
                (value >> 14) as u8 | 0x80,
                (value >> 21) as u8 | 0x80,
                (value >> 28) as u8 | sign,
            ]);
        }
        RelocEncoding::Leb64 => {
            let sign = if signed(kind) && value & (1 << 63) != 0 { 0x7e } else { 0 };
            field.copy_from_slice(&[
                value as u8 | 0x80,
                (value >> 7) as u8 | 0x80,
                (value >> 14) as u8 | 0x80,
                (value >> 21) as u8 | 0x80,
                (value >> 28) as u8 | 0x80,
                (value >> 35) as u8 | 0x80,
                (value >> 42) as u8 | 0x80,
                (value >> 49) as u8 | 0x80,
                (value >> 56) as u8 | 0x80,
                (value >> 63) as u8 | sign,
            ]);
        }
    }
    Ok(())
}

/// [`write`] the low bits of `value` that the field has room for.
#[inline]
pub fn store(kind: u8, field: &mut [u8], value: u64) -> Result<(), &'static str> {
    write(kind, field, RelocEncoding::for_kind(kind).truncate(value))
}

/// A number read from a LEB field, of the signedness of its type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Number {
    Unsigned(u64),
    Signed(i64),
}
impl Number {
    /// The number modulo 2^64.
    #[inline]
    pub fn bits(self) -> u64 {
        match self {
            Self::Unsigned(value) => value,
            Self::Signed(value) => value as u64,
        }
    }
}

/// Read a LEB field that takes up all of its bytes, as [`write`] leaves it.
/// `None` for a fixed-width type, a shorter number or one out of range.
#[inline]
pub fn read_leb(kind: u8, field: &[u8]) -> Option<Number> {
    match RelocEncoding::for_kind(kind) {
        RelocEncoding::Leb32 if field.len() == 5 => {
            let last = field[4];
            if field[0] & field[1] & field[2] & field[3] < 0x80 || last >= 0x80 {
                return None;
            }
            let value = u64::from(field[0] & 0x7f)
                | u64::from(field[1] & 0x7f) << 7
                | u64::from(field[2] & 0x7f) << 14
                | u64::from(field[3] & 0x7f) << 21
                | u64::from(last) << 28;
            if last < 8 {
                Some(if signed(kind) { Number::Signed(value as i64) } else { Number::Unsigned(value) })
            } else if signed(kind) {
                // The bits past the 32nd have to repeat the sign.
                if last >= 0x78 { Some(Number::Signed((value | !0x7_ffff_ffff) as i64)) } else { None }
            } else if last < 16 {
                Some(Number::Unsigned(value))
            } else {
                None
            }
        }
        RelocEncoding::Leb64 if field.len() == 10 => {
            let last = field[9];
            let most = field[0] & field[1] & field[2] & field[3] & field[4] & field[5] & field[6] & field[7] & field[8];
            if most < 0x80 || last != 0 && last != if signed(kind) { 0x7f } else { 1 } {
                return None;
            }
            let value = u64::from(field[0] & 0x7f)
                | u64::from(field[1] & 0x7f) << 7
                | u64::from(field[2] & 0x7f) << 14
                | u64::from(field[3] & 0x7f) << 21
                | u64::from(field[4] & 0x7f) << 28
                | u64::from(field[5] & 0x7f) << 35
                | u64::from(field[6] & 0x7f) << 42
                | u64::from(field[7] & 0x7f) << 49
                | u64::from(field[8] & 0x7f) << 56
                | u64::from(last & 1) << 63;
            Some(if signed(kind) { Number::Signed(value as i64) } else { Number::Unsigned(value) })
        }
        RelocEncoding::Fixed32 | RelocEncoding::Fixed64 | RelocEncoding::Leb32 | RelocEncoding::Leb64 => None,
    }
}

/// What a memory field stores for `address`, or `None` if it cannot.
///
/// Signed and fixed-width fields wrap modulo the address width, as in
/// wasm-ld: `i32.const arr-1200` may encode a negative offset. An unsigned
/// memarg offset cannot, and a 32-bit field cannot hold a wider memory64
/// address, so those values are out of range.
#[inline]
pub fn address(kind: u8, address: i128, limit: u64) -> Option<u64> {
    let fits = match kind {
        3 | 14 => (0..=i128::from(limit)).contains(&address),
        4 | 11 | 21 if limit > 0xffff_ffff => (-0x8000_0000..=0xffff_ffff).contains(&address),
        5 if limit > 0xffff_ffff => (0..=0xffff_ffff).contains(&address),
        _ => true,
    };
    if fits { Some(address as u64) } else { None }
}

/// What a field at `place` stores for its distance to `address`. The range
/// applies to the distance and not to the address.
#[inline]
pub fn distance(kind: u8, address: u64, place: u64, limit: u64) -> Option<u64> {
    let value = address.wrapping_sub(place);
    let signed = value as i64;
    if kind == 27 || limit <= 0xffff_ffff || (-0x8000_0000..=0xffff_ffff).contains(&signed) {
        Some(value)
    } else {
        None
    }
}

/// What a field stores for a slot of the function table. The code adds
/// `__table_base` to a relative one.
#[inline]
pub fn slot(kind: u8, slot: u64, table_base: u64) -> u64 {
    if matches!(kind, 12 | 24) { slot.wrapping_sub(table_base) } else { slot }
}

/// What a relocation names, which also decides its form in the object file.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operand {
    Function,
    Function32,
    Function64,
    Data32,
    Data64,
    Type,
    Global,
    Section32,
    Tag,
    Table,
}

/// The size of the addend in a relocation record.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Addend {
    Absent,
    Bits32,
    Bits64,
}

impl Operand {
    #[inline(always)]
    pub fn decode(kind: u8) -> Option<Self> {
        Some(match kind {
            0..=2 | 12 | 18 | 19 | 24 | 26 => Self::Function,
            8 => Self::Function32,
            22 => Self::Function64,
            3..=5 | 11 | 21 | 23 => Self::Data32,
            14..=17 | 25 | 27 => Self::Data64,
            6 => Self::Type,
            7 | 13 => Self::Global,
            9 => Self::Section32,
            10 => Self::Tag,
            20 => Self::Table,
            _ => return None,
        })
    }
    #[inline(always)]
    pub fn addend(self) -> Addend {
        match self {
            Self::Function32 | Self::Data32 | Self::Section32 => Addend::Bits32,
            Self::Function64 | Self::Data64 => Addend::Bits64,
            Self::Function | Self::Type | Self::Global | Self::Tag | Self::Table => Addend::Absent,
        }
    }
    /// Whether it can name a symbol of this kind. A type index names none.
    #[inline(always)]
    pub fn accepts(self, symbol: u8) -> bool {
        match self {
            Self::Type => false,
            Self::Function | Self::Function32 | Self::Function64 => symbol == 0,
            Self::Data32 | Self::Data64 => symbol == 1,
            Self::Global => symbol <= 2,
            Self::Section32 => symbol == 3,
            Self::Tag => symbol == 4,
            Self::Table => symbol == 5,
        }
    }
}

#[cfg(test)]
mod tests;
