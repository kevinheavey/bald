//! Records of the table that lists what an image's chains bind to.

use crate::{DYLD_CHAINED_IMPORT, DYLD_CHAINED_IMPORT_ADDEND, DYLD_CHAINED_IMPORT_ADDEND64};

/// How a table stores its records, from narrowest to widest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum ImportFormat {
    Plain = DYLD_CHAINED_IMPORT,
    Addend = DYLD_CHAINED_IMPORT_ADDEND,
    Wide = DYLD_CHAINED_IMPORT_ADDEND64,
}

/// One record: what a pointer binds to, and the name's place in the strings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImportRow {
    pub ordinal: i64,
    pub weak: bool,
    pub name_offset: u32,
    pub addend: i64,
}

impl ImportFormat {
    pub fn parse(raw: u32) -> Option<Self> {
        match raw {
            DYLD_CHAINED_IMPORT => Some(Self::Plain),
            DYLD_CHAINED_IMPORT_ADDEND => Some(Self::Addend),
            DYLD_CHAINED_IMPORT_ADDEND64 => Some(Self::Wide),
            _ => None,
        }
    }

    pub fn raw(self) -> u32 {
        match self {
            Self::Plain => DYLD_CHAINED_IMPORT,
            Self::Addend => DYLD_CHAINED_IMPORT_ADDEND,
            Self::Wide => DYLD_CHAINED_IMPORT_ADDEND64,
        }
    }

    /// Bytes in a record.
    pub fn width(self) -> usize {
        match self {
            Self::Plain => 4,
            Self::Addend => 8,
            Self::Wide => 16,
        }
    }

    /// The narrowest format no narrower than `self` that can hold every row.
    pub fn widen(self, rows: &[ImportRow]) -> Self {
        let mut format = self;
        for row in rows {
            format = match format {
                Self::Wide => return Self::Wide,
                _ if row.ordinal < -15
                    || row.ordinal > 240
                    || row.name_offset > 0x7f_ffff
                    || row.addend < -(1 << 31)
                    || row.addend >= 1 << 31 =>
                {
                    return Self::Wide;
                }
                Self::Plain if row.addend == 0 => Self::Plain,
                Self::Plain | Self::Addend => Self::Addend,
            };
        }
        format
    }
}

/// Append `row`, which `format` can hold.
#[inline]
pub fn put_import(out: &mut Vec<u8>, format: ImportFormat, row: ImportRow) {
    match format {
        ImportFormat::Wide => {
            let field = (row.ordinal.cast_unsigned() & 0xffff)
                | (u64::from(row.weak) << 16)
                | (u64::from(row.name_offset) << 32);
            out.extend_from_slice(&field.to_le_bytes());
            out.extend_from_slice(&row.addend.cast_unsigned().to_le_bytes());
        }
        ImportFormat::Plain | ImportFormat::Addend => {
            let ordinal = (row.ordinal.cast_unsigned() & 0xff) as u32;
            let field = ordinal | (u32::from(row.weak) << 8) | (row.name_offset << 9);
            out.extend_from_slice(&field.to_le_bytes());
            if matches!(format, ImportFormat::Addend) {
                out.extend_from_slice(&(row.addend.cast_unsigned() as u32).to_le_bytes());
            }
        }
    }
}
