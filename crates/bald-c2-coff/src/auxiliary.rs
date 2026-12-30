//! Encoding of C2 auxiliary records. FILE, .bf/.ef and function
//! definition records describe source and line tables. On a release
//! link without type output there is no line table to reference.
//! Keep their slot counts so all following symbol indices stay valid.
use anyhow::{Result, ensure};

/// Return true for metadata that can be emitted with an empty payload.
/// Never elide the semantic fields of a weak alias or section definition.
#[inline]
pub fn metadata(primary: &mut [u8], section: u32, remaining: u32, aux: u32, omit_debug: bool) -> Result<bool> {
    let w = primary.len();
    ensure!(matches!(w, 18 | 20) && aux < remaining, "invalid C2 auxiliary count {aux}");
    primary[w - 1] = u8::try_from(aux)?;
    if aux == 0 {
        return Ok(false);
    }
    let storage = primary[w - 2];
    let function = u16::from_le_bytes(primary[w - 4..w - 2].try_into()?) & 0x30 == 0x20;
    let debug = match storage {
        103 => section == u32::MAX - 1 && primary.starts_with(b".file\0"),
        101 => aux == 1 && (primary.starts_with(b".bf\0") || primary.starts_with(b".ef\0")),
        2 | 3 if function => aux == 1 && (1..=i32::MAX as u32).contains(&section),
        _ => {
            ensure!(aux == 1, "unsupported C2 auxiliary count {aux} for COFF class {storage}");
            return Ok(false);
        }
    };
    ensure!(
        debug && omit_debug,
        "unsupported C2 debug auxiliary for COFF class {storage}, use Microsoft LINK for this input"
    );
    Ok(true)
}

pub fn section(
    size: u32,
    relocations: [u8; 2],
    checksum: u32,
    associated: u32,
    selection: u32,
    count: u32,
) -> Result<[u8; 20]> {
    let mut record = [0; 20];
    record[..4].copy_from_slice(&size.to_le_bytes());
    record[4..6].copy_from_slice(&relocations);
    record[8..12].copy_from_slice(&checksum.to_le_bytes());
    record[12..14].copy_from_slice(&(associated as u16).to_le_bytes());
    record[16..18].copy_from_slice(&((associated >> 16) as u16).to_le_bytes());
    record[14] = u8::try_from(selection)?;
    ensure!(selection != 5 || (1..=count).contains(&associated), "invalid associative COMDAT");
    Ok(record)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn file_chains_and_line_metadata_preserve_slot_counts() {
        for width in [18, 20] {
            let mut record = vec![0; width];
            record[..5].copy_from_slice(b".file");
            record[width - 2] = 103;
            assert!(metadata(&mut record, u32::MAX - 1, 5, 3, true).unwrap());
            assert_eq!(record[width - 1], 3);
            assert!(metadata(&mut record, u32::MAX - 1, 5, 3, false).is_err());
            assert!(metadata(&mut record, u32::MAX - 1, 3, 3, true).is_err());
            assert!(metadata(&mut record, u32::MAX - 1, 300, 256, true).is_err());
            record[width - 2] = 105;
            assert!(metadata(&mut record, 0, 5, 2, true).is_err());
            assert!(!metadata(&mut record, 0, 5, 1, true).unwrap());
            record[width - 2] = 2;
            record[width - 4] = 0x20;
            assert!(metadata(&mut record, 4, 5, 1, true).unwrap());
            record[width - 2] = 101;
            record[..5].copy_from_slice(b".bf\0\0");
            assert!(metadata(&mut record, 4, 5, 1, true).unwrap());
        }
    }
    #[test]
    fn extended_comdat_parent() {
        let aux = section(12, [255; 2], 42, 0x10002, 5, 0x10002).unwrap();
        assert_eq!(&aux[12..18], &[2, 0, 5, 0, 1, 0]);
        assert!(section(12, [255; 2], 42, 0x10002, 5, 2).is_err());
    }
}
