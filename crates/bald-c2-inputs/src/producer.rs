//! C2 can terminate its caller for incompatible /GL inputs. Inspect the
//! producer record of selected units in memory before handing them to C2.
//! Never interpret the compiler path embedded in .drectve.
use crate::Unit;
use anyhow::{Context, Result, ensure};

fn section<'a>(object: &'a [u8], name: &[u8; 8]) -> Option<&'a [u8]> {
    // Anonymous COFF header, then a second COFF header with section offsets
    // relative to the payload.
    let body = object.get(32..)?;
    let count = u16::from_le_bytes(body.get(2..4)?.try_into().ok()?) as usize;
    let optional = u16::from_le_bytes(body.get(16..18)?.try_into().ok()?) as usize;
    let headers = body.get(20 + optional..)?.get(..count * 40)?;
    let section = headers.as_chunks::<40>().0.iter().find(|s| &s[..8] == name)?;
    let size = u32::from_le_bytes(section[16..20].try_into().ok()?) as usize;
    let offset = u32::from_le_bytes(section[20..24].try_into().ok()?) as usize;
    body.get(offset..)?.get(..size)
}

fn producer(object: &[u8]) -> Option<[u16; 4]> {
    let record = section(object, b".cil$gl\0")?.get(..22)?;
    if record[0] != 0x11 || record[12..16] != [0x32, 3, 0, 0] || record[18] != 0x80 {
        return None;
    }
    Some([record[16].into(), record[17].into(), u16::from_le_bytes([record[19], record[20]]), record[21].into()])
}

// A type server (LF_TYPESERVER2) replaces the embedded type stream.
// Skip PDB initialization only for a recognized C13 prefix followed by
// a short, local first type record. Long lengths and unfamiliar layouts
// take the same conservative path as an external PDB.
fn embedded_types(data: &[u8]) -> bool {
    let [12, 0 | 1, 10, 0, 3, 4, 4, 0, 0, 0, 11, size, lo, hi, ..] = data else { return false };
    (2..128).contains(size)
        && data.len() >= 12 + usize::from(*size)
        && matches!(u16::from_le_bytes([*lo, *hi]), 0x1001 | 0x1002 | 0x1201 | 0x1504 | 0x1505 | 0x1509)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeSource {
    Embedded,
    Server([u8; 16]),
    Unknown,
}

/// CVTCIL sessions can contend for a compiler PDB. Only inspect the
/// type-server GUID. Paths in the input never select files for the driver.
pub fn type_source(object: &[u8]) -> TypeSource {
    let Some(data) = section(object, b".cil$db\0") else { return TypeSource::Unknown };
    if embedded_types(data) {
        return TypeSource::Embedded;
    }
    match server(data) {
        Some(bytes) => TypeSource::Server(bytes[..16].try_into().unwrap()),
        None => TypeSource::Unknown,
    }
}

/// Only a recognized producer can identify an external cache dependency.
pub fn compiler_pdb(object: &[u8]) -> Option<&str> {
    producer(object)?;
    let name = &server(section(object, b".cil$db\0")?)?[20..];
    std::str::from_utf8(&name[..name.iter().position(|&b| b == 0)?]).ok()
}

fn server(data: &[u8]) -> Option<&[u8]> {
    let [12, 0 | 1, 10, 0, 3, 4, 4, 0, 0, 0, 11, rest @ ..] = data else { return None };
    let (size, rest) = match rest {
        [n @ 0..=127, tail @ ..] => (usize::from(*n), tail),
        [0x80, lo, hi, tail @ ..] => (usize::from(u16::from_le_bytes([*lo, *hi])), tail),
        _ => return None,
    };
    let [0x15, 0x15, record @ ..] = rest.get(..size)? else { return None };
    record.get(20..)?.contains(&0).then_some(record)
}

impl Unit {
    /// Check the selected member and report whether it may need the PDB service.
    pub fn check_producer(&self, input: &[u8], expected: [u16; 4]) -> Result<bool> {
        let bytes = input
            .get(self.offset as usize..)
            .and_then(|b| b.get(..self.size as usize))
            .context("invalid /GL member range")?;
        let size = bytes.get(28..32).context("truncated /GL input")?;
        ensure!(u32::from_le_bytes(size.try_into()?) as usize == bytes.len() - 32, "invalid /GL payload size");
        let Some(version) = producer(bytes) else { return Ok(true) };
        let [a, b, c, d] = version;
        let [w, x, y, z] = expected;
        ensure!(
            version == expected,
            "incompatible /GL input {} at offset {} built by {a}.{b}.{c}.{d}, selected C2 is {w}.{x}.{y}.{z}",
            self.input,
            self.offset
        );
        Ok(!section(bytes, b".cil$db\0").is_some_and(embedded_types))
    }
}

#[cfg(test)]
mod tests {
    use super::{Unit, producer};

    #[test]
    fn only_known_embedded_records_can_skip_the_type_server() {
        let mut bytes = [12, 0, 10, 0, 3, 4, 4, 0, 0, 0, 11, 6, 1, 18, 0, 0, 0, 0];
        assert!(super::embedded_types(&bytes));
        for n in 0..bytes.len() {
            assert!(!super::embedded_types(&bytes[..n]));
        }
        bytes[12..14].copy_from_slice(&0x1515u16.to_le_bytes());
        assert!(!super::embedded_types(&bytes));
        bytes[12..14].copy_from_slice(&0x1509u16.to_le_bytes());
        assert!(super::embedded_types(&bytes));
        bytes[11] = 0x80;
        assert!(!super::embedded_types(&bytes));
    }

    #[test]
    fn checks_the_member_range_and_version_before_codegen() {
        let mut data = vec![0u8; 64 + 32 + 60 + 22];
        data[64 + 28] = 82;
        let body = &mut data[64 + 32..];
        body[2] = 1;
        body[20..28].copy_from_slice(b".cil$gl\0");
        body[36] = 22;
        body[40] = 60;
        body[60] = 0x11;
        body[72..82].copy_from_slice(&[0x32, 3, 0, 0, 19, 44, 0x80, 0x9e, 0x89, 0]);
        for end in 64..data.len() {
            assert_eq!(producer(&data[64..end]), None);
        }
        let unit = Unit { offset: 64, size: 114, ..Unit::default() };
        unit.check_producer(&data, [19, 44, 35230, 0]).unwrap();
        assert!(unit.check_producer(&data, [19, 50, 35741, 0]).is_err());
        data[64 + 28] = 81;
        assert!(unit.check_producer(&data, [19, 44, 35230, 0]).is_err());
        assert!(unit.check_producer(&data[..90], [19, 44, 35230, 0]).is_err());
    }
}
