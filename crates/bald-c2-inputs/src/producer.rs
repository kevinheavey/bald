//! C2 can terminate its caller for incompatible /GL inputs. Inspect the
//! producer record of selected units in memory before handing them to C2.
//! Never interpret the compiler path embedded in .drectve.
use crate::Unit;
use anyhow::{Context, Result, ensure};

fn producer(object: &[u8]) -> Option<[u16; 4]> {
    // Anonymous COFF header, then a second COFF header with section offsets
    // relative to the payload. Recognize only the observed .cil$gl format.
    let body = object.get(32..)?;
    let count = u16::from_le_bytes(body.get(2..4)?.try_into().ok()?) as usize;
    let optional = u16::from_le_bytes(body.get(16..18)?.try_into().ok()?) as usize;
    let headers = body.get(20 + optional..)?.get(..count * 40)?;
    let section = headers.as_chunks::<40>().0.iter().find(|s| &s[..8] == b".cil$gl\0")?;
    let size = u32::from_le_bytes(section[16..20].try_into().ok()?) as usize;
    let offset = u32::from_le_bytes(section[20..24].try_into().ok()?) as usize;
    let record = body.get(offset..)?.get(..size)?.get(..22)?;
    if record[0] != 0x11 || record[12..16] != [0x32, 3, 0, 0] || record[18] != 0x80 {
        return None;
    }
    Some([record[16].into(), record[17].into(), u16::from_le_bytes([record[19], record[20]]), record[21].into()])
}

impl Unit {
    pub fn check_producer(&self, input: &[u8], expected: [u16; 4]) -> Result<()> {
        let bytes = input
            .get(self.offset as usize..)
            .and_then(|b| b.get(..self.size as usize))
            .context("invalid /GL member range")?;
        let size = bytes.get(28..32).context("truncated /GL input")?;
        ensure!(u32::from_le_bytes(size.try_into()?) as usize == bytes.len() - 32, "invalid /GL payload size");
        if let Some(version) = producer(bytes) {
            let [a, b, c, d] = version;
            let [w, x, y, z] = expected;
            ensure!(
                version == expected,
                "incompatible /GL input {} at offset {} built by {a}.{b}.{c}.{d}, selected C2 is {w}.{x}.{y}.{z}",
                self.input,
                self.offset
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Unit, producer};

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
