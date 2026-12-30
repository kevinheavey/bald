//! Record strides for the module, function and data tables in generated.ipdb.
//! Strides changed twice under 0x41f. Field offsets used by groups stayed fixed.
use anyhow::{Context, Result, ensure};
use bald_codeview_types::u32_at;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64 as X64, IMAGE_FILE_MACHINE_ARM64 as ARM64, IMAGE_FILE_MACHINE_I386 as X86,
};
use std::slice::ChunksExact;

#[derive(Debug)]
pub(super) struct UnknownLayout(String);
impl std::fmt::Display for UnknownLayout {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

pub(super) struct Tables<'a> {
    pub modules: ChunksExact<'a, u8>,
    pub functions: ChunksExact<'a, u8>,
    pub data: ChunksExact<'a, u8>,
}

// Each descriptor contains a self-relative offset and a record count.
// Check the next descriptor too. A wrong stride can stay in bounds while
// silently mapping a function to another module's debug information.
fn table(db: &[u8], at: usize, stride: usize) -> Result<ChunksExact<'_, u8>> {
    let start = at.checked_add(u32_at(db, at)? as usize).context("invalid IPDB table offset")?;
    let len = (u32_at(db, at + 4)? as usize).checked_mul(stride).context("invalid IPDB table size")?;
    let next = (at + 8).checked_add(u32_at(db, at + 8)? as usize).context("invalid IPDB table end")?;
    let body = db.get(start..next).context("truncated IPDB table")?;
    ensure!(len.checked_next_multiple_of(16) == Some(body.len()), "unexpected IPDB record layout");
    Ok(body[..len].chunks_exact(stride))
}

pub(super) fn tables(db: &[u8], machine: u16) -> Result<Tables<'_>> {
    ensure!(u32_at(db, 0)? == 0x7f512e48, "invalid LTCG IPDB signature");
    let format = u32_at(db, 4)?;
    let major = u32_at(db, 12)?;
    let minor = u32_at(db, 16)?;
    let (at, module, function, data) = match (machine, format, major, minor) {
        // VS 2017 LINK packs the version into two DWORDs instead of four.
        (X64, 0x41b, 19, 0x69ae0000) => (0x2c, 40, 208, 44),
        (X64 | X86, 0x41f, 19, 29..=44) => (0x30, 56, 280, 44),
        (ARM64, 0x41f, 19, 29..=40) | (0xa641, 0x41f, 19, 40) => (0x30, 56, 280, 48),
        (ARM64, 0x41f, 19, 41..=44 | 50) | (0xa641, 0x41f, 19, 41..=44) => (0x30, 60, 280, 48),
        (X64 | X86, 0x41f, 19, 50) => (0x30, 60, 280, 44),
        (X86, 0x41f, 19, 51) => (0x30, 56, 296, 48),
        (X64, 0x41f, 19, 51) => (0x30, 60, 296, 48),
        (ARM64, 0x41f, 19, 51) => (0x30, 64, 296, 48),
        (X86, 0x420, 19, 53) => (0x30, 56, 328, 48),
        (X64, 0x420, 19, 52 | 53) | (X86, 0x420, 19, 52) => (0x30, 60, 328, 48),
        (ARM64, 0x420, 19, 52 | 53) | (0xa641, 0x420, 19, 52) => (0x30, 64, 328, 48),
        _ => {
            let msg =
                format!("unsupported LTCG IPDB format {format:#x} from MSVC {major}.{minor} for machine {machine:#x}");
            return Err(anyhow::Error::msg(UnknownLayout(msg)));
        }
    };
    Ok(Tables {
        modules: table(db, at, module)?,
        functions: table(db, at + 8, function)?,
        data: table(db, at + 16, data)?,
    })
}

#[cfg(test)]
mod tests {
    use super::{ARM64, X64, X86, tables};
    use crate::put;

    // Sizes and offsets from a link of 17 modules with 18 function and
    // 24 data records. Use the measured offsets independently of the parser.
    fn sample(format: u32, minor: u32, starts: [usize; 4]) -> Vec<u8> {
        let mut db = vec![0; starts[3]];
        put(&mut db, 0, 0x7f512e48);
        put(&mut db, 4, format);
        put(&mut db, 12, 19);
        put(&mut db, 16, minor);
        let mut at = if format == 0x41b { 0x2c } else { 0x30 };
        for (start, count) in starts.into_iter().zip([17, 18, 24, 0]) {
            put(&mut db, at, (start - at) as u32);
            put(&mut db, at + 4, count);
            at += 8;
        }
        db
    }

    #[test]
    fn versioned_strides() {
        for (format, minor, offsets, sizes) in [
            (0x41b, 0x69ae0000, [176, 864, 4608, 5664], [40, 208, 44]),
            (0x41f, 29, [176, 1136, 6176, 7232], [56, 280, 44]),
            (0x41f, 44, [176, 1136, 6176, 7232], [56, 280, 44]),
            (0x41f, 50, [176, 1200, 6240, 7296], [60, 280, 44]),
            (0x41f, 51, [176, 1200, 6528, 7680], [60, 296, 48]),
            (0x420, 52, [176, 1200, 7104, 8256], [60, 328, 48]),
            (0x420, 53, [176, 1200, 7104, 8256], [60, 328, 48]),
        ] {
            let db = sample(format, minor, offsets);
            let t = tables(&db, X64).unwrap();
            for ((mut records, size), count) in
                [t.modules, t.functions, t.data].into_iter().zip(sizes).zip([17, 18, 24])
            {
                assert_eq!(records.len(), count);
                assert!(records.all(|record| record.len() == size));
            }
        }
    }

    #[test]
    fn cross_target_layouts() {
        // The module stride changed separately on x86 and ARM64,
        // including a change back to 56 bytes on 19.53 x86.
        for (machine, format, minor, offsets, sizes) in [
            (X86, 0x41f, 29, [176, 1136, 6176, 7232], [56, 280, 44]),
            (X86, 0x41f, 50, [176, 1200, 6240, 7296], [60, 280, 44]),
            (X86, 0x41f, 51, [176, 1136, 6464, 7616], [56, 296, 48]),
            (X86, 0x420, 52, [176, 1200, 7104, 8256], [60, 328, 48]),
            (X86, 0x420, 53, [176, 1136, 7040, 8192], [56, 328, 48]),
            (0xa641, 0x41f, 40, [176, 1136, 6176, 7328], [56, 280, 48]),
            (ARM64, 0x41f, 40, [176, 1136, 6176, 7328], [56, 280, 48]),
            (ARM64, 0x41f, 41, [176, 1200, 6240, 7392], [60, 280, 48]),
            (ARM64, 0x41f, 51, [176, 1264, 6592, 7744], [64, 296, 48]),
            (ARM64, 0x420, 53, [176, 1264, 7168, 8320], [64, 328, 48]),
        ] {
            let db = sample(format, minor, offsets);
            let t = tables(&db, machine).unwrap();
            for (mut records, size) in [t.modules, t.functions, t.data].into_iter().zip(sizes) {
                assert_eq!(records.next().unwrap().len(), size);
            }
        }
    }

    #[test]
    fn reject_unverified_targets_and_inconsistent_tables() {
        let db = sample(0x41f, 50, [176, 1200, 6240, 7296]);
        for machine in [ARM64, 0xa641] {
            assert!(tables(&db, machine).is_err());
        }
        for (at, value) in [(4, 0x420), (16, 51), (16, 54), (0x30, u32::MAX), (0x34, u32::MAX), (0x38, 0)] {
            let mut invalid = db.clone();
            put(&mut invalid, at, value);
            assert!(tables(&invalid, X64).is_err());
        }
        assert!(tables(&db[..db.len() - 1], X64).is_err());
    }
}
