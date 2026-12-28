//! The MSVC instrumentation runtime reads two external symbols supplied
//! by the linker. Keep them in a separate contribution, outside the iobj.
use anyhow::{Context, Result, ensure};
use bald_process_lifetime::child;
use std::path::Path;

const INFO_SIZE: usize = 288;
const VERSION_44: &[u8] = b"POGO\x2c\0\0\0";

pub fn check_path(database: &Path, other: &Path) -> Result<()> {
    let other = std::path::absolute(other)?;
    ensure!(
        !database.as_os_str().eq_ignore_ascii_case(other.as_os_str()),
        "profile database conflicts with {}",
        other.display()
    );
    Ok(())
}

fn header(par: &bald_par::Par, reader: &bald_pdb_msf::msf::Reader<'_>, machine: u16) -> Result<Vec<u8>> {
    let info = reader.stream(par, 6)?.context("missing MSVC PGD info")?;
    ensure!(
        info.len() == INFO_SIZE && info.starts_with(VERSION_44) && info[12..16] == u32::from(machine).to_le_bytes(),
        "unsupported MSVC PGD info"
    );
    Ok(info)
}

// Check for merged data before C2 can open the database exclusively.
pub fn merge(par: &bald_par::Par, database: &Path, machine: u16) -> Result<()> {
    ensure!(database.is_file(), "missing MSVC profile database {}", database.display());
    let dll = bald_c2_toolset::compiler(machine)?;
    ensure!(dll.is_absolute(), "expected an absolute MSVC compiler path");
    let tool = dll.with_file_name("pgomgr.exe");
    let mut cmd = std::process::Command::new(&tool);
    let dir = database.parent().context("missing MSVC profile directory")?;
    cmd.current_dir(dir).arg("/merge").arg(database);
    let output = child::output(&mut cmd).with_context(|| format!("starting {}", tool.display()))?;
    ensure!(
        output.status.success(),
        "merging MSVC execution counts failed: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let bytes = std::fs::read(database).with_context(|| format!("reading {}", database.display()))?;
    let info = header(par, &bald_pdb_msf::msf::Reader::new(&bytes)?, machine)?;
    ensure!(info[19] & 0x10 == 0, "no execution counts merged into {}", database.display());
    Ok(())
}

pub fn contribution(par: &bald_par::Par, database: &Path, machine: u16, memory: [Option<u32>; 2]) -> Result<Vec<u8>> {
    let bytes = std::fs::read(database).with_context(|| format!("reading {}", database.display()))?;
    let reader = bald_pdb_msf::msf::Reader::new(&bytes)?;
    let mut info = header(par, &reader, machine)?;
    let name = database.file_stem().and_then(|s| s.to_str()).context("missing MSVC profile name")?;
    ensure!(name.is_ascii(), "MSVC profile training requires an ASCII database name");
    let counts = reader.stream(par, 9)?.context("missing MSVC PGD counter table")?;
    append_counters(&mut info, &counts)?;
    if memory != [None, None] {
        // LINK stores MEMMIN and MEMMAX in the version 44 header in both
        // the database and the runtime record. Only modify the two fields.
        use std::io::{Seek, SeekFrom, Write};
        reader.unaliased().context("aliased MSVC PGD pages")?;
        let runs = reader.stream_runs(6).context("missing PGD header")?;
        let [(start, INFO_SIZE)] = runs.as_slice() else { anyhow::bail!("fragmented PGD header") };
        let mut file = std::fs::OpenOptions::new().write(true).open(database)?;
        for (offset, size) in [80, 284].into_iter().zip(memory) {
            if let Some(size) = size {
                let field = size.to_le_bytes();
                info[offset..offset + 4].copy_from_slice(&field);
                file.seek(SeekFrom::Start((start + offset) as u64))?;
                file.write_all(&field)?;
            }
        }
    }
    object(&info, name, machine)
}

// MSVC 14.44 embeds one table from stream 9 after the version 44 header.
// The table has eight-byte entries padded in groups of sixteen. A truncated
// table can leave pgort waiting indefinitely at process startup.
fn append_counters(info: &mut Vec<u8>, counts: &[u8]) -> Result<()> {
    let functions = u32::from_le_bytes(info[60..64].try_into()?) as usize;
    ensure!(
        !counts.is_empty() && counts.len().is_multiple_of(128) && counts.len() / 8 >= functions,
        "invalid MSVC PGD counter table"
    );
    info[56..60].copy_from_slice(&1u32.to_le_bytes());
    info.extend_from_slice(&1u64.to_le_bytes());
    info.extend_from_slice(counts);
    Ok(())
}

fn object(info: &[u8], name: &str, machine: u16) -> Result<Vec<u8>> {
    // COFF with one read-only, eight-byte aligned data section.
    let mut bytes = vec![0; 60];
    bytes[..2].copy_from_slice(&machine.to_le_bytes());
    bytes[2] = 1;
    bytes[12] = 2;
    bytes[20..26].copy_from_slice(b".rdata");
    bytes[40] = 60;
    bytes[56..60].copy_from_slice(&0x40400040u32.to_le_bytes());
    bytes.extend_from_slice(info);
    bytes.extend_from_slice(name.as_bytes());
    bytes.push(0);
    let end = u32::try_from(bytes.len())?;
    bytes[8..12].copy_from_slice(&end.to_le_bytes());
    bytes[36..40].copy_from_slice(&(end - 60).to_le_bytes());
    if machine == 0x14c {
        // This data-only i386 object has no handlers. Mark it SafeSEH
        // compatible without changing the checks on the actual C2 code.
        bytes[12] = 3;
        bytes.extend_from_slice(b"@feat.00");
        bytes.extend_from_slice(&1u32.to_le_bytes());
        bytes.extend_from_slice(&(-1i16).to_le_bytes());
        bytes.extend_from_slice(&[0, 0, 3, 0]);
    }
    // Both external names use long-name entries in the COFF string table.
    let mut strings = vec![0; 4];
    for (symbol, value) in [("__PogoPGDInfo", 0), ("__PogoBaseFilename", u32::try_from(info.len())?)] {
        bytes.extend_from_slice(&[0; 4]);
        bytes.extend_from_slice(&u32::try_from(strings.len())?.to_le_bytes());
        bytes.extend_from_slice(&value.to_le_bytes());
        bytes.extend_from_slice(&[1, 0, 0, 0, 2, 0]);
        strings.extend_from_slice(symbol.as_bytes());
        strings.push(0);
    }
    let size = u32::try_from(strings.len())?;
    strings[..4].copy_from_slice(&size.to_le_bytes());
    bytes.extend_from_slice(&strings);
    Ok(bytes)
}

#[test]
fn runtime_record_retains_the_entire_counter_table() {
    let mut info = vec![0; INFO_SIZE];
    info[60] = 66;
    for size in [0, 128, 512, 639] {
        assert!(append_counters(&mut info, &vec![0; size]).is_err());
    }
    append_counters(&mut info, &[7; 640]).unwrap();
    assert_eq!(info.len(), 936);
    let bytes = object(&info, "Training Data", 0x8664).unwrap();
    assert_eq!(&bytes[60 + 296..60 + 936], &[7; 640]);
    assert_eq!(&bytes[60 + 936..60 + 950], b"Training Data\0");
}

#[test]
fn profile_object_matches_the_target_and_marks_i386_data_safe() {
    for machine in [0x14c, 0x8664, 0xaa64] {
        let bytes = object(&[0; 424], "test", machine).unwrap();
        assert_eq!(&bytes[..2], &machine.to_le_bytes());
        assert_eq!(bytes[12], if machine == 0x14c { 3 } else { 2 });
        let offset = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
        if machine == 0x14c {
            assert_eq!(&bytes[offset..offset + 8], b"@feat.00");
            assert_eq!(&bytes[offset + 8..offset + 14], &[1, 0, 0, 0, 255, 255]);
        }
    }
}
