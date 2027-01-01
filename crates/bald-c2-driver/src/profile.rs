//! The MSVC instrumentation runtime reads two external symbols supplied
//! by the linker. Keep them in a separate contribution, outside the iobj.
pub mod cache;
mod history;
mod linkinfo;

use anyhow::{Context, Result, ensure};
use bald_file_ranges::{FileRanges, Ranges};
use bald_pdb_msf::msf::Reader;
use bald_process_lifetime::child;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;

const INFO_SIZE: usize = 288;

pub fn check_paths(database: &Path) -> impl Fn(&Path) -> Result<()> + '_ {
    let meta = database.metadata().ok();
    let id = bald_output_stage::followed_identity(database).ok();
    let parent = database.parent().and_then(|p| p.canonicalize().ok());
    move |other| {
        let other = std::path::absolute(other)?;
        let equivalent = database.file_name().zip(other.file_name()).is_some_and(|(a, b)| a.eq_ignore_ascii_case(b))
            && parent.as_ref().is_some_and(|p| other.parent().and_then(|q| q.canonicalize().ok()).as_ref() == Some(p));
        let same_file = id.is_some()
            && meta.as_ref().is_some_and(|m| other.metadata().is_ok_and(|n| n.len() == m.len()))
            && bald_output_stage::followed_identity(&other).ok() == id;
        ensure!(
            !same_file && !equivalent && !database.as_os_str().eq_ignore_ascii_case(other.as_os_str()),
            "profile database conflicts with {}",
            other.display()
        );
        Ok(())
    }
}

fn header<T: Ranges + ?Sized>(file: &T, reader: &Reader<'_, T>, machine: u16) -> Result<(usize, [u8; INFO_SIZE])> {
    let runs = reader.stream_runs(6).context("missing MSVC PGD info")?;
    let &[(start, INFO_SIZE)] = runs.as_slice() else {
        anyhow::bail!("invalid MSVC PGD info size (expected {INFO_SIZE} bytes in a single extent)");
    };
    let info = file.array::<INFO_SIZE>(start).context("truncated MSVC PGD info")?;
    validate(&info, machine)?;
    Ok((start, info))
}

fn validate(info: &[u8; INFO_SIZE], machine: u16) -> Result<()> {
    ensure!(&info[..4] == b"POGO", "invalid MSVC PGD signature");
    let version = u32::from_le_bytes(info[4..8].try_into()?);
    ensure!(
        version == bald_msvc_profile::PGD_VERSION,
        "unsupported MSVC PGD version {version} (expected 44), retrain with matching tools"
    );
    // C2 uses ARM64X in EC databases even for a pure ARM64EC program.
    let target = if machine == 0xa641 { 0xa64e } else { machine };
    let actual = u32::from_le_bytes(info[12..16].try_into()?);
    ensure!(actual == u32::from(target), "MSVC PGD machine {actual:#x} does not match target {target:#x}");
    Ok(())
}

// Check for merged data before C2 can open the database exclusively.
pub fn merge(database: &Path, machine: u16) -> Result<()> {
    merge_if_needed(database, machine).map(|_| ())
}

/// Validate the profile and report whether we invoked pgomgr.
pub fn merge_if_needed(database: &Path, machine: u16) -> Result<bool> {
    merge_for_link(database, machine, None, [], None)
}

pub fn merge_for_link<'a>(
    database: &Path,
    machine: u16,
    command_line: Option<&[&str]>,
    inputs: impl IntoIterator<Item = &'a str>,
    base: Option<&Path>,
) -> Result<bool> {
    ensure!(database.is_file(), "missing MSVC profile database {}", database.display());
    let dir = database.parent().context("missing MSVC profile directory")?;
    let open = || FileRanges::open(database).with_context(|| format!("reading {}", database.display()));
    let file = open()?;
    let reader = Reader::from_ranges(&file)?;
    let (_, mut info) = header(&file, &reader, machine)?;
    if let Some(args) = command_line.filter(|args| bald_msvc_profile::needs_link_info(args)) {
        linkinfo::check(&file, &reader, args, inputs)?;
    }
    let needs_merge = history::all_merged(database, &file, &reader, &info, base).is_err();
    if needs_merge {
        // pgomgr needs exclusive access and may rewrite the MSF directory.
        drop(reader);
        drop(file);
        merge_counts(dir, database, machine)?;
        let file = open()?;
        (_, info) = header(&file, &Reader::from_ranges(&file)?, machine)?;
    }
    ensure!(info[19] & 0x10 == 0, "no execution counts merged into {}", database.display());
    Ok(needs_merge)
}

/// The native driver owns the host path. Only the Windows programs see
/// Wine's drive mapping, including when the companion runs in a staging dir.
pub fn compiler_path(path: &Path) -> Result<std::path::PathBuf> {
    ensure!(path.is_absolute(), "expected an absolute MSVC profile path");
    #[cfg(unix)]
    return bald_c2_artifacts::wine::Drives::current().windows(path).context("unmapped Wine profile path");
    #[cfg(not(unix))]
    Ok(path.to_owned())
}

fn merge_counts(dir: &Path, database: &Path, machine: u16) -> Result<()> {
    let dll = bald_c2_toolset::compiler(machine)?;
    #[cfg(unix)]
    let dll = bald_c2_artifacts::wine::Drives::current().host(&dll).context("unmapped Wine compiler path")?;
    ensure!(dll.is_absolute(), "expected an absolute MSVC compiler path");
    let tool = dll.with_file_name("pgomgr.exe");
    let mut cmd = if cfg!(windows) {
        std::process::Command::new(&tool)
    } else {
        let mut wine = std::process::Command::new("wine64");
        wine.arg(&tool);
        wine
    };
    cmd.current_dir(dir).arg("/merge").arg(compiler_path(database)?);
    let output = child::output(&mut cmd).with_context(|| format!("starting {}", tool.display()))?;
    ensure!(
        output.status.success(),
        "merging MSVC execution counts failed: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(())
}

pub fn contribution<'a>(
    par: &bald_par::Par,
    database: &Path,
    machine: u16,
    memory: [Option<u32>; 2],
    command_line: Option<&'a [&'a str]>,
    inputs: impl IntoIterator<Item = &'a str>,
) -> Result<Vec<u8>> {
    let name = database.file_stem().and_then(|s| s.to_str()).context("missing MSVC profile name")?;
    let mut options = std::fs::OpenOptions::new();
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        options.share_mode(1); // FILE_SHARE_READ
    }
    let mut file =
        options.read(true).write(true).open(database).with_context(|| format!("opening {}", database.display()))?;
    // SAFETY: C2 has finished writing this training output. We own the
    // PGD until publication and drop its mapping before any writes.
    let map = unsafe { memmap2::Mmap::map(&file) }?;
    let reader = Reader::new(&map)?;
    let (start, mut info) = header(&map[..], &reader, machine)?;
    let counts = reader.stream_runs(9).context("missing MSVC PGD counter table")?;
    reader.unaliased().ok().context("aliased MSVC PGD pages")?;
    // LINK stores MEMMIN and MEMMAX in both the database and the runtime record.
    let fields = [80, 284].into_iter().zip(memory).filter_map(|(offset, size)| size.map(|n| (offset, n.to_le_bytes())));
    for (offset, field) in fields.clone() {
        info[offset..offset + 4].copy_from_slice(&field);
    }
    let bytes = object(info, &mut file, &counts, name, machine)?;
    let update = linkinfo::plan(par, &reader, command_line.unwrap_or_default(), inputs)?;
    drop(map);
    if let Some((patch, size)) = update {
        file.set_len(size as u64)?;
        for (at, data) in patch.writes {
            file.seek(SeekFrom::Start(at as u64))?;
            file.write_all(&data)?;
        }
    }
    for (offset, field) in fields {
        file.seek(SeekFrom::Start((start + offset) as u64))?;
        file.write_all(&field)?;
    }
    Ok(bytes)
}

fn object(
    mut info: [u8; INFO_SIZE],
    file: &mut (impl Read + Seek),
    counts: &[(usize, usize)],
    name: &str,
    machine: u16,
) -> Result<Vec<u8>> {
    // Stream 9 has eight-byte entries padded in groups of sixteen.
    // A truncated table can leave pgort waiting indefinitely at startup.
    // Offset 60 counts functions. Straight-line functions can share
    // counters, so only the table count at offset 20 bounds stream 9.
    let counters = u32::from_le_bytes(info[20..24].try_into()?) as usize;
    let size: usize = counts.iter().map(|&(_, len)| len).sum();
    ensure!(size != 0 && size.is_multiple_of(128) && size / 8 >= counters, "invalid MSVC PGD counter table");
    info[56..60].copy_from_slice(&1u32.to_le_bytes());
    let info_size = INFO_SIZE + 8 + size;
    let end = u32::try_from(60 + info_size + name.len() + 1)?;
    // COFF with one read-only, eight-byte aligned data section.
    // Reserve space for three symbols and their string table. Read the
    // counters directly into the final object, including fragmented streams.
    const INFO: &[u8] = b"__PogoPGDInfo\0";
    const BASE: &[u8] = b"__PogoBaseFilename\0";
    const STRINGS: usize = 4 + INFO.len() + BASE.len();
    let mut bytes = Vec::with_capacity(end as usize + 3 * 18 + STRINGS);
    bytes.resize(60, 0);
    bytes[..2].copy_from_slice(&machine.to_le_bytes());
    bytes[2] = 1;
    bytes[12] = 2;
    bytes[20..26].copy_from_slice(b".rdata");
    bytes[40] = 60;
    bytes[56..60].copy_from_slice(&0x40400040u32.to_le_bytes());
    bytes.extend_from_slice(&info);
    bytes.extend_from_slice(&1u64.to_le_bytes());
    for &(offset, length) in counts {
        file.seek(SeekFrom::Start(offset as u64))?;
        let read = file.take(length as u64).read_to_end(&mut bytes)?;
        ensure!(read == length, "truncated MSVC PGD counter table");
    }
    bytes.extend_from_slice(name.as_bytes());
    bytes.push(0);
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
    for (offset, value) in [(4, 0), (4 + INFO.len(), u32::try_from(info_size)?)] {
        bytes.extend_from_slice(&[0; 4]);
        bytes.extend_from_slice(&(offset as u32).to_le_bytes());
        bytes.extend_from_slice(&value.to_le_bytes());
        bytes.extend_from_slice(&[1, 0, 0, 0, 2, 0]);
    }
    bytes.extend_from_slice(&(STRINGS as u32).to_le_bytes());
    bytes.extend_from_slice(INFO);
    bytes.extend_from_slice(BASE);
    Ok(bytes)
}

#[test]
fn runtime_record_retains_the_entire_counter_table() {
    let mut info = [0; INFO_SIZE];
    let mut data = [7; 640];
    data[512..].fill(9);
    let mut file = std::io::Cursor::new(data);
    info[60..64].copy_from_slice(&1024u32.to_le_bytes());
    info[20] = 1;
    assert!(object(info, &mut file, &[(0, 128)], "test", 0x8664).is_ok());
    info[20] = 66;
    for size in [0, 128, 512, 639] {
        assert!(object(info, &mut file, &[(0, size)], "test", 0x8664).is_err());
    }
    assert!(object(info, &mut file, &[(1, 640)], "test", 0x8664).is_err());
    let bytes = object(info, &mut file, &[(512, 128), (0, 512)], "Training Data", 0x8664).unwrap();
    assert_eq!(&bytes[60 + 296..60 + 424], &[9; 128]);
    assert_eq!(&bytes[60 + 424..60 + 936], &[7; 512]);
    assert_eq!(&bytes[60 + 936..60 + 950], b"Training Data\0");
}

#[test]
fn profile_object_matches_the_target_and_marks_i386_data_safe() {
    for machine in [0x14c, 0x8664, 0xaa64, 0xa641] {
        let bytes = object([0; INFO_SIZE], &mut std::io::Cursor::new([0; 128]), &[(0, 128)], "test", machine).unwrap();
        assert_eq!(&bytes[..2], &machine.to_le_bytes());
        assert_eq!(bytes[12], if machine == 0x14c { 3 } else { 2 });
        let offset = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
        if machine == 0x14c {
            assert_eq!(&bytes[offset..offset + 8], b"@feat.00");
            assert_eq!(&bytes[offset + 8..offset + 14], &[1, 0, 0, 0, 255, 255]);
        }
    }
}
