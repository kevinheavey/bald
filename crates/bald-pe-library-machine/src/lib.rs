//! Probe library architectures and retarget PE SDK search paths.

use bald_failure::Failure;
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Machine {
    Elf,
    Coff(u16),
}

impl Machine {
    fn coff(self) -> Option<u16> {
        match self {
            Self::Coff(machine) => Some(machine),
            Self::Elf => None,
        }
    }
}

/// Probe the first object in a library. Bitcode, scripts and unreadable
/// inputs give no answer. ELF is incompatible but cannot select a COFF target.
fn library_machine(mut read: impl FnMut(u64, &mut [u8]) -> Result<(), Failure>) -> Option<Machine> {
    let machine = |head: &[u8; 8]| {
        let machine = match head {
            [0x7f, b'E', b'L', b'F', ..] => return Some(Machine::Elf),
            // A short import or a bigobj names its machine after its signature.
            [0, 0, 0xff, 0xff, _, _, low, high] | [low, high, ..] => u16::from_le_bytes([*low, *high]),
        };
        // i386, ARMNT, AMD64, ARM64.
        matches!(machine, 0x014c | 0x01c4 | 0x8664 | 0xaa64).then_some(Machine::Coff(machine))
    };
    let mut head = [0; 8];
    read(0, &mut head).ok()?;
    // A PE image (a DLL, which GNU ld links directly) names its machine
    // after the signature `e_lfanew` locates.
    if head.starts_with(b"MZ") {
        let mut at = [0; 4];
        read(0x3c, &mut at).ok()?;
        read(u64::from(u32::from_le_bytes(at)), &mut head).ok()?;
        return head.starts_with(b"PE\0\0").then(|| machine(&[head[4], head[5], 0, 0, 0, 0, 0, 0]))?;
    }
    if &head != b"!<arch>\n" {
        return machine(&head);
    }
    let (at, _) = first_member(&mut read)?;
    read(at, &mut head).ok()?;
    machine(&head)
}

/// The place and size of an archive's first object.
fn first_member(mut read: impl FnMut(u64, &mut [u8]) -> Result<(), Failure>) -> Option<(u64, u64)> {
    let mut at = 8;
    // Past the symbol indexes (an ARM64X library's EC index too) and the
    // long-name table, if any.
    for _ in 0..5 {
        let mut header = [0; 60];
        read(at, &mut header).ok()?;
        let name = std::str::from_utf8(&header[..16]).ok()?.trim_end();
        let size: u64 = std::str::from_utf8(&header[48..58]).ok()?.trim().parse().ok()?;
        if !matches!(name, "/" | "//" | "/SYM64/" | "/<ECSYMBOLS>/") && !name.starts_with("__.SYMDEF") {
            return Some((at + 60, size));
        }
        at += 60 + size + (size & 1);
    }
    None
}

fn file_machine(path: &std::path::Path) -> Option<Machine> {
    use std::io::{Read, Seek, SeekFrom};
    // Opening a FIFO here would take its bytes from the input's own read.
    let mut file = path.is_file().then(|| std::fs::File::open(path).ok()).flatten()?;
    library_machine(|at, buffer| {
        file.seek(SeekFrom::Start(at)).map_err(|_| Failure::Malformed)?;
        file.read_exact(buffer).map_err(|_| Failure::Io)
    })
}

/// COFF machine for target inference. An ELF input cannot select a machine.
pub fn coff_file_machine(path: &std::path::Path) -> Option<u16> {
    file_machine(path).and_then(Machine::coff)
}

/// Whether the library at `path` is for a machine other than `machine`.
pub fn library_file_mismatch(path: &std::path::Path, machine: Option<u16>) -> bool {
    machine.is_some_and(|machine| file_machine(path).is_some_and(|found| found != Machine::Coff(machine)))
}

/// COFF machine for target inference and COFF-specific diagnostics.
pub fn coff_data_machine(data: &[u8]) -> Option<u16> {
    data_machine(data).and_then(Machine::coff)
}

/// COFF machine of the target LLVM bitcode was compiled for.
pub fn bitcode_machine(data: &[u8]) -> Option<u16> {
    let triple = std::str::from_utf8(bald_llvm_irsymtab::target_triple(data)?).ok()?;
    triple_machine(triple)
}

/// [`bitcode_machine`] of an archive's first member.
pub fn archived_bitcode_machine(data: &[u8]) -> Option<u16> {
    if !data.starts_with(b"!<arch>\n") {
        return None;
    }
    let (at, size) = first_member(reader(data))?;
    let at = usize::try_from(at).ok()?;
    bitcode_machine(data.get(at..at.checked_add(usize::try_from(size).ok()?)?)?)
}

/// COFF machine of an LLVM target triple's architecture.
fn triple_machine(triple: &str) -> Option<u16> {
    match triple.split('-').next()? {
        "x86_64" => Some(0x8664),
        "aarch64" | "arm64" => Some(0xaa64),
        "i386" | "i486" | "i586" | "i686" => Some(0x014c),
        _ => None,
    }
}

fn data_machine(data: &[u8]) -> Option<Machine> {
    library_machine(reader(data))
}

fn reader(data: &[u8]) -> impl FnMut(u64, &mut [u8]) -> Result<(), Failure> + '_ {
    |at, buffer| {
        let at = usize::try_from(at).map_err(|_| Failure::DoesNotFit)?;
        buffer.copy_from_slice(
            data.get(at..at.checked_add(buffer.len()).ok_or(Failure::DoesNotFit)?).ok_or(Failure::Malformed)?,
        );
        Ok(())
    }
}

/// Retarget SDK paths once a regular command-line input supplies the machine.
/// Only paths added by the SDK policy participate; user /LIBPATHs stay exact.
pub fn retarget_sysroot(dirs: &mut [PathBuf], provisional: &[PathBuf], machine: u16) {
    let (arch, legacy) = match machine {
        0x14c => ("x86", ""),
        0xaa64 => ("arm64", "arm64"),
        _ => return,
    };
    for dir in dirs.iter_mut().filter(|dir| provisional.contains(dir)) {
        let replacement = match dir.file_name().and_then(|name| name.to_str()) {
            Some("x64") => arch,
            Some("amd64") => legacy,
            _ => continue,
        };
        dir.pop();
        if !replacement.is_empty() {
            dir.push(replacement);
        }
    }
}

#[test]
fn foreign_members_cannot_supply_a_coff_machine() {
    let elf = *b"\x7fELF\x02\x01\0\0";
    let i386 = [0x4c, 1, 0, 0, 0, 0, 0, 0];
    assert_eq!([elf, i386].iter().find_map(|data| coff_data_machine(data)), Some(0x14c));
    for (member, expected) in [
        (elf, Some(Machine::Elf)),
        (i386, Some(Machine::Coff(0x14c))),
        (*b"BC\xc0\xde\0\0\0\0", None),
        ([0, 0, 0xff, 0xff, 0, 0, 0x64, 0x86], Some(Machine::Coff(0x8664))),
    ] {
        let mut archive = b"!<arch>\n".to_vec();
        archive.resize(68, b' ');
        archive[8..10].copy_from_slice(b"a/");
        archive[56] = b'8';
        archive.extend_from_slice(&member);
        let mut reads = 0;
        let actual = library_machine(|pos, bytes| {
            reads += 1;
            bytes.copy_from_slice(&archive[pos as usize..][..bytes.len()]);
            Ok(())
        });
        assert_eq!(reads, 3);
        assert_eq!(actual, expected);
        assert_eq!(data_machine(&archive), expected);
        assert_eq!(coff_data_machine(&archive), expected.and_then(Machine::coff));
    }
    let dir = tempfile::tempdir().unwrap();
    let paths = [dir.path().join("elf.o"), dir.path().join("coff.obj")];
    std::fs::write(&paths[0], elf).unwrap();
    std::fs::write(&paths[1], i386).unwrap();
    assert!(library_file_mismatch(&paths[0], Some(0x14c)));
    assert!(!library_file_mismatch(&paths[0], None));
    assert!(!library_file_mismatch(&paths[1], Some(0x14c)));
    assert_eq!(paths.iter().find_map(|path| coff_file_machine(path)), Some(0x14c));
}
