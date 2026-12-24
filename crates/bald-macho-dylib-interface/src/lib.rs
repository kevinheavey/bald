//! What a link takes from a dylib, as one hash.
//!
//! A program holds nothing of a dylib's code or data. While this hash stays
//! the same, a relink need not read the dylib again.
use bald_binary_read::pod;
use bald_input_fingerprint::probe_hash;
use bald_macho_types as macho;

/// Why a patch declines a dylib whose [`hash`] is another.
pub const DYLIB_CHANGED: &str = "a dylib changed what it exports or how it loads";

/// Whether an input is a dylib of one architecture, of which a link takes
/// only what [`hash`] covers. A stub or a universal file is not one.
pub fn is_dylib(data: &[u8]) -> bool {
    data.starts_with(&macho::MH_MAGIC_64.to_le_bytes()) && bald_macho_read::filetype(data) == macho::MH_DYLIB
}

/// A hash of all that a link reads of a dylib: its header, its exports, what
/// a flat one imports (a flat program loads archive members for it), and
/// each load command but those that only say where its own contents lie or
/// identify its build. A command this does not know counts.
pub fn hash(data: &[u8]) -> Option<u64> {
    let header: macho::MachHeader64 = pod(data, 0)?;
    let dylib = bald_macho_dylib::parse_dylib_bytes("", data, header.cputype, None).ok()?;
    let mut read = Vec::new();
    let mut add = |bytes: &[u8]| {
        read.extend((bytes.len() as u64).to_le_bytes());
        read.extend(bytes);
    };
    // The CPU and file type, then the flags.
    add(data.get(4..16)?);
    add(data.get(24..28)?);
    for (_, command, bytes) in bald_macho_read::command_iter(data, &header).ok()? {
        if !matches!(
            command.cmd,
            macho::LC_SEGMENT_64
                | macho::LC_SYMTAB
                | macho::LC_DYSYMTAB
                | macho::LC_DYLD_INFO
                | macho::LC_DYLD_INFO_ONLY
                | macho::LC_DYLD_CHAINED_FIXUPS
                | macho::LC_DYLD_EXPORTS_TRIE
                | macho::LC_FUNCTION_STARTS
                | macho::LC_DATA_IN_CODE
                | macho::LC_CODE_SIGNATURE
                | macho::LC_SOURCE_VERSION
                | macho::LC_UUID
        ) {
            add(bytes);
        }
    }
    for names in [&dylib.exports, &dylib.weak_exports, &dylib.thread_local_exports] {
        add(&(names.len() as u64).to_le_bytes());
        names.iter().for_each(|name| add(name));
    }
    bald_macho_flat_imports::undefined_names("", data, header.cputype).into_iter().for_each(&mut add);
    Some(probe_hash(&read))
}

#[cfg(test)]
mod tests {
    use super::{hash, is_dylib, macho};

    /// A dylib named `l`, without exports, with one more load command of `kind`.
    fn dylib(kind: u32, payload: u32, flags: u32) -> Vec<u8> {
        let header = [macho::MH_MAGIC_64, 0x0100_000c, 0, macho::MH_DYLIB, 2, 48, flags, 0];
        let id = [macho::LC_ID_DYLIB, 32, 24, 0, 0x1_0000, 0x1_0000, u32::from(b'l'), 0];
        let words = header.into_iter().chain(id).chain([kind, 16, payload, 0]);
        words.flat_map(u32::to_le_bytes).collect()
    }

    #[test]
    fn only_what_a_link_reads_counts() {
        // `LC_SOURCE_VERSION` says nothing to a link; an unknown one may.
        let of = |kind, payload, flags| hash(&dylib(kind, payload, flags)).unwrap();
        assert!(is_dylib(&dylib(macho::LC_SOURCE_VERSION, 1, 0)));
        assert_eq!(of(macho::LC_SOURCE_VERSION, 1, 0), of(macho::LC_SOURCE_VERSION, 2, 0));
        assert_ne!(of(macho::LC_SOURCE_VERSION, 1, 0), of(macho::LC_SOURCE_VERSION, 1, 0x80));
        assert_ne!(of(0x7fff, 1, 0), of(0x7fff, 2, 0));
        assert!(!is_dylib(b"--- !tapi-tbd\n"));
    }
}
