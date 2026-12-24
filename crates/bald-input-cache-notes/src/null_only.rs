//! Reserved missing-path records for a cached link that ran an LTO plugin.
//! The marker says a relink may reuse its output only when nothing changed,
//! never patch it. A tool record names a toolchain file or directory the
//! proof checks that is not one of the link's inputs, so a null relink's
//! `--dependency-file` leaves it out as the full link did.
use rustc_hash::FxHashSet;

/// The raw name the recorder is given. `note_miss` stores a name starting
/// with NUL hex-encoded, as [`RECORD`].
pub const RAW: &[u8] = b"\0bald-null-only";
const RECORD: &str = "\x000062616c642d6e756c6c2d6f6e6c79";
/// A tool record's raw name is this prefix, then the path.
pub const TOOL_RAW: &[u8] = b"\0bald-tool\0";
const TOOL_RECORD: &str = "\x000062616c642d746f6f6c00";

/// A record of a symbol whose use GNU ld warns of (`.gnu.warning.SYM` in an
/// input object): this prefix, then the symbol. An edit may use it first.
pub const WARNED_RAW: &[u8] = b"\0bald-warned\0";
const WARNED_RECORD: &str = "\x000062616c642d7761726e656400";

/// What a link took from its shared libraries (see `bald-dso-interface-record`): this prefix, then the
/// link's word on what it reads, or a library and its interface.
pub const INTERFACE_RAW: &[u8] = b"\0bald-interface\0";
pub const INTERFACE_RECORD: &str = "\x000062616c642d696e7465726661636500";

pub fn is_marker(path: &str) -> bool {
    path == RECORD
}

/// Whether a missing-path record is one of these rather than a path.
pub fn is_reserved(path: &str) -> bool {
    is_marker(path)
        || path.starts_with(TOOL_RECORD)
        || path.starts_with(WARNED_RECORD)
        || path.starts_with(INTERFACE_RECORD)
}

/// The path a tool record names.
pub fn tool(record: &str) -> Option<Vec<u8>> {
    named(record, TOOL_RECORD)
}

/// The symbol a warning's record names.
pub fn warned(record: &str) -> Option<Vec<u8>> {
    named(record, WARNED_RECORD)
}

fn named(record: &str, prefix: &str) -> Option<Vec<u8>> {
    let hex = record.strip_prefix(prefix)?.as_bytes();
    let digit = |byte: u8| (byte as char).to_digit(16).map(|d| d as u8);
    hex.as_chunks::<2>().0.iter().map(|pair| Some(digit(pair[0])? << 4 | digit(pair[1])?)).collect()
}

/// Every path the tool records of a notes manifest name.
pub(crate) fn tools(data: &[u8], file_offset: usize) -> FxHashSet<Vec<u8>> {
    let Some(mut decoded) = crate::DecodedCacheNotes::decode(data, file_offset) else {
        return FxHashSet::default();
    };
    for _ in 0..decoded.counts.notes {
        if decoded.cursor.next_note().is_none() {
            return FxHashSet::default();
        }
    }
    (0..decoded.counts.misses).map_while(|_| decoded.cursor.next_path()).filter_map(|path| tool(path.path)).collect()
}

#[cfg(test)]
mod tests {
    /// The stored records are the raw names as `note_miss` encodes them: a
    /// raw name renamed alone left LTO links patchable.
    #[test]
    fn records_spell_the_raw_names() {
        let encoded = |raw: &[u8]| format!("\0{}", raw.iter().map(|byte| format!("{byte:02x}")).collect::<String>());
        assert_eq!(encoded(super::RAW), super::RECORD);
        assert_eq!(encoded(super::TOOL_RAW), super::TOOL_RECORD);
        assert_eq!(encoded(super::WARNED_RAW), super::WARNED_RECORD);
        assert_eq!(encoded(super::INTERFACE_RAW), super::INTERFACE_RECORD);
    }
}
