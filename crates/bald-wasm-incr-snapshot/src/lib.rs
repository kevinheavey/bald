//! The Wasm patch snapshot records where the link placed each function body
//! and data payload. It hashes the rest of each input file or archive member
//! so later links can identify edits confined to replaceable bytes.
//! See "Relinks" in `crates/bald-wasm/README.md`.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_cache_codec::Cursor;
use bald_failure::Failure;

pub mod record;

use bald_wasm_incr_state::offsets::{Encoded, Reference};
use bald_wasm_incr_state::stamp::OutputStamp;

/// Everything a patch needs to know about the link that wrote the output.
pub struct Snapshot<Offsets = Vec<Reference>> {
    /// The output as this snapshot left it: a patch refuses any other.
    pub output: OutputStamp,
    /// Live code/data fields contain offsets into CODE and must follow resizing.
    pub code_offsets: bool,
    pub customs: Vec<u64>,
    pub offsets: Offsets,
    pub files: Vec<FileRecord>,
}

/// One input file, by the path the link opened.
pub struct FileRecord {
    pub path: String,
    pub kind: FileKind,
    /// A loose object's one member has an empty name; an opaque input
    /// (shared library, stub list, thin archive) has none.
    pub members: Vec<MemberRecord>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FileKind {
    Object,
    Archive,
    /// An input a patch cannot follow a change to.
    Opaque,
}

pub struct MemberRecord {
    pub name: String,
    /// For an archive member, a hash of all its bytes, which spares a patch
    /// parsing members of a changed archive that did not change themselves.
    /// Zero for a loose object, which the cache only names when it changed.
    pub content: u64,
    pub kind: MemberKind,
}

pub enum MemberKind {
    /// The link used this object.
    Linked(ObjectRecord),
    /// A lazy member the link left out, by the names whose definition
    /// would select it.
    Unlinked { definitions: u64 },
}

pub struct ObjectRecord {
    /// `bald_wasm_incr_fingerprint::structure_for`; zero when the object cannot be patched.
    pub structure: u64,
    pub segments: bald_wasm_incr_state::segments::Plan,
    pub code: Vec<CodeRecord>,
    pub data: Vec<ChunkRecord>,
}

/// A function body, with what a patch needs to move its relocated fields.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CodeRecord {
    pub chunk: ChunkRecord,
    /// The body's span in the output: its length, or under `--incremental`
    /// its `bald_wasm_incr_fingerprint::slot`.
    pub span: u64,
    /// `bald_wasm_incr_fingerprint::code_relocations` for placed code,
    /// `bald_wasm_incr_fingerprint::direct_call_relocations` for dead code.
    pub relocations: u64,
    /// `bald_wasm_incr_fingerprint::offsets`, where the output holds what the link made
    /// of each relocation.
    pub offsets: Vec<u32>,
}

/// A function body or data payload.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ChunkRecord {
    /// A hash of a [`Place::Fixed`] chunk's bytes, which a patch must find
    /// unchanged; zero otherwise. A placed chunk's output bytes outside its
    /// relocated fields are its bytes, so a patch rewrites it unconditionally.
    pub content: u64,
    pub place: Place,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    /// Not in the output: a change cannot reach it.
    Dead,
    /// In the output, but not as verbatim bytes a patch can replace.
    Fixed,
    /// File offset of its bytes in the output.
    At(u64),
}

// Version 7 records native bodies using their final CODE ordinals. Earlier
// snapshots can point at a linker-made body and must never be patched.
const MAGIC: &[u8; 8] = b"BWAPATCH";
/// The magic and the output stamp, which the checksum does not cover.
const STAMPED: usize = MAGIC.len() + size_of::<[u64; 5]>();
type Checksum = bald_cache_codec::Checksum<STAMPED>;
const DEAD: u64 = u64::MAX;
const FIXED: u64 = u64::MAX - 1;

fn header(output: OutputStamp) -> [u8; STAMPED] {
    let mut bytes = [0; STAMPED];
    let (magic, stamp) = bytes.split_at_mut(MAGIC.len());
    magic.copy_from_slice(MAGIC);
    stamp.copy_from_slice(output.words().map(u64::to_le_bytes).as_flattened());
    bytes
}

/// A patch borrows the offset table until CODE moves.
pub struct Stored(bald_wasm_incr_state::store::Stored<STAMPED>);

impl Stored {
    pub fn read(path: &std::path::Path) -> Option<Self> {
        bald_wasm_incr_state::store::Stored::read(path).map(Self)
    }

    /// Allocation estimate for the next encoding, including the checksum.
    pub fn payload_size(&self) -> usize {
        self.0.parts().1.len()
    }

    pub fn view(&self) -> Option<Snapshot<Encoded<'_>>> {
        let (head, body) = self.0.parts();
        Snapshot::parts(head, body)
    }

    /// Check the offset table and file records alongside the checksum.
    pub fn view_for_patch(&mut self, par: &bald_par::Par) -> Option<Snapshot<Encoded<'_>>> {
        let output = OutputStamp::read(self.0.parts().0.strip_prefix(MAGIC.as_slice())?)?;
        let (code_offsets, offsets, (customs, files)) = self.0.checked(par, Snapshot::read_records)?;
        Some(Snapshot { output, code_offsets, offsets, customs, files })
    }

    /// Keep a validated prefix when only file records changed. Reflow
    /// provides a completely new layout, including the offset table.
    pub fn save(self, path: &std::path::Path, output: OutputStamp, change: Change) -> Result<(), Failure> {
        match change {
            Change::Reflow(mut next) => {
                let size = self.payload_size();
                drop(self);
                next.output = output;
                bald_atomic_write::replace(path, &next.encode_with_size(size)).map_err(|_| Failure::Io)
            }
            Change::Records { kept, records } => self.0.records(path, header(output), kept, records),
        }
    }
}

pub enum Change {
    Reflow(Snapshot),
    Records { kept: usize, records: bald_cache_codec::Checksum<0> },
}

impl<T> Snapshot<T> {
    /// Give the records of renamed inputs (cached path, current path) their
    /// current paths, all at once: renames may swap names.
    pub fn rename(&mut self, renamed: &[(String, String)]) {
        if renamed.is_empty() {
            return;
        }
        let to: std::collections::HashMap<&str, &str> = renamed.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
        for file in &mut self.files {
            if let Some(&path) = to.get(file.path.as_str()) {
                file.path = path.to_owned();
            }
        }
    }

    fn records<const P: usize>(&self, out: &mut bald_cache_codec::Checksum<P>) {
        out.num(self.customs.len());
        for key in &self.customs {
            out.word(*key);
        }
        out.num(self.files.len());
        for file in &self.files {
            out.blob(file.path.as_bytes());
            out.word(file.kind as u64);
            out.num(file.members.len());
            for member in &file.members {
                out.blob(member.name.as_bytes());
                out.word(member.content);
                match &member.kind {
                    MemberKind::Unlinked { definitions } => {
                        out.word(0);
                        out.word(*definitions);
                    }
                    MemberKind::Linked(object) => {
                        out.word(1);
                        out.word(object.structure);
                        out.num(object.segments.rows().len());
                        for (element, input, output) in object.segments.rows() {
                            out.word(u64::from(element));
                            out.word(u64::from(input));
                            out.word(u64::from(output));
                        }
                        out.num(object.code.len());
                        for code in &object.code {
                            write_chunk(out, code.chunk);
                            out.word(code.span);
                            out.word(code.relocations);
                            out.num(code.offsets.len());
                            for &offset in &code.offsets {
                                out.word(u64::from(offset));
                            }
                        }
                        out.num(object.data.len());
                        for &chunk in &object.data {
                            write_chunk(out, chunk);
                        }
                    }
                }
            }
        }
    }
}

impl Snapshot {
    /// The snapshot's bytes; a checksum covers all but the output stamp,
    /// which [`follow`] rewrites in place.
    pub fn encode(&self) -> Vec<u8> {
        self.encode_with_size(0)
    }

    fn encode_with_size(&self, size: usize) -> Vec<u8> {
        let mut out = Checksum::new(&header(self.output));
        out.reserve(size);
        out.word(u64::from(self.code_offsets));
        out.num(self.offsets.len());
        for reference in &self.offsets {
            out.bytes(reference.words().map(u64::to_le_bytes).as_flattened());
        }
        self.records(&mut out);
        out.seal()
    }

    /// `None` for anything but a complete snapshot of this version.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        Some(Self::view(bytes)?.expand())
    }

    /// As `decode`, keeping the potentially large debug offset table in
    /// its wire representation until a patch needs to update it.
    pub fn view(bytes: &[u8]) -> Option<Snapshot<Encoded<'_>>> {
        let (head, body) = bytes.split_first_chunk::<STAMPED>()?;
        Self::parts(head, body)
    }

    fn parts<'a>(head: &[u8; STAMPED], body: &'a [u8]) -> Option<Snapshot<Encoded<'a>>> {
        let output = OutputStamp::read(head.strip_prefix(MAGIC.as_slice())?)?;
        let (code_offsets, offsets, (customs, files)) = bald_wasm_incr_state::store::decode(body, Self::read_records)?;
        Some(Snapshot { output, code_offsets, offsets, customs, files })
    }

    fn read_records(mut input: Cursor<'_>) -> Option<(Vec<u64>, Vec<FileRecord>)> {
        let customs = input.list::<8, _>(Cursor::word)?;
        if !customs.windows(2).all(|w| w[0] < w[1]) {
            return None;
        }
        let files = input.list::<24, _>(|input| {
            let path = input.string()?;
            let kind = match input.word()? {
                0 => FileKind::Object,
                1 => FileKind::Archive,
                2 => FileKind::Opaque,
                _ => return None,
            };
            let members = input.list::<32, _>(|input| {
                let name = input.string()?;
                let content = input.word()?;
                let kind = match input.word()? {
                    0 => MemberKind::Unlinked { definitions: input.word()? },
                    1 => {
                        let structure = input.word()?;
                        let bindings = input.list::<24, _>(|input| {
                            Some(bald_wasm_incr_state::segments::Binding::from_wire(
                                input.flag()?,
                                u32::try_from(input.word()?).ok()?,
                                u32::try_from(input.word()?).ok()?,
                            ))
                        })?;
                        let segments = bald_wasm_incr_state::segments::Plan::from_sorted(bindings)?;
                        let code = read_code(input)?;
                        let data = input.list::<16, _>(read_chunk)?;
                        MemberKind::Linked(ObjectRecord { structure, segments, code, data })
                    }
                    _ => return None,
                };
                Some(MemberRecord { name, content, kind })
            })?;
            Some(FileRecord { path, kind, members })
        })?;
        input.is_done().then_some((customs, files))
    }

    /// Replace the snapshot at `path` atomically.
    pub fn save(&self, path: &std::path::Path) -> Result<(), Failure> {
        bald_atomic_write::replace(path, &self.encode()).map_err(|_| Failure::Io)
    }
}

impl Snapshot<Encoded<'_>> {
    /// Preserve the flag, count and every validated offset in wire form.
    pub fn changed_files(self) -> Change {
        self.changed_files_with_size(0)
    }

    /// The records usually have their old size. Renamed paths may grow.
    pub fn changed_files_with_size(self, payload_size: usize) -> Change {
        let kept = 16 + self.offsets.wire_len();
        let mut records = bald_cache_codec::Checksum::<0>::new(&[]);
        records.reserve(payload_size.saturating_sub(kept));
        self.records(&mut records);
        Change::Records { kept, records }
    }

    pub fn expand(self) -> Snapshot {
        let Self { output, code_offsets, offsets, customs, files } = self;
        Snapshot { output, code_offsets, offsets: offsets.expand(), customs, files }
    }
}

/// Point the snapshot at `path` from the output as it was (`before`) to
/// the output as it is now (`after`), as when a null link moved its
/// timestamp: only the identity field changes, so only it is rewritten.
/// The snapshot is removed when it described some other output.
pub fn follow(path: &std::path::Path, before: OutputStamp, after: OutputStamp, renamed: &[(String, String)]) {
    let followed = (|| {
        if renamed.is_empty() {
            return bald_wasm_incr_state::store::Stored::restamp(path, header(before), header(after));
        }
        let stored = Stored::read(path).ok_or(Failure::Io)?;
        let mut snapshot = stored.view().filter(|snapshot| snapshot.output == before).ok_or(Failure::Unproven)?;
        snapshot.rename(renamed);
        let change = snapshot.changed_files_with_size(stored.payload_size());
        stored.save(path, after, change)
    })();
    if followed.is_err() {
        let _ = std::fs::remove_file(path);
    }
}

/// Where the snapshot for the relink cache at `cache` lives.
pub fn path_beside(cache: &std::path::Path) -> std::path::PathBuf {
    bald_input_cache_io::side_file(cache, ".wasm-patch")
}

fn write_chunk<const P: usize>(out: &mut bald_cache_codec::Checksum<P>, chunk: ChunkRecord) {
    out.word(chunk.content);
    out.word(match chunk.place {
        Place::Dead => DEAD,
        Place::Fixed => FIXED,
        Place::At(offset) => offset,
    });
}

// Keep the body loop independent of the snapshot header's live vectors.
#[inline(never)]
fn read_code(input: &mut Cursor<'_>) -> Option<Vec<CodeRecord>> {
    let count = input.count::<40>()?;
    let mut result = Vec::with_capacity(count);
    for _ in 0..count {
        let head = input.take(40)?;
        let word = |at: usize| Le::get_at::<u64>(head, at);
        let count = usize::try_from(word(32)).ok()?;
        let bytes = input.take(count.checked_mul(8)?)?;
        let offsets = bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|bytes| u32::try_from(u64::from_le_bytes(*bytes)).ok())
            .collect::<Option<Vec<_>>>()?;
        result.push(CodeRecord { chunk: chunk(word(0), word(8)), span: word(16), relocations: word(24), offsets });
    }
    Some(result)
}
fn read_chunk(input: &mut Cursor<'_>) -> Option<ChunkRecord> {
    Some(chunk(input.word()?, input.word()?))
}
fn chunk(content: u64, at: u64) -> ChunkRecord {
    let place = match at {
        DEAD => Place::Dead,
        FIXED => Place::Fixed,
        offset => Place::At(offset),
    };
    ChunkRecord { content, place }
}
