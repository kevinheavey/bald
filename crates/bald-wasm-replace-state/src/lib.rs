//! What a re-placing WebAssembly patch needs of the link before it: where
//! each object's symbols and debug contributions went, by the object's
//! stable name (rustc renames its codegen units on every build, and deletes
//! the old ones, whose symbols a patch must still find).
//!
//! Kept beside the relink cache as `<cache>.wasm-replace`, apart from the
//! patch snapshot, which a rename rewrites. A link that only moves the
//! output notes so in `<cache>.wasm-replace-moved`, tied to the state by its
//! checksum, rather than rewrite the state.

use bald_cache_codec::{Cursor, write_u64 as word, write_usize};

/// A defined function: its name, whether it is local, and its body's
/// position among CODE's bodies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub local: bool,
    pub weak: bool,
    pub body: u32,
}

/// A defined data symbol at a memory address, and whether a read-only
/// segment holds it (only those may be matched by their bytes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Data {
    pub name: String,
    pub local: bool,
    pub address: u64,
    pub size: u64,
    pub read_only: bool,
    pub weak: bool,
}

/// An object's contribution to a custom section, by the section's name:
/// its offset in the section's contents, and its length.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Custom {
    pub section: String,
    pub offset: u64,
    pub len: u64,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Object {
    /// The object's stable name (`bald_input_name::stable_input_name`).
    pub name: String,
    pub functions: Vec<Function>,
    pub data: Vec<Data>,
    pub customs: Vec<Custom>,
    /// The global names it defines that the link left out as unused: a
    /// patch that comes to use one places it from this object. Not kept
    /// for an archive's members, whose archive says what each defines.
    pub dead: Vec<String>,
    /// Its code and data chunks the link left out, by their indices in the
    /// object: what a patch may place anew (`dead` names some of them).
    pub unplaced: (Vec<u32>, Vec<u32>),
    /// What the full link makes of the object beyond its symbols' places:
    /// its constructors and the exports it names, hashed, sorted.
    pub interface: Vec<u64>,
    /// The global names it refers to and does not define.
    pub uses: Vec<String>,
    /// Those of `uses` it refers to only weakly: they request no member.
    pub weak_uses: Vec<String>,
    /// For an archive member, a hash of its bytes: a rebuilt archive's
    /// member of the same stable name and bytes is the same unit. Else 0.
    pub content: u64,
    /// For an archive member, the global names it defines that the link
    /// left out and another input it had refers to: those references were
    /// bound, though the archive the member came from may since be rebuilt.
    pub bound: Vec<String>,
    /// The target features it uses: a re-place that drops the last user of
    /// one leaves it in the output's `target_features`.
    pub features: Vec<String>,
    /// Those it disallows: a full link refuses an input that uses one.
    pub disallowed: Vec<String>,
    /// A hash of its `producers` section, 0 for none: a full link merges
    /// them, and a patch that changes them must link in full.
    pub producers: u64,
}

/// One symbol on a [`Witness`]: the unit defining it, its name and
/// whether it is local, and `via`, the name its predecessor refers to it by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub unit: String,
    pub name: String,
    pub local: bool,
    pub via: String,
}

/// Why a [`Witness`]'s first node is live: the command line exports it, it
/// exports itself, it is a constructor, or it names retained data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Root {
    Option,
    Export,
    Constructor,
    Retained,
}

/// What a [`Witness`] keeps: a function import, or an archive member (by
/// its unit), whose constructors, retained data and other effects on the
/// link last while one of its definitions is live.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    Import { module: String, name: String },
    Member(String),
}

/// A chain of references by which the link reached its `target`: from a
/// root, each node's chunk refers to the next, and for an import the last
/// to it as `import`; for a member the last node is the member's. While it
/// holds the target stays.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub target: Target,
    pub root: Root,
    pub nodes: Vec<Node>,
    pub import: String,
    /// The units in which a patch found it no longer holds: it holds
    /// again only once each of them, replaced again, has it hold.
    pub broken: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    /// The output's size and modification time when this was written.
    pub output: (u64, u64),
    /// Memory a patch may place new data in: from the first free address
    /// to where the heap starts.
    pub memory: bald_wasm_room::DataExtent,
    /// Whether a re-placing patch wrote the output since its full link: it
    /// no longer is the image a full link writes.
    pub replaced: bool,
    pub objects: Vec<Object>,
    /// [`Witness`]es for each function import and each member whose
    /// constructors or retained data wait for a live definition, or None
    /// if one has none.
    pub witnesses: Option<Vec<Witness>>,
    /// The archive members whose place among the inputs shows in the image:
    /// an edit must select them in the same order.
    pub ordered: Vec<String>,
    /// The full link's merged string pools (address, length): no input's
    /// place, so their bytes stay until a full link.
    pub strings: Vec<(u64, u64)>,
}

/// What a full link records for re-placing patches beyond where it put
/// each input.
#[derive(Clone, Debug, Default)]
pub struct Facts {
    pub witnesses: Option<Vec<Witness>>,
    pub ordered: Vec<String>,
    pub strings: Vec<(u64, u64)>,
}

const MAGIC: &[u8; 8] = b"BWAREPLE";
const ROOTS: [Root; 4] = [Root::Option, Root::Export, Root::Constructor, Root::Retained];
type Checksum = bald_cache_codec::Checksum<0>;

impl State {
    /// Which object left out each definition its `dead` names; None when
    /// several did, as the link would choose among them by strength, which
    /// the state does not record.
    pub fn left_out(&self) -> hashbrown::HashMap<&str, Option<usize>> {
        let mut dead = hashbrown::HashMap::new();
        for (o, object) in self.objects.iter().enumerate() {
            for name in &object.dead {
                dead.entry(name.as_str())
                    .and_modify(|first: &mut Option<usize>| *first = first.filter(|&f| f == o))
                    .or_insert(Some(o));
            }
        }
        dead
    }

    /// The objects but those `skip` names that define each global name,
    /// placed or left out.
    pub fn definers(&self, skip: impl Fn(usize) -> bool) -> hashbrown::HashMap<&str, Vec<usize>> {
        let mut definers: hashbrown::HashMap<&str, Vec<usize>> = hashbrown::HashMap::new();
        for (o, r) in self.objects.iter().enumerate().filter(|&(o, _)| !skip(o)) {
            let functions = r.functions.iter().filter(|f| !f.local).map(|f| f.name.as_str());
            let data = r.data.iter().filter(|d| !d.local).map(|d| d.name.as_str());
            for name in functions.chain(data).chain(r.dead.iter().chain(&r.bound).map(String::as_str)) {
                let os = definers.entry(name).or_default();
                if os.last() != Some(&o) {
                    os.push(o);
                }
            }
        }
        definers
    }

    fn encode(&self) -> Vec<u8> {
        let mut out = Checksum::new(&[]);
        out.bytes(MAGIC);
        out.word(self.output.0);
        out.word(self.output.1);
        out.word(self.memory.occupied());
        out.word(self.memory.reserved());
        out.word(u64::from(self.replaced));
        out.num(self.strings.len());
        self.strings.iter().for_each(|&(at, len)| [at, len].into_iter().for_each(|w| out.word(w)));
        out.num(self.ordered.len());
        self.ordered.iter().for_each(|name| out.blob(name.as_bytes()));
        out.num(self.objects.len());
        for object in &self.objects {
            out.blob(object.name.as_bytes());
            out.num(object.functions.len());
            for f in &object.functions {
                out.blob(f.name.as_bytes());
                out.word(u64::from(f.local) | u64::from(f.weak) << 1 | u64::from(f.body) << 2);
            }
            out.num(object.data.len());
            for d in &object.data {
                out.blob(d.name.as_bytes());
                out.word(u64::from(d.local) | u64::from(d.read_only) << 1 | u64::from(d.weak) << 2);
                out.word(d.address);
                out.word(d.size);
            }
            out.num(object.customs.len());
            for c in &object.customs {
                out.blob(c.section.as_bytes());
                out.word(c.offset);
                out.word(c.len);
            }
            out.num(object.dead.len());
            for name in &object.dead {
                out.blob(name.as_bytes());
            }
            for chunks in [&object.unplaced.0, &object.unplaced.1] {
                out.num(chunks.len());
                chunks.iter().for_each(|&c| out.word(u64::from(c)));
            }
            out.num(object.interface.len());
            object.interface.iter().for_each(|&item| out.word(item));
            out.num(object.uses.len());
            object.uses.iter().for_each(|name| out.blob(name.as_bytes()));
            out.num(object.weak_uses.len());
            object.weak_uses.iter().for_each(|name| out.blob(name.as_bytes()));
            out.word(object.content);
            out.num(object.bound.len());
            object.bound.iter().for_each(|name| out.blob(name.as_bytes()));
            out.num(object.features.len());
            object.features.iter().for_each(|name| out.blob(name.as_bytes()));
            out.num(object.disallowed.len());
            object.disallowed.iter().for_each(|name| out.blob(name.as_bytes()));
            out.word(object.producers);
        }
        out.word(u64::from(self.witnesses.is_some()));
        // Chains share their units' and symbols' long names: each is kept
        // once, and the chains name them by their place in that table.
        let witnesses = self.witnesses.as_deref().unwrap_or_default();
        let (mut table, mut ids, mut body) = (Vec::new(), hashbrown::HashMap::new(), Vec::new());
        let mut text = |body: &mut Vec<u8>, text: &'_ str| {
            let id = *ids.entry(text.to_owned()).or_insert_with(|| {
                table.push(text.to_owned());
                table.len() as u64 - 1
            });
            word(body, id);
        };
        write_usize(&mut body, witnesses.len());
        for w in witnesses {
            let (kind, first, second) = match &w.target {
                Target::Import { module, name } => (0, module.as_str(), name.as_str()),
                Target::Member(unit) => (1, "", unit.as_str()),
            };
            word(&mut body, kind);
            [first, second, &w.import].iter().for_each(|t| text(&mut body, t));
            word(&mut body, ROOTS.iter().position(|&r| r == w.root).unwrap_or_default() as u64);
            write_usize(&mut body, w.nodes.len());
            for n in &w.nodes {
                [&n.unit, &n.name, &n.via].iter().for_each(|t| text(&mut body, t));
                word(&mut body, u64::from(n.local));
            }
            write_usize(&mut body, w.broken.len());
            w.broken.iter().for_each(|unit| text(&mut body, unit));
        }
        out.num(table.len());
        table.iter().for_each(|t| out.blob(t.as_bytes()));
        out.bytes(&body);
        out.seal()
    }

    /// `None` for anything but a complete state of this version.
    fn decode(bytes: &[u8]) -> Option<Self> {
        let mut input = Cursor::new(Checksum::unseal(bytes)?.strip_prefix(MAGIC.as_slice())?);
        let output = (input.word()?, input.word()?);
        let memory = bald_wasm_room::DataExtent::restore(input.word()?, input.word()?)?;
        let replaced = input.word()? != 0;
        let strings = input.list::<16, _>(|input| Some((input.word()?, input.word()?)))?;
        let ordered = input.list::<8, _>(Cursor::string)?;
        let objects = input.list::<32, _>(|input| {
            let name = input.string()?;
            let functions = input.list::<16, _>(|input| {
                let name = input.string()?;
                let flags = input.word()?;
                let (local, weak, body) = (flags & 1 != 0, flags & 2 != 0, u32::try_from(flags >> 2).ok()?);
                Some(Function { name, local, weak, body })
            })?;
            let data = input.list::<32, _>(|input| {
                let name = input.string()?;
                let flags = input.word()?;
                let (address, size) = (input.word()?, input.word()?);
                let (local, read_only, weak) = (flags & 1 != 0, flags & 2 != 0, flags & 4 != 0);
                Some(Data { name, local, read_only, weak, address, size })
            })?;
            let customs = input.list::<24, _>(|input| {
                Some(Custom { section: input.string()?, offset: input.word()?, len: input.word()? })
            })?;
            let dead = input.list::<8, _>(Cursor::string)?;
            let mut chunks = || input.list::<8, _>(|input| u32::try_from(input.word()?).ok());
            let unplaced = (chunks()?, chunks()?);
            let interface = input.list::<8, _>(Cursor::word)?;
            let uses = input.list::<8, _>(Cursor::string)?;
            let weak_uses = input.list::<8, _>(Cursor::string)?;
            let content = input.word()?;
            let bound = input.list::<8, _>(Cursor::string)?;
            let features = input.list::<8, _>(Cursor::string)?;
            let disallowed = input.list::<8, _>(Cursor::string)?;
            let producers = input.word()?;
            Some(Object {
                name,
                functions,
                data,
                customs,
                dead,
                unplaced,
                interface,
                uses,
                weak_uses,
                content,
                bound,
                features,
                disallowed,
                producers,
            })
        })?;
        let complete = match input.word()? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let table = input.list::<8, _>(Cursor::string)?;
        let text = |input: &mut Cursor<'_>| table.get(usize::try_from(input.word()?).ok()?).cloned();
        let witnesses = input.list::<32, _>(|input| {
            let kind = input.word()?;
            let (module, name, import) = (text(input)?, text(input)?, text(input)?);
            let target = match kind {
                0 => Target::Import { module, name },
                1 if module.is_empty() => Target::Member(name),
                _ => return None,
            };
            let root = *ROOTS.get(usize::try_from(input.word()?).ok()?)?;
            let nodes = input.list::<32, _>(|input| {
                let (unit, name, via) = (text(input)?, text(input)?, text(input)?);
                let local = match input.word()? {
                    0 => false,
                    1 => true,
                    _ => return None,
                };
                Some(Node { unit, name, local, via })
            })?;
            let broken = input.list::<8, _>(text)?;
            Some(Witness { target, root, nodes, import, broken })
        })?;
        let witnesses = complete.then_some(witnesses);
        input.is_done().then_some(Self { output, memory, replaced, objects, witnesses, ordered, strings })
    }

    /// Where the state of the link whose cache is at `cache` is kept.
    pub fn path(cache: &std::path::Path) -> std::path::PathBuf {
        bald_input_cache_io::side_file(cache, ".wasm-replace")
    }

    pub fn load(cache: &std::path::Path) -> Option<Self> {
        let bytes = bald_input_cache_io::read_regular(&Self::path(cache)).ok()?;
        let mut state = Self::decode(&bytes)?;
        if let Some(output) = bytes.last_chunk::<8>().and_then(|&sum| moved(cache, sum)) {
            state.output = output;
        }
        Some(state)
    }

    /// Replace the state beside `cache` atomically, or remove it.
    pub fn save(&self, cache: &std::path::Path) {
        if bald_atomic_write::replace(&Self::path(cache), &self.encode()).is_err() {
            let _ = std::fs::remove_file(Self::path(cache));
        }
        let _ = std::fs::remove_file(moved_path(cache));
    }
}

/// Where a link that only moved the output notes the output the state
/// beside `cache` now describes, rather than rewrite the whole (large)
/// state: the state's checksum, then the output's size and modification
/// time. A note whose checksum is not the state's is stale.
fn moved_path(cache: &std::path::Path) -> std::path::PathBuf {
    bald_input_cache_io::side_file(cache, ".wasm-replace-moved")
}

const MOVED: &[u8; 8] = b"BWAMOVE1";

/// The output the note beside `cache` names for the state whose checksum
/// is `sum`, if the note is that state's.
fn moved(cache: &std::path::Path, sum: [u8; 8]) -> Option<(u64, u64)> {
    let note = bald_input_cache_io::read_regular(&moved_path(cache)).ok()?;
    let mut input = Cursor::new(Checksum::unseal(&note)?.strip_prefix(MOVED.as_slice())?);
    (input.word()? == u64::from_le_bytes(sum)).then_some(())?;
    let output = (input.word()?, input.word()?);
    input.is_done().then_some(output)
}

/// The output the state beside `cache` was recorded with, and its
/// checksum, read from its two ends without decoding the rest.
fn ends(cache: &std::path::Path) -> Option<((u64, u64), [u8; 8])> {
    use std::io::{Read, Seek, SeekFrom};
    let mut file = std::fs::File::open(State::path(cache)).ok()?;
    let (mut head, mut sum) = ([0; 24], [0; 8]);
    file.read_exact(&mut head).ok()?;
    file.seek(SeekFrom::End(-8)).ok()?;
    file.read_exact(&mut sum).ok()?;
    let mut input = Cursor::new(head.strip_prefix(MAGIC.as_slice())?);
    Some(((input.word()?, input.word()?), sum))
}

/// After a link moved or rewrote in place the output that was `before` (its
/// size and modification time), the state beside `cache` names the output
/// as it now is, if it described the output before. Such a link is a null
/// link, or a patch that changes only what a changed object's structure
/// fingerprint leaves out: its code bytes and code relocations. Every body
/// keeps its ordinal and all data its address, and the symbols, uses and
/// interface recorded here are the same, so the next re-placing patch need
/// not link in full first. Only a note beside the state is written; a
/// state whose checksum does not match is checked in full when loaded.
pub fn follow(cache: &std::path::Path, before: (u64, u64), output: &std::path::Path) {
    let Some((recorded, sum)) = ends(cache) else { return };
    if moved(cache, sum).unwrap_or(recorded) != before {
        return;
    }
    let noted = bald_input_cache_io::stat_path(output).and_then(|(_, identity)| {
        let mut note = Checksum::new(&[]);
        note.bytes(MOVED);
        note.word(u64::from_le_bytes(sum));
        note.word(identity.size);
        note.word(identity.mtime_ns);
        bald_atomic_write::replace(&moved_path(cache), &note.seal()).ok()
    });
    if noted.is_none() {
        let _ = std::fs::remove_file(State::path(cache));
    }
}

/// A member's unique name (`archive(at OFFSET:member)`) without its header
/// offset and rustc's per-build unit suffix: the same member of a rebuilt
/// archive has the same key.
pub fn member_key(name: &str) -> Option<String> {
    let body = name.strip_suffix(')')?;
    let open = body.rfind("(at ")?;
    let (offset, member) = body[open + 4..].split_once(':')?;
    if offset.is_empty() || !offset.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let stable = bald_input_name::stable_input_name;
    Some(format!("{}({})", stable(&name[..open]), stable(member)))
}

/// A member's content hash, as the state keeps it.
pub fn member_content(bytes: &[u8]) -> u64 {
    bald_input_fingerprint::probe_hash(bytes).max(1)
}

/// The WebAssembly members of archive `bytes`: header offset, name, bytes.
pub fn archive_members(bytes: &[u8]) -> Option<Vec<(usize, &str, &[u8])>> {
    let (mut next, mut long_names, mut found) = (bald_ar::ARCHIVE_MAGIC.len(), &[][..], Vec::new());
    while next < bytes.len() {
        let at = next;
        let member = bald_ar::Header::at(bytes, at).ok()?.regular_member(bytes, &mut long_names)?;
        next = member.next;
        if let Some(name) = member.name.filter(|_| member.data.starts_with(b"\0asm")) {
            found.push((at, std::str::from_utf8(name).ok()?, member.data));
        }
    }
    Some(found)
}

/// As [`follow`], after an in-place patch that rewrote the archives
/// `archives` (path, bytes). A re-place knows an archive's members by
/// their bytes, which the patch changed: the state takes their hashes, or
/// a member patched and then rebuilt as it was would seem unchanged.
pub fn follow_patch(cache: &std::path::Path, before: (u64, u64), output: &std::path::Path, archives: &[(&str, &[u8])]) {
    if archives.is_empty() {
        return follow(cache, before, output);
    }
    let Some(mut state) = State::load(cache).filter(|state| state.output == before) else { return };
    let mut keys = hashbrown::HashMap::new();
    for (o, object) in state.objects.iter().enumerate() {
        if let Some(key) = member_key(&object.name) {
            keys.entry(key).and_modify(|first: &mut Option<usize>| *first = None).or_insert(Some(o));
        }
    }
    for (path, bytes) in archives {
        let Some(members) = archive_members(bytes) else {
            let _ = std::fs::remove_file(State::path(cache));
            return;
        };
        for (at, name, data) in members {
            match member_key(&format!("{path}(at {at}:{name})")).and_then(|key| keys.get(&key).copied()) {
                Some(Some(o)) => state.objects[o].content = member_content(data),
                Some(None) => {
                    let _ = std::fs::remove_file(State::path(cache));
                    return;
                }
                None => {}
            }
        }
    }
    match bald_input_cache_io::stat_path(output) {
        Some((_, identity)) => {
            state.output = (identity.size, identity.mtime_ns);
            state.save(cache);
        }
        None => {
            let _ = std::fs::remove_file(State::path(cache));
        }
    }
}

pub fn record(
    output: &std::path::Path,
    cache: &std::path::Path,
    objects: Option<Vec<(String, Object)>>,
    Facts { witnesses, ordered, strings }: Facts,
    (global_base, stack_first, room): (Option<u64>, Option<u64>, Option<(u64, u64)>),
) {
    let memory = match room {
        Some((end, limit)) => {
            bald_wasm_room::DataExtent::for_image(bald_wasm_room::data_start(global_base, stack_first), end, limit)
        }
        None => Some(bald_wasm_room::DataExtent::default()),
    };
    let stamp = bald_input_cache_io::stat_path(output).map(|(_, identity)| (identity.size, identity.mtime_ns));
    match objects.zip(stamp).zip(memory) {
        Some(((objects, output), memory)) => {
            let objects = (objects.into_iter())
                .map(|(name, object)| Object { name: bald_input_name::stable_input_name(&name).into_owned(), ..object })
                .collect();
            State { output, memory, replaced: false, objects, witnesses, ordered, strings }.save(cache);
        }
        None => {
            let _ = std::fs::remove_file(State::path(cache));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Custom, Data, Function, Node, Object, Root, State, Target, Witness};

    #[test]
    fn states_round_trip_and_reject_truncation() {
        let state = State {
            output: (69_000_000, 1234),
            memory: bald_wasm_room::DataExtent::restore(1 << 20, 3 << 20).unwrap(),
            replaced: true,
            objects: vec![Object {
                name: "rg.abc.rcgu.o".into(),
                functions: vec![Function { name: "_RNvCs1_2rg6search".into(), local: false, weak: true, body: 7 }],
                data: vec![Data {
                    name: ".L__unnamed_3".into(),
                    local: true,
                    address: 4096,
                    size: 12,
                    read_only: true,
                    weak: false,
                }],
                customs: vec![Custom { section: ".debug_info".into(), offset: 100, len: 40 }],
                dead: vec!["_RNvCs1_2rg6unused".into()],
                unplaced: (vec![3], vec![0, 2]),
                interface: vec![1, 5],
                uses: vec!["_RNvCs1_2rg4core".into(), "_RNvCs1_2rg4weak".into()],
                weak_uses: vec!["_RNvCs1_2rg4weak".into()],
                content: 77,
                bound: vec!["_RNvCs1_2rg4dead".into()],
                features: vec!["simd128".into()],
                disallowed: vec!["shared-mem".into()],
                producers: 99,
            }],
            ordered: vec!["lib.a(at 8:m.o)".into()],
            witnesses: Some(vec![
                Witness {
                    target: Target::Import { module: "wasi_snapshot_preview1".into(), name: "fd_write".into() },
                    root: Root::Constructor,
                    nodes: vec![Node {
                        unit: "rg.abc.rcgu.o".into(),
                        name: "init".into(),
                        local: true,
                        via: String::new(),
                    }],
                    import: "__imported_fd_write".into(),
                    broken: Vec::new(),
                },
                Witness {
                    target: Target::Member("libstd.rlib(std.o)".into()),
                    root: Root::Export,
                    nodes: vec![Node {
                        unit: "libstd.rlib(std.o)".into(),
                        name: "f".into(),
                        local: false,
                        via: "f".into(),
                    }],
                    import: String::new(),
                    broken: vec!["rg.abc.rcgu.o".into()],
                },
            ]),
            strings: vec![(2048, 300)],
        };
        let bytes = state.encode();
        assert_eq!(&bytes[24..32], &(1u64 << 20).to_le_bytes());
        assert_eq!(&bytes[32..40], &(3u64 << 20).to_le_bytes());
        let mut inverted = bytes[..bytes.len() - 8].to_vec();
        inverted[24..40].rotate_left(8);
        let mut invalid = super::Checksum::new(&[]);
        invalid.bytes(&inverted);
        assert!(State::decode(&invalid.seal()).is_none());
        // A recorded address off by one bit is never trusted.
        for at in 0..bytes.len() {
            let mut flipped = bytes.clone();
            flipped[at] ^= 4;
            assert!(State::decode(&flipped).is_none(), "byte {at}");
        }
        let disabled = State::default();
        assert_eq!(State::decode(&disabled.encode()), Some(disabled));
        assert_eq!(State::decode(&bytes), Some(state));
        for cut in [1, 9, bytes.len() / 2, bytes.len() - 1] {
            assert!(State::decode(&bytes[..cut]).is_none(), "{cut}");
        }
    }

    #[test]
    fn moved_outputs_are_noted_beside_the_state() {
        let dir = tempfile::tempdir().unwrap();
        let (cache, output) = (dir.path().join("cache"), dir.path().join("out.wasm"));
        let stamp = || {
            let (_, identity) = bald_input_cache_io::stat_path(&output).unwrap();
            (identity.size, identity.mtime_ns)
        };
        std::fs::write(&output, b"one").unwrap();
        let state = State { output: stamp(), ..State::default() };
        state.save(&cache);
        std::fs::write(&output, b"second").unwrap();
        // A link that did not start from the recorded output notes nothing.
        super::follow(&cache, (1, 2), &output);
        assert_eq!(State::load(&cache).unwrap().output, state.output);
        super::follow(&cache, state.output, &output);
        assert_eq!(State::load(&cache).unwrap().output, stamp());
        // A note follows the next note, not the recorded output.
        let second = stamp();
        std::fs::write(&output, b"third!!").unwrap();
        super::follow(&cache, state.output, &output);
        assert_eq!(State::load(&cache).unwrap().output, second);
        super::follow(&cache, second, &output);
        assert_eq!(State::load(&cache).unwrap().output, stamp());
        // A new state makes an old note stale, even if the note survives.
        let note = std::fs::read(super::moved_path(&cache)).unwrap();
        State { output: (5, 6), ..State::default() }.save(&cache);
        std::fs::write(super::moved_path(&cache), note).unwrap();
        assert_eq!(State::load(&cache).unwrap().output, (5, 6));
        // An output that is gone takes the state with it.
        std::fs::remove_file(&output).unwrap();
        super::follow(&cache, (5, 6), &output);
        assert!(State::load(&cache).is_none());
    }
}
