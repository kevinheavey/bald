//! Independent selection of regular and thin GNU archive members.
//! This stage sees only ordered input snapshots, before section collection.
#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, parse};
use object::archive::{Header, MAGIC, THIN_MAGIC};
use object::read::archive::{ArchiveFile, ArchiveKind};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

pub mod dynamic;
mod policy;

#[derive(Debug)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

impl From<object::Error> for Error {
    fn from(error: object::Error) -> Self {
        Self::Unsupported(error.to_string())
    }
}

pub fn excluded_metadata(obj: &Elf<'_>, index: usize) -> bool {
    bald_validate_provider::archive::excluded_metadata(obj, index)
}

/// Paths of external members, in physical order, for the invocation
/// snapshotter. A regular archive or direct object has no such dependencies.
/// GNU encodes references into nested archives with an additional ":offset";
/// those do not name a standalone file and are outside this profile.
pub fn thin_members(bytes: &[u8]) -> Result<Vec<&[u8]>, Error> {
    if !bytes.starts_with(&THIN_MAGIC) || bytes == THIN_MAGIC {
        return Ok(Vec::new());
    }
    let archive = ArchiveFile::parse(bytes)?;
    if !matches!(archive.kind(), ArchiveKind::Gnu | ArchiveKind::Gnu64) {
        return Err(Error::Unsupported("expected a GNU thin archive".into()));
    }
    let mut paths = Vec::new();
    for member in archive.members() {
        let member = member?;
        let simple_offset = member.header().is_some_and(|h| {
            let name = h.name.trim_ascii_end();
            name.len() > 1 && name[0] == b'/' && name[1..].iter().all(u8::is_ascii_digit)
        });
        if !member.is_thin() || !simple_offset || member.name().is_empty() || member.name().contains(&0) {
            return Err(Error::Unsupported("malformed or nested thin member".into()));
        }
        paths.push(member.name());
    }
    Ok(paths)
}

type Name<'a> = &'a [u8];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Strength {
    Weak,
    Common,
    Strong,
}

// Name, ELF binding, symbol type and visibility. Two groups may
// differ in contents, but must advertise the same providers for lookup.
type Exports<'a> = BTreeMap<Name<'a>, (u8, u8, u8)>;

#[derive(Default)]
struct Object<'a> {
    member: Option<dynamic::Member<'a>>,
    bytes: &'a [u8],
    definitions: Vec<(Name<'a>, Strength)>,
    regular_winners: BTreeSet<Name<'a>>,
    non_plain: Vec<(Name<'a>, bool)>,
    demands: Vec<Name<'a>>,
    tls: Vec<(Name<'a>, bool)>,
    groups: BTreeMap<Name<'a>, Exports<'a>>,
}

fn require_native(elf: &Elf<'_>) -> Result<(), Error> {
    if elf.sections.iter().any(|s| {
        s.name.starts_with(b".gnu.lto")
            || s.name.starts_with(b".gnu.offload")
            || s.name.starts_with(b".llvm.lto")
            || matches!(s.name, b".llvmbc" | b".llvmcmd")
    }) {
        return Err(Error::Unsupported("linker plugin requires native-only inputs".into()));
    }
    Ok(())
}

impl<'a> Object<'a> {
    fn read(bytes: &'a [u8], native_only: bool, aliases: bool, imports: bool) -> Result<Self, Error> {
        use object::elf::{self, STT_COMMON, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_OBJECT, STT_TLS};
        let elf = parse(bytes).map_err(|error| Error::Unsupported(error.to_string()))?;
        if elf.kind != elf::ET_REL || elf.sections.is_empty() || !elf.segments.is_empty() {
            return Err(Error::Unsupported("expected an ELF relocatable object".into()));
        }
        if native_only {
            require_native(&elf)?;
        }
        let mut obj = Self { bytes, ..Self::default() };
        let groups = bald_validate_groups::signatures(&elf).map_err(|error| Error::Unsupported(error.to_string()))?;
        for &name in groups.iter().flatten() {
            obj.groups.entry(name).or_default();
        }
        // Static archive lookup uses indexed names even for hidden or
        // protected definitions. Binding checks the actual chosen rows.
        let mut names = BTreeSet::new();
        for (row, s) in elf.symbols.into_iter().enumerate().filter(|(_, s)| s.bind != elf::STB_LOCAL) {
            let common = s.section == usize::from(elf::SHN_COMMON) && s.section >= elf.sections.len();
            let tls = s.kind == STT_TLS;
            let unsupported = |why: &str| {
                Error::Unsupported(format!("{why} for archive symbol {:?}", String::from_utf8_lossy(s.name)))
            };
            // The archive index presents GNU unique objects as concrete
            // definitions. Binding of a selected member is checked separately.
            let unique = s.bind == elf::STB_GNU_UNIQUE && (s.kind == STT_OBJECT || tls) && s.section != 0;
            if s.bind > elf::STB_WEAK && !unique
                || s.name.is_empty()
                || s.name.contains(&b'@')
                    && !bald_validate_provider::archive::versioned_symbol(
                        &s,
                        aliases,
                        imports,
                        groups.get(s.section) != Some(&None),
                        elf.relas.iter().any(|r| r.symbol == row),
                    )
                || !matches!(s.kind, STT_NOTYPE | STT_OBJECT | STT_FUNC | STT_GNU_IFUNC | STT_TLS | STT_COMMON)
            {
                return Err(unsupported("unsupported binding, name or type"));
            }
            if common
                && (s.bind != elf::STB_GLOBAL
                    || !s.value.is_power_of_two()
                    || !matches!(s.kind, STT_OBJECT | STT_COMMON | STT_TLS))
                || !common && s.kind == STT_COMMON
            {
                return Err(unsupported("invalid common definition"));
            }
            if tls
                && !common
                && s.section != 0
                && !elf.sections.get(s.section).is_some_and(|s| s.flags & u64::from(elf::SHF_TLS) != 0)
            {
                return Err(unsupported("TLS definition outside SHF_TLS"));
            }
            obj.tls.push((s.name, tls));
            if s.vis != elf::STV_DEFAULT
                || s.bind != elf::STB_GLOBAL
                || !(s.kind == STT_FUNC || s.section == 0 && s.kind == STT_NOTYPE)
                || s.section != 0 && (s.size == 0 || groups.get(s.section) != Some(&None))
            {
                obj.non_plain.push((s.name, s.section == 0));
            }
            if s.section != 0 {
                // Absolute definitions participate just like section-relative
                // providers. The ELF reader checked special section indices.
                let rank = match (common, s.bind) {
                    (true, _) => Strength::Common,
                    (_, elf::STB_WEAK) => Strength::Weak,
                    _ => Strength::Strong,
                };
                if !names.insert(s.name) {
                    return Err(unsupported("repeated definition in one object"));
                }
                if let Some(&Some(group)) = groups.get(s.section) {
                    // Hidden definitions still provide the same archive names.
                    // Bindings merges visibility even when this copy is discarded.
                    let hidden = s.vis == elf::STV_HIDDEN && matches!(s.kind, STT_FUNC | STT_OBJECT);
                    let vis = if hidden { elf::STV_DEFAULT } else { s.vis };
                    obj.groups.entry(group).or_default().insert(s.name, (s.bind, s.kind, vis));
                }
                // A regular definition, GNU unique objects included, wins
                // over a DSO's: the executable exports it, keeping its binding.
                if s.vis == elf::STV_HIDDEN
                    || s.vis == elf::STV_DEFAULT
                        && matches!(s.kind, STT_FUNC | STT_OBJECT)
                        && (matches!(s.bind, elf::STB_GLOBAL | elf::STB_WEAK) || unique)
                        && s.size > 0
                {
                    obj.regular_winners.insert(s.name);
                }
                obj.definitions.push((s.name, rank));
            } else if s.bind == elf::STB_GLOBAL {
                // Strong uses in sections that GC may drop still participate.
                obj.demands.push(s.name);
            }
        }
        Ok(obj)
    }
}

// LLD can derive lazy definitions directly from unindexed thin members.
// When present, the index must still name every definition in member order.
fn members<'a>(input: &Input<'a>, shared: bool, imports: bool, mode: Mode) -> Result<Vec<Object<'a>>, Error> {
    let bytes = input.bytes;
    let thin = thin_members(bytes)?;
    if thin.len() != input.thin.len() {
        return Err(Error::Unsupported("wrong number of thin member snapshots".into()));
    }
    if bytes == MAGIC || bytes == THIN_MAGIC {
        return Ok(Vec::new());
    }
    let archive = ArchiveFile::parse(bytes)?;
    if !matches!(archive.kind(), ArchiveKind::Gnu | ArchiveKind::Gnu64) {
        return Err(Error::Unsupported("expected a GNU archive".into()));
    }
    let mut index = archive.symbols()?;
    if index.is_none() && (mode != Mode::BaldLld || thin.is_empty()) {
        return Err(Error::Unsupported("missing archive index".into()));
    }
    let mut objects = Vec::new();
    for (i, member) in archive.members().enumerate() {
        let member = member?;
        // The GNU index points to a member header, not the start of ELF data.
        if member.header().is_none_or(|h| h.name.starts_with(b"#1/")) {
            return Err(Error::Unsupported("non-GNU member header".into()));
        }
        let bad_offset = || Error::Unsupported("invalid archive member offset".into());
        let (offset, data) = if member.is_thin() {
            // Thin headers form a contiguous run without payload or padding.
            let size = (thin.len() - i).checked_mul(size_of::<Header>()).ok_or_else(bad_offset)?;
            let at = bytes.len().checked_sub(size).ok_or_else(bad_offset)?;
            let data = input.thin[i].as_ref();
            if member.size() != data.len() as u64 {
                return Err(Error::Unsupported(format!("thin member {i} size mismatch")));
            }
            (at as u64, data)
        } else {
            let start = member.file_range().0;
            let at = start.checked_sub(size_of::<Header>() as u64).ok_or_else(bad_offset)?;
            (at, member.data(bytes)?)
        };
        if bald_validate_provider::archive::bitcode(data) {
            return Err(Error::Unsupported(format!("bitcode-only archive member at {offset:#x}")));
        }
        // Older rlibs store raw Rust metadata. Whole-archive still requires objects.
        let metadata = matches!(member.name(), b"lib.rmeta" | b"rust.metadata.bin");
        if metadata && !input.native_only && !input.whole_archive && data.starts_with(b"rust\0\0\0") && data.len() > 8 {
            continue;
        }
        let label = String::from_utf8_lossy(member.name());
        let mut obj = Object::read(data, input.native_only, shared, imports).map_err(|error| match error {
            Error::Unsupported(why) => Error::Unsupported(format!("archive member {label:?} at {offset:#x}: {why}")),
            other @ Error::Contradiction(_) => other,
        })?;
        if let Some(index) = &mut index {
            for &(name, _) in &obj.definitions {
                let advertised = index.next().transpose()?;
                if !advertised.is_some_and(|s| s.offset().0 == offset && s.name() == name) {
                    return Err(Error::Unsupported(format!("archive index mismatch at member {offset:#x}")));
                }
            }
        }
        obj.member = Some(dynamic::Member { index: i, name: member.name(), thin: member.is_thin() });
        objects.push(obj);
    }
    if index.is_some_and(|mut rows| rows.next().is_some()) {
        return Err(Error::Unsupported("extra archive index entry".into()));
    }
    Ok(objects)
}

/// Select the contract from the invocation, never from an image's contents.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// Positional GNU lookup. Decline otherwise unresolved backward pulls.
    Gnu,
    /// Partial links leave backward demands undefined for the final consumer.
    PartialGnu,
    /// Positional lookup with fallback for an isolated chain of unresolved demands.
    BaldGnu,
    /// Bald's default lazy archive mode.
    BaldLld,
}

/// An argument occurrence, including the state in force at that position.
/// Capture thin snapshots in the order returned by [`thin_members`].
#[derive(Clone, Copy, Default)]
pub struct Input<'a> {
    pub bytes: &'a [u8],
    /// A compiler plugin may inspect even unselected archive members.
    pub native_only: bool,
    pub whole_archive: bool,
    pub group: Option<usize>,
    pub thin: &'a [Arc<[u8]>],
}

struct Operand {
    objects: Range<usize>,
    lazy: bool,
    group: Option<usize>,
}

fn read<'a>(
    input: &Input<'a>,
    objects: &mut Vec<Object<'a>>,
    mode: Mode,
    shared: bool,
    imports: bool,
) -> Result<Operand, Error> {
    let start = objects.len();
    let archive = input.bytes.starts_with(&MAGIC) || input.bytes.starts_with(&THIN_MAGIC);
    if archive {
        objects.extend(members(input, shared, imports, mode)?);
    } else {
        if !input.thin.is_empty() {
            return Err(Error::Unsupported("thin snapshots on a direct object".into()));
        }
        objects.push(Object::read(input.bytes, input.native_only, shared, imports)?);
    }
    Ok(Operand { objects: start..objects.len(), lazy: archive && !input.whole_archive, group: input.group })
}

/// Return the checked ordered object slices, preserving repeated occurrences.
/// A group identifier denotes one contiguous, non-nested --start-group block.
/// Undefined demands left by selection are checked for liveness after GC.
pub fn select_with<'a>(mode: Mode, inputs: &[Input<'a>], entry: Option<&'a [u8]>) -> Result<Vec<&'a [u8]>, Error> {
    let entry = entry.or((mode != Mode::PartialGnu).then_some(b"_start"));
    ordered(mode, inputs, entry, None, None, None)
}

/// Select without DSO inputs and retain the supplying operand and member.
/// An executable supplies its resolved entry name. A library has no entry demand.
pub fn attributed<'a>(
    mode: Mode,
    inputs: &[Input<'a>],
    entry: Option<&'a [u8]>,
) -> Result<dynamic::Selection<'a>, Error> {
    attributed_with(mode, inputs, entry, None)
}

pub fn attributed_with<'a>(
    mode: Mode,
    inputs: &[Input<'a>],
    entry: Option<&'a [u8]>,
    rules: Option<&'a bald_validate_paths::symbols::Rules>,
) -> Result<dynamic::Selection<'a>, Error> {
    // Plain shared inputs require no archive policy. Preserve the library
    // checker's wider set of direct symbol versions and definitions.
    if entry.is_none() && inputs.iter().all(|i| i.bytes.starts_with(b"\x7fELF") && !i.native_only && i.thin.is_empty())
    {
        return Ok(dynamic::Selection {
            objects: inputs.iter().map(|i| i.bytes).collect(),
            owners: (0..inputs.len()).map(|i| (i, None)).collect(),
            shared: Vec::new(),
        });
    }
    let mut owners = Vec::new();
    let objects = ordered(mode, inputs, entry, None, Some(&mut owners), rules)?;
    Ok(dynamic::Selection { objects, owners, shared: Vec::new() })
}

fn ordered<'a>(
    mode: Mode,
    inputs: &[Input<'a>],
    entry: Option<&'a [u8]>,
    mut dsos: Option<&mut dynamic::Scope<'a>>,
    owners: Option<&mut dynamic::Owners<'a>>,
    rules: Option<&'a bald_validate_paths::symbols::Rules>,
) -> Result<Vec<&'a [u8]>, Error> {
    if entry.is_some_and(|entry| entry.is_empty() || entry.contains(&0)) {
        return Err(Error::Unsupported("invalid archive entry name".into()));
    }
    let mut groups = BTreeSet::new();
    let mut objects = Vec::new();
    let mut operands = Vec::new();
    for (i, input) in inputs.iter().enumerate() {
        if let Some(id) = input.group
            && (i == 0 || inputs[i - 1].group != Some(id))
            && !groups.insert(id)
        {
            return Err(Error::Unsupported(format!("discontiguous group {id}")));
        }
        // Keep DSO group positions in the static projection.
        let operand = if let Some(scope) = &mut dsos
            && input.bytes.starts_with(b"\x7fELF")
            && input.bytes.get(16..18) == Some(&[3, 0])
        {
            let objects = objects.len()..objects.len();
            scope.record(i, input).map(|()| Operand { objects, lazy: false, group: input.group })
        } else {
            let hosted = dsos.is_some() && entry.is_some();
            read(input, &mut objects, mode, entry.is_none() || hosted && mode == Mode::BaldLld, hosted)
        }
        .map_err(|e| match e {
            Error::Unsupported(reason) => Error::Unsupported(format!("input {i}: {reason}")),
            Error::Contradiction(reason) => Error::Contradiction(format!("input {i}: {reason}")),
        })?;
        operands.push(operand);
    }
    if let Some(rules) = rules {
        for obj in &mut objects {
            for demand in &mut obj.demands {
                // GNU looks for the redirected name immediately. LLD first
                // resolves the original symbol and pulls the wrapper later.
                if mode != Mode::BaldLld || demand.starts_with(b"__real_") {
                    *demand = rules.redirected(demand);
                }
            }
        }
    }
    if let (Some(scope), Some(entry)) = (&mut dsos, entry) {
        if mode == Mode::BaldLld {
            let defs = objects.iter().flat_map(|o| o.definitions.iter().map(|d| d.0));
            let uses = objects.iter().flat_map(|o| o.demands.iter().copied());
            let aliases = scope.names.executable_aliases(defs, uses).map_err(|e| Error::Unsupported(e.into()))?;
            if !aliases.is_empty() {
                for (name, _) in objects.iter_mut().flat_map(|o| &mut o.definitions) {
                    *name = aliases.get(name).copied().unwrap_or(name);
                }
            }
        }
        if rules.is_none() {
            scope.discharge(&operands, &mut objects, entry);
        }
    }
    let lld = dsos.as_deref_mut().filter(|d| d.lld);
    let selected = match policy::order(mode, &operands, &objects, entry, rules, lld) {
        // Until we've excluded interactions with the DSO set, a clash
        // in the static projection cannot establish a contradiction.
        Err(Error::Contradiction(why)) if dsos.is_some() => return Err(Error::Unsupported(why)),
        other => other?,
    };
    if entry.is_none() {
        dsos.as_deref().unwrap_or(&dynamic::Scope::default()).check_aliases(&objects, &selected)?;
    }
    if let Some(scope) = dsos {
        scope.check(&operands, &objects, &selected)?;
    }
    if let Some(owners) = owners {
        // Record the actual selected occurrence, even when a repeated
        // archive shares the very same immutable buffer.
        let file = |i| operands.partition_point(|op| op.objects.end <= i);
        *owners = selected.iter().map(|&i| (file(i), objects[i].member)).collect();
    }
    Ok(selected.into_iter().map(|i| objects[i].bytes).collect())
}

fn positional<'a>(inputs: &[&'a [u8]]) -> Result<Vec<Input<'a>>, Error> {
    if inputs.iter().any(|bytes| bytes.starts_with(&THIN_MAGIC)) {
        return Err(Error::Unsupported("thin archive without invocation".into()));
    }
    Ok(inputs.iter().map(|&bytes| Input { bytes, ..Input::default() }).collect())
}

/// Direct -r has GNU positional semantics and no implicit entry demand.
pub fn select_partial<'a>(inputs: &[&'a [u8]]) -> Result<Vec<&'a [u8]>, Error> {
    Ok(attributed(Mode::PartialGnu, &positional(inputs)?, None)?.objects)
}

/// Original positional contract: regular GNU archives, -e _start, no groups.
pub fn select<'a>(inputs: &[&'a [u8]]) -> Result<Vec<&'a [u8]>, Error> {
    select_with(Mode::Gnu, &positional(inputs)?, None)
}
