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

fn bitcode(data: &[u8]) -> bool {
    data.starts_with(b"BC\xc0\xde") || data.starts_with(&[0xde, 0xc0, 0x17, 0x0b])
}

/// Match inert metadata of native Rust/LLVM input objects. Do not treat
/// labels, referenced bytes or linker-plugin bitcode as opaque metadata.
pub fn excluded_metadata(obj: &Elf<'_>, index: usize) -> bool {
    use object::elf;
    let Some(s) = obj.sections.get(index) else { return false };
    if s.flags != u64::from(elf::SHF_EXCLUDE)
        || s.kind != elf::SHT_PROGBITS
        || s.align != 1
        || s.addr != 0
        || s.link != 0
        || s.info != 0
        || s.entsize != 0
        || s.data.len() as u64 != s.size
        || obj.symbols.iter().any(|sym| sym.section == index)
        || obj.relas.iter().any(|r| r.section == index)
    {
        return false;
    }
    match s.name {
        b".rmeta" => s.data.starts_with(b"rust\0\0\0"),
        b".rmeta-link" => s.data.ends_with(b"rust-end-file"),
        b".llvmbc" => bitcode(s.data),
        b".llvmcmd" => s.data.is_empty() && obj.sections.iter().any(|section| section.name == b".llvmbc"),
        _ => false,
    }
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

// Name, definition strength, ELF symbol type and visibility. Two groups may
// differ in contents, but must advertise the same providers for lookup.
type Exports<'a> = BTreeMap<Name<'a>, (Strength, u8, u8)>;

#[derive(Default)]
struct Object<'a> {
    member: Option<dynamic::Member<'a>>,
    bytes: &'a [u8],
    definitions: Vec<(Name<'a>, Strength)>,
    regular_winners: BTreeSet<Name<'a>>,
    non_plain: Vec<Name<'a>>,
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
        use object::elf;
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
            let common = s.section == usize::from(elf::SHN_COMMON);
            let tls = s.kind == elf::STT_TLS;
            let unsupported = |why: &str| {
                Error::Unsupported(format!("{why} for archive symbol {:?}", String::from_utf8_lossy(s.name)))
            };
            // The archive index presents GNU unique objects as concrete
            // definitions. Binding of a selected member is checked separately.
            let unique = s.bind == elf::STB_GNU_UNIQUE && s.kind == elf::STT_OBJECT && s.section != 0;
            if s.bind > elf::STB_WEAK && !unique
                || s.name.is_empty()
                || s.name.contains(&b'@')
                    && !(imports
                        && s.section == 0
                        && s.bind == elf::STB_GLOBAL
                        && s.vis == elf::STV_DEFAULT
                        && matches!(s.kind, elf::STT_NOTYPE | elf::STT_FUNC)
                        && s.name.split(|&c| c == b'@').count() == 2
                        && elf.relas.iter().any(|r| r.symbol == row))
                    && (!aliases
                        || s.section == 0
                        || (s.kind, s.bind, s.vis) != (elf::STT_FUNC, elf::STB_GLOBAL, elf::STV_DEFAULT)
                        || s.size == 0
                        || groups.get(s.section) != Some(&None)
                        || elf.relas.iter().any(|r| r.symbol == row))
                || !matches!(
                    s.kind,
                    elf::STT_NOTYPE
                        | elf::STT_OBJECT
                        | elf::STT_FUNC
                        | elf::STT_GNU_IFUNC
                        | elf::STT_TLS
                        | elf::STT_COMMON
                )
            {
                return Err(unsupported("unsupported binding, name or type"));
            }
            if common
                && (s.bind != elf::STB_GLOBAL
                    || !s.value.is_power_of_two()
                    || !matches!(s.kind, elf::STT_OBJECT | elf::STT_COMMON | elf::STT_TLS))
                || !common && s.kind == elf::STT_COMMON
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
                || !(s.kind == elf::STT_FUNC || s.section == 0 && s.kind == elf::STT_NOTYPE)
                || s.section != 0 && (s.size == 0 || groups.get(s.section) != Some(&None))
            {
                obj.non_plain.push(s.name);
            }
            if s.section != 0 {
                // Absolute definitions participate just like section-relative
                // providers. The ELF reader checked special section indices.
                let rank = if common {
                    Strength::Common
                } else if s.bind == elf::STB_WEAK {
                    Strength::Weak
                } else {
                    Strength::Strong
                };
                if !names.insert(s.name) {
                    return Err(unsupported("repeated definition in one object"));
                }
                if let Some(&Some(group)) = groups.get(s.section) {
                    obj.groups.entry(group).or_default().insert(s.name, (rank, s.kind, s.vis));
                }
                if s.vis == elf::STV_HIDDEN
                    || s.vis == elf::STV_DEFAULT
                        && matches!(
                            (s.kind, s.bind),
                            (elf::STT_FUNC, elf::STB_GLOBAL | elf::STB_WEAK) | (elf::STT_OBJECT, elf::STB_WEAK)
                        )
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

// Require the index to name every definition in member order.
fn members<'a>(input: &Input<'a>, shared: bool) -> Result<Vec<Object<'a>>, Error> {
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
        return Err(Error::Unsupported("expected an indexed GNU archive".into()));
    }
    let mut index = archive.symbols()?.ok_or_else(|| Error::Unsupported("missing archive index".into()))?;
    let mut objects = Vec::new();
    for (i, member) in archive.members().enumerate() {
        let member = member?;
        // The GNU index points to a member header, not the start of ELF data.
        if member.header().is_none_or(|h| h.name.starts_with(b"#1/")) {
            return Err(Error::Unsupported("non-GNU member header".into()));
        }
        let (offset, data) = if member.is_thin() {
            // External members have no in-archive payload or padding.
            // Their headers occupy the final contiguous run of the file.
            let distance = (thin.len() - i).checked_mul(size_of::<Header>());
            let at = distance
                .and_then(|n| bytes.len().checked_sub(n))
                .ok_or_else(|| Error::Unsupported("invalid thin member offset".into()))?;
            let data = input.thin[i].as_ref();
            if member.size() != data.len() as u64 {
                return Err(Error::Unsupported(format!("thin member {i} size mismatch")));
            }
            (at as u64, data)
        } else {
            let at = member
                .file_range()
                .0
                .checked_sub(size_of::<Header>() as u64)
                .ok_or_else(|| Error::Unsupported("invalid archive member offset".into()))?;
            (at, member.data(bytes)?)
        };
        if bitcode(data) {
            return Err(Error::Unsupported(format!("bitcode-only archive member at {offset:#x}")));
        }
        // Older rlibs store raw Rust metadata. Whole-archive still requires objects.
        if !input.native_only
            && !input.whole_archive
            && matches!(member.name(), b"lib.rmeta" | b"rust.metadata.bin")
            && data.starts_with(b"rust\0\0\0")
            && data.len() > 8
        {
            continue;
        }
        let mut obj = Object::read(data, input.native_only, shared, false).map_err(|error| match error {
            Error::Unsupported(reason) => Error::Unsupported(format!(
                "archive member {:?} at {offset:#x}: {reason}",
                String::from_utf8_lossy(member.name())
            )),
            other @ Error::Contradiction(_) => other,
        })?;
        for &(name, _) in &obj.definitions {
            let advertised = index.next().transpose()?;
            if !advertised.is_some_and(|s| s.offset().0 == offset && s.name() == name) {
                return Err(Error::Unsupported(format!("archive index mismatch at member {offset:#x}")));
            }
        }
        obj.member = Some(dynamic::Member { index: i, name: member.name(), thin: member.is_thin() });
        objects.push(obj);
    }
    if index.next().is_some() {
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

fn read<'a>(input: &Input<'a>, objects: &mut Vec<Object<'a>>, shared: bool, imports: bool) -> Result<Operand, Error> {
    let start = objects.len();
    let archive = input.bytes.starts_with(&MAGIC) || input.bytes.starts_with(&THIN_MAGIC);
    if archive {
        objects.extend(members(input, shared)?);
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
            read(input, &mut objects, entry.is_none(), dsos.is_some() && entry.is_some())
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
        scope.discharge(&operands, &mut objects, entry);
    }
    let selected = match policy::order(mode, &operands, &objects, entry, rules) {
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
