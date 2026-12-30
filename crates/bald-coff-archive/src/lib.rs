use anyhow::{Context, Result, bail};
use bald_ar::{ARCHIVE_MAGIC, THIN_MAGIC};
use bald_binary_read::FixedRecord;
use bald_error::implementation::integer_context as int_context;
use bstr::BString;
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};

const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
const IMAGE_FILE_MACHINE_ARM64: u16 = 0xAA64;
const IMAGE_FILE_MACHINE_I386: u16 = 0x14C;
const IMAGE_FILE_MACHINE_ARM64EC: u16 = 0xA641;
const IMAGE_FILE_MACHINE_ARM64X: u16 = 0xA64E;

pub fn is_archive(data: &[u8]) -> bool {
    data.starts_with(ARCHIVE_MAGIC) || data.starts_with(THIN_MAGIC)
}

pub const IMPORT_TYPE_CODE: u16 = 0;
pub const IMPORT_TYPE_DATA: u16 = 1;
pub const IMPORT_TYPE_CONST: u16 = 2;
pub const IMPORT_NAME_ORDINAL: u16 = 0;
pub const IMPORT_NAME_NAME: u16 = 1;
pub const IMPORT_NAME_NOPREFIX: u16 = 2;
pub const IMPORT_NAME_UNDECORATE: u16 = 3;
pub const IMPORT_NAME_EXPORTAS: u16 = 4;

#[derive(Clone, Debug)]
pub struct ShortImport {
    pub machine: u16,
    pub dll: BString,
    pub name: BString,
    pub import_name: BString,
    pub import_type: u16,
    pub name_type: u8,
    /// The provider was a directly linked DLL, rather than an import archive.
    pub direct_dll: bool,
    pub ordinal_or_hint: u16,
    /// The import library that provided it, as the link named it; empty
    /// until extraction selects the member.
    pub library: String,
    /// Where the link found it: the library's input index and the member's
    /// offset. lld-link meets import members in this order.
    pub member: (usize, u64),
}

impl ShortImport {
    /// The union word is a hint for every named import, including EXPORTAS.
    /// In particular, zero is a valid ordinal and a valid hint.
    pub fn ordinal(&self) -> Option<u16> {
        (u16::from(self.name_type) == IMPORT_NAME_ORDINAL).then_some(self.ordinal_or_hint)
    }

    /// Stable cache/GUID identity, including the provider's ordering policy.
    /// Ordinary import records retain their original two-byte encoding.
    pub fn identity_name_type(&self) -> u16 {
        u16::from(self.name_type) | (u16::from(self.direct_dll) << 8)
    }
}

#[derive(Clone, Copy)]
pub enum Member<'a> {
    Coff(&'a [u8]),
    Thin(&'a std::path::Path),
    Import(&'a [u8]),
    Meta,
}

/// Eager bitcode members retain their compiler identity after whole-archive expansion.
pub type BitcodeMembers = rustc_hash::FxHashMap<(usize, usize), BitcodeMember>;

pub enum BitcodeMember {
    Embedded { archive: PathBuf, name: String, offset: u64 },
    Thin(PathBuf),
}

impl BitcodeMember {
    pub fn from_archive(archive: &Path, data: &[u8], offset: u64) -> Result<Self> {
        let name = bitcode_name(data, offset)?;
        if data.starts_with(THIN_MAGIC) {
            Ok(Self::Thin(thin_bitcode_path(archive, name)))
        } else {
            Ok(Self::Embedded { archive: archive.to_owned(), name: name.to_owned(), offset })
        }
    }

    pub fn identifier(&self, suffix: Option<&str>) -> Result<String> {
        match self {
            Self::Thin(path) => thin_bitcode_identifier(path),
            Self::Embedded { archive, name, offset } => embedded_bitcode_identifier(archive, name, *offset, suffix),
        }
    }
}

pub fn bitcode_member_identifier(archive: &Path, data: &[u8], offset: u64, suffix: Option<&str>) -> Result<String> {
    let name = bitcode_name(data, offset)?;
    if data.starts_with(THIN_MAGIC) {
        // A distributed backend opens the thin member as a loose file.
        return thin_bitcode_identifier(&thin_bitcode_path(archive, name));
    }
    embedded_bitcode_identifier(archive, name, offset, suffix)
}

fn bitcode_name(data: &[u8], offset: u64) -> Result<&str> {
    std::str::from_utf8(stored_member_name(data, offset)?).context("ThinLTO archive member name is not UTF-8")
}

fn thin_bitcode_path(archive: &Path, name: &str) -> PathBuf {
    archive.parent().unwrap_or_else(|| Path::new(".")).join(name)
}

fn thin_bitcode_identifier(path: &Path) -> Result<String> {
    Ok(path.to_str().context("ThinLTO archive member path is not UTF-8")?.to_owned())
}

fn embedded_bitcode_identifier(archive: &Path, name: &str, offset: u64, suffix: Option<&str>) -> Result<String> {
    let member = name.rsplit(['/', '\\']).next().unwrap_or(name);
    if let Some(replacement) = suffix {
        let (old, new) = replacement.split_once(';').context("invalid ThinLTO suffix replacement")?;
        if let Some(stem) = member.strip_suffix(old) {
            return Ok(format!("{}{stem}{new}{offset}", archive.display()));
        }
    }
    Ok(format!("{}{member}{offset}", archive.display()))
}

#[derive(Clone)]
pub struct Archive<'a> {
    pub members: Vec<(u64, Member<'a>)>,
    /// Each member's stored name, long names resolved, the GNU `/`
    /// terminator removed, and made stable as `bald_input_name` does input
    /// paths (rustc's per-invocation object names). Empty for linker and
    /// long-name members, and for names more than one member shares.
    pub names: Vec<std::borrow::Cow<'a, str>>,
    pub index: Vec<(&'a [u8], u64)>,
    /// Whether a COFF second linker member follows the first. lld-link (and
    /// link.exe) then walk the symbol table in its name-sorted order; `index`
    /// keeps the first member's order.
    pub sorted_index: Traversal,
}

impl<'a> Archive<'a> {
    pub fn parse(par: &bald_par::Par, data: &'a [u8]) -> Result<Archive<'a>> {
        Self::parse_walking::<true>(Some(par), data)
    }

    /// [`Self::parse`] on this thread alone: for a link that has not forked
    /// yet, which must start no thread pool (its threads' locks, held at the
    /// fork, would stay held in the child).
    pub fn parse_serial(data: &'a [u8]) -> Result<Archive<'a>> {
        Self::parse_walking::<true>(None, data)
    }

    /// [`Self::parse_serial`] with empty names, in the index as well: for a
    /// reader of the offsets alone, which a long index has few of.
    pub fn parse_offsets(data: &'a [u8]) -> Result<Archive<'a>> {
        Self::parse_walking::<false>(None, data)
    }

    fn parse_walking<const NAMES: bool>(par: Option<&bald_par::Par>, data: &'a [u8]) -> Result<Archive<'a>> {
        if !is_archive(data) {
            bail!("not an archive");
        }
        let mut index = Vec::new();
        let mut linker_member_seen = false;
        let mut sorted_index = Traversal::MemberOrder;
        let thin = data.starts_with(THIN_MAGIC);
        let mut long_names = &[][..];
        let mut linker = Linker::Read {
            par,
            named: NAMES,
            index: &mut index,
            seen: &mut linker_member_seen,
            sorted: &mut sorted_index,
        };
        // The leading linker and long-name members, then the rest.
        let prefix = walk::<true>(data, ARCHIVE_MAGIC.len(), data.len(), thin, &mut long_names, &mut linker)?
            .expect("a serial walk reads linker members");
        let Walked { mut members, mut names, next, at_eof } = prefix;
        if !at_eof && next < data.len() {
            let rest = match par.filter(|_| !thin).and_then(|par| walk_in_chunks(par, data, next, long_names, &linker))
            {
                Some(rest) => rest,
                None => walk::<false>(data, next, data.len(), thin, &mut long_names, &mut linker)?
                    .expect("a serial walk reads linker members"),
            };
            members.extend(rest.members);
            names.extend(rest.names);
        }
        // The walk reads members in increasing offset order, and symbol
        // indexes usually list them in that order too: advance through both,
        // searching only for an entry that goes back. Hashing every offset
        // of a 21,000-member import library cost more.
        debug_assert!(members.windows(2).all(|pair| pair[0].0 < pair[1].0));
        let mut cursor = 0;
        let mut names_member = |offset: u64| {
            if members.get(cursor).is_none_or(|&(at, _)| at > offset) {
                cursor = 0;
            }
            while members.get(cursor).is_some_and(|&(at, _)| at < offset) {
                cursor += 1;
                if members.get(cursor).is_some_and(|&(at, _)| at < offset) && cursor % 64 == 0 {
                    cursor = members.partition_point(|&(at, _)| at < offset);
                }
            }
            members.get(cursor).is_some_and(|&(at, ref member)| at == offset && !matches!(member, Member::Meta))
        };
        if let Some((_, offset)) = index.iter().find(|&&(_, offset)| !names_member(offset)) {
            bail!("archive symbol index names missing member at {offset:#x}");
        }
        if !NAMES {
            names.fill("".into());
            return Ok(Archive { members, names, index, sorted_index });
        }
        let mut seen = rustc_hash::FxHashMap::with_capacity_and_hasher(names.len(), Default::default());
        let mut shared = Vec::new();
        for (at, name) in names.iter().enumerate() {
            if let Some(first) = seen.insert(name.clone(), at) {
                shared.extend([first, at]);
            }
        }
        for at in shared {
            names[at] = "".into();
        }
        Ok(Archive { members, names, index, sorted_index })
    }
}

/// Members in file order, by header offset.
pub type MemberList<'a> = Vec<(u64, Member<'a>)>;
/// A symbol index: each name and its member's header offset.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Traversal {
    #[default]
    MemberOrder,
    NameOrder,
}
impl Traversal {
    pub fn by_name(self) -> bool {
        self == Self::NameOrder
    }
}
pub type SymbolIndex<'a> = Vec<(&'a [u8], u64)>;

/// An archive's members: all of them, walked, or read one at a time at the
/// offsets its symbol index gives, as lld reads a member only when a link
/// pulls it in (a ripgrep MinGW link pulls a few hundred of 30,000).
#[derive(Clone)]
pub struct Members<'a>(Storage<'a>);
#[derive(Clone)]
enum Storage<'a> {
    Indexed { data: &'a [u8], long_names: &'a [u8], thin: bool },
    Walked(MemberList<'a>, Vec<std::borrow::Cow<'a, str>>),
}

impl Default for Members<'_> {
    /// No members.
    fn default() -> Self {
        Members::walked(Vec::new(), Vec::new())
    }
}

impl<'a> Members<'a> {
    /// Members already walked, with their names (`Archive`'s).
    pub fn walked(members: MemberList<'a>, names: Vec<std::borrow::Cow<'a, str>>) -> Self {
        Members(Storage::Walked(members, names))
    }

    /// The member whose header is at `offset`, and its stable name: a walked
    /// archive's ("" for a name members share), or else this member's own.
    pub fn get(&self, offset: u64) -> Option<(Member<'a>, std::borrow::Cow<'a, str>)> {
        let (data, thin, long_names) = match &self.0 {
            Storage::Indexed { data, thin, long_names } => (*data, *thin, *long_names),
            Storage::Walked(members, names) => {
                let at = members.binary_search_by_key(&offset, |&(at, _)| at).ok()?;
                return Some((members[at].1, names.get(at)?.clone()));
            }
        };
        let at = usize::try_from(offset).ok().filter(|&at| at >= ARCHIVE_MAGIC.len() && at < data.len())?;
        let walked = walk::<false>(data, at, at + 1, thin, &mut { long_names }, &mut Linker::Refuse).ok()??;
        let ((read, member), name) = walked.members.into_iter().zip(walked.names).next()?;
        (read == offset && !matches!(member, Member::Meta)).then_some((member, name))
    }

    /// Every member, in file order, when walked (`None` when read lazily).
    pub fn all(&self) -> Option<&[(u64, Member<'a>)]> {
        match &self.0 {
            Storage::Walked(members, _) => Some(members),
            Storage::Indexed { .. } => None,
        }
    }
}

impl<'a> Archive<'a> {
    /// The symbol index and the members read lazily from it; a walk of every
    /// member (`Archive::parse`) for an archive without an index.
    pub fn parse_index(par: &bald_par::Par, data: &'a [u8]) -> Result<(SymbolIndex<'a>, Traversal, Members<'a>)> {
        if !is_archive(data) {
            bail!("not an archive");
        }
        let (mut index, mut seen, mut sorted_index) = (Vec::new(), false, Traversal::MemberOrder);
        let thin = data.starts_with(THIN_MAGIC);
        let mut long_names = &[][..];
        let mut linker =
            Linker::Read { par: Some(par), named: true, index: &mut index, seen: &mut seen, sorted: &mut sorted_index };
        walk::<true>(data, ARCHIVE_MAGIC.len(), data.len(), thin, &mut long_names, &mut linker)?;
        if index.is_empty() {
            let archive = Archive::parse(par, data)?;
            return Ok((archive.index, archive.sorted_index, Members::walked(archive.members, archive.names)));
        }
        Ok((index, sorted_index, Members(Storage::Indexed { data, long_names, thin })))
    }
}

/// What the leading members (linker members, long names) set, for a walk.
enum Linker<'s, 'a> {
    /// Read them, as the serial walk does: a long index with `par`, and only
    /// its offsets if it is not to be `named`.
    Read {
        par: Option<&'s bald_par::Par>,
        named: bool,
        index: &'s mut Vec<(&'a [u8], u64)>,
        seen: &'s mut bool,
        sorted: &'s mut Traversal,
    },
    /// A chunk of a parallel walk: such a member stops it.
    Refuse,
}

struct Walked<'a> {
    members: Vec<(u64, Member<'a>)>,
    names: Vec<std::borrow::Cow<'a, str>>,
    /// The offset after the last member read.
    next: usize,
    /// Whether the last member ended at the end of the file.
    at_eof: bool,
}

/// Below this, an archive is walked serially.
const CHUNKED_WALK_BYTES: usize = 4 << 20;

/// Walk the members after `start` in parallel chunks that begin at member
/// headers the symbol index names, or `None` to walk serially. A chunk
/// counts only if its serial walk ends exactly where the next one begins,
/// so the chunks lie on the chain of headers a serial walk follows and
/// together read the same members. Anything else (a linker or long-name
/// member, a misplaced index offset, an error) falls back to the serial walk,
/// which reports any error as it would have.
fn walk_in_chunks<'a>(
    par: &bald_par::Par,
    data: &'a [u8],
    start: usize,
    long_names: &'a [u8],
    linker: &Linker<'_, 'a>,
) -> Option<Walked<'a>> {
    use rayon::prelude::*;
    let Linker::Read { index, .. } = linker else { return None };
    // Told before asking rayon of its width: asking starts the global pool,
    // which a small archive read before the link forks must not (its
    // threads' locks, held at the fork, stay held in the child).
    if data.len() < CHUNKED_WALK_BYTES {
        return None;
    }
    let chunks = (rayon::current_num_threads() * 2).min((data.len() - start) / (512 << 10));
    if chunks < 2 {
        return None;
    }
    // The first index offset in each equal byte range starts a chunk.
    let span = data.len() - start;
    let mut firsts = vec![usize::MAX; chunks];
    for &(_, offset) in index.iter() {
        let offset = usize::try_from(offset).ok()?;
        if offset > start && offset < data.len() {
            let bucket = (offset - start) * chunks / span;
            firsts[bucket] = firsts[bucket].min(offset);
        }
    }
    let mut starts: Vec<usize> =
        std::iter::once(start).chain(firsts.into_iter().filter(|&f| f != usize::MAX)).collect();
    starts.dedup();
    if starts.len() < 2 {
        return None;
    }
    let walked: Vec<Option<Walked<'a>>> = par
        .into_iter(0..starts.len())
        .map(|i| {
            let stop = starts.get(i + 1).copied().unwrap_or(data.len());
            let walked =
                walk::<false>(data, starts[i], stop, false, &mut { long_names }, &mut Linker::Refuse).ok()??;
            let continues = i + 1 == starts.len() || (walked.next == stop && !walked.at_eof);
            continues.then_some(walked)
        })
        .collect();
    let mut rest = Walked { members: Vec::new(), names: Vec::new(), next: start, at_eof: false };
    for walked in walked {
        let walked = walked?;
        rest.members.extend(walked.members);
        rest.names.extend(walked.names);
        (rest.next, rest.at_eof) = (walked.next, walked.at_eof);
    }
    Some(rest)
}

/// Read the members from `off` while they start before `stop`, or, with
/// `leading`, only the linker and long-name members before the first other
/// one. `None` when a `Linker::Refuse` walk meets such a member.
fn walk<'a, const LEADING: bool>(
    data: &'a [u8],
    mut off: usize,
    stop: usize,
    thin: bool,
    long_names: &mut &'a [u8],
    linker: &mut Linker<'_, 'a>,
) -> Result<Option<Walked<'a>>> {
    let mut members = Vec::new();
    let mut names = Vec::new();
    let mut at_eof = false;
    while off < stop {
        let Stored { name, body, external, at_eof: last, next } = stored(data, off, thin)?;
        let leading_member = is_linker_member(name);
        if LEADING && !leading_member {
            break;
        }
        let member = if leading_member {
            let Linker::Read { par, named, index, seen, sorted } = linker else { return Ok(None) };
            if matches!(name, b"__.SYMDEF" | b"__.SYMDEF SORTED" | b"__.SYMDEF_64" | b"__.SYMDEF_64 SORTED") {
                if !**seen {
                    parse_bsd_linker_member(body, index, name.starts_with(b"__.SYMDEF_64"))?;
                }
                **seen = true;
            } else if matches!(name, b"/" | b"/SYM64/" | b"") {
                if **seen && name == b"/" {
                    **sorted = Traversal::NameOrder;
                }
                if !**seen {
                    parse_first_linker_member((*par, *named), body, index, name == b"/SYM64/")?;
                }
                **seen = true;
            } else if name == b"//" {
                *long_names = body;
            }
            // `/<ECSYMBOLS>/`: an ARM64X library's index of its ARM64EC
            // symbols. This reads the native index, as lld-link does for an
            // ARM64 image; an ARM64EC link reads the library through
            // `bald_pe_arm64ec_archive::ec_view`, whose one index is the EC one.
            Member::Meta
        } else if external {
            let digits = name.strip_prefix(b"/").and_then(|digits| std::str::from_utf8(digits).ok());
            let path = if let Some(offset) = digits {
                let offset: usize =
                    offset.trim_end_matches('/').trim().parse().context("invalid thin archive name offset")?;
                let entry = long_names.get(offset..).context("thin archive name offset is out of bounds")?;
                let end = bald_ar::long_name_end::<0>(entry).context("unterminated thin archive member name")?;
                &entry[..end]
            } else {
                name.strip_suffix(b"/").unwrap_or(name)
            };
            if path.is_empty() {
                bail!("empty thin archive member path");
            }
            Member::Thin(thin_path(path)?)
        } else {
            contents(body)?
        };
        names.push(match member {
            Member::Meta => "".into(),
            Member::Thin(path) => path_identity(path),
            Member::Coff(_) | Member::Import(_) => {
                stable_name(member_name(name, long_names).context("invalid or unterminated archive member name")?)
            }
        });
        members.push((off as u64, member));
        off = next;
        if last {
            at_eof = true;
            break;
        }
    }
    Ok(Some(Walked { members, names, next: off, at_eof }))
}

/// A member as its header has it. It may be a table of the archive itself.
struct Stored<'a> {
    /// Without padding. BSD tools put a long one before the contents.
    name: &'a [u8],
    body: &'a [u8],
    /// The contents are in a file of that name, and `body` is empty.
    external: bool,
    /// Whether it ends where the file does. The last one has no pad there.
    at_eof: bool,
    /// Where the next header is, if it isn't the last.
    next: usize,
}

/// The member whose header is at `off`.
#[inline]
fn stored(data: &[u8], off: usize, thin: bool) -> Result<Stored<'_>> {
    let header = match bald_ar::Header::at(data, off) {
        Ok(header) => header,
        Err(bald_ar::HeaderError::Truncated) => bail!("truncated archive member header at {off:#x}"),
        Err(bald_ar::HeaderError::InvalidTrailer) => bail!("invalid archive member header at {off:#x}"),
    };
    let name = header.name_field().trim_ascii_end();
    // Digits then spaces, as every archiver writes, without UTF-8
    // checks; anything else takes the general parse and its errors.
    let size = match bald_ar::decimal_field(header.size_field()) {
        Some(size) => size,
        None => spelled_size(header.size_field(), off)?,
    };
    let start = header.body_start();
    let external = thin && !matches!(name, b"/" | b"//" | b"/SYM64/" | b"/<ECSYMBOLS>/" | b"");
    let size = if external { 0 } else { size };
    let body = bald_ar::member_body(data, start, size)
        .with_context(|| format!("archive member at {off:#x} extends past end of file"))?;
    let end = start + size;
    let next = bald_ar::align2(end).context("archive member alignment overflow")?;
    let (name, body) = match name.strip_prefix(b"#1/") {
        Some(length) if !thin => {
            bald_ar::inline_name(length, body).context("invalid BSD archive inline member name")?
        }
        _ => (name, body),
    };
    Ok(Stored { name, body, external, at_eof: end == data.len(), next })
}

#[cold]
fn spelled_size(field: &[u8], off: usize) -> Result<usize> {
    let text = std::str::from_utf8(field).context("archive member size is not ASCII")?.trim();
    text.parse().with_context(|| format!("invalid archive member size `{text}` at {off:#x}"))
}

/// Whether a member is a table of the archive.
#[inline]
fn is_linker_member(name: &[u8]) -> bool {
    matches!(
        name,
        b"" | b"/"
            | b"//"
            | b"/SYM64/"
            | b"/<ECSYMBOLS>/"
            | b"__.SYMDEF"
            | b"__.SYMDEF SORTED"
            | b"__.SYMDEF_64"
            | b"__.SYMDEF_64 SORTED"
    )
}

/// What a member of a regular archive is, by its first bytes.
#[inline]
fn contents(body: &[u8]) -> Result<Member<'_>> {
    let anonymous = !is_bigobj(body)
        && FixedRecord::<4>::at(body, 0)
            .is_some_and(|prefix| prefix.u16_le::<0>() == 0 && prefix.u16_le::<2>() == 0xffff);
    if !anonymous {
        return Ok(Member::Coff(body));
    }
    if FixedRecord::<8>::at(body, 0).is_some_and(|header| header.u16_le::<6>() == IMAGE_FILE_MACHINE_ARM64X) {
        return Ok(Member::Meta);
    }
    if FixedRecord::<6>::at(body, 0).is_some_and(|header| header.u16_le::<4>() != 0) {
        // An anonymous object, not an import (version 0): MSVC's
        // /GL objects. As in lld-link, it is refused only if
        // extraction selects it, not for being in the library.
        return Ok(Member::Coff(body));
    }
    // Validate every member eagerly, but retain the borrowed
    // record and allocate its strings only if archive
    // extraction actually selects it.
    parse_short_import_ref(body)?;
    Ok(Member::Import(body))
}

/// Whether a thin archive's member file is a short import object, read as
/// the same bytes stored inline would be.
pub fn is_short_import(body: &[u8]) -> bool {
    !is_bigobj(body)
        && FixedRecord::<8>::at(body, 0).is_some_and(|header| {
            header.u16_le::<0>() == 0
                && header.u16_le::<2>() == 0xffff
                && header.u16_le::<4>() == 0
                && header.u16_le::<6>() != IMAGE_FILE_MACHINE_ARM64X
        })
}

/// Borrow native member paths without an allocation or Unicode normalization.
#[inline]
fn thin_path(bytes: &[u8]) -> Result<&std::path::Path> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        Ok(std::path::Path::new(std::ffi::OsStr::from_bytes(bytes)))
    }
    #[cfg(not(unix))]
    {
        Ok(std::path::Path::new(std::str::from_utf8(bytes).context("thin archive path is not UTF-8 on this host")?))
    }
}

/// String-only retained object labels must never alias lossy Unicode paths.
/// The NUL tag cannot occur in a filesystem path and forces unsupported
/// native manifest reopening to fall back rather than open a different file.
#[inline]
pub fn path_identity(path: &std::path::Path) -> std::borrow::Cow<'_, str> {
    bald_input_file_name::of_path(path)
}

fn stable_name(name: &[u8]) -> std::borrow::Cow<'_, str> {
    match bald_input_file_name::encode(name) {
        std::borrow::Cow::Borrowed(text) => bald_input_name::stable_input_name(text),
        std::borrow::Cow::Owned(text) => bald_input_name::stable_input_name(&text).into_owned().into(),
    }
}

/// The original member spelling for compiler identities, including duplicate names.
/// Normal archive indexing uses stable names instead; this is only needed by
/// distributed ThinLTO. Resolve a long-name table from the metadata prefix.
pub fn stored_member_name(data: &[u8], offset: u64) -> Result<&[u8]> {
    let offset = usize::try_from(offset)?;
    let header = bald_ar::Header::at(data, offset).ok().context("invalid archive member header")?;
    let field = header.name_field().trim_ascii_end();
    let mut long_names = &[][..];
    if field.starts_with(b"/") {
        let mut at = ARCHIVE_MAGIC.len();
        while at < offset {
            let prefix = bald_ar::Header::at(data, at).ok().context("invalid archive metadata header")?;
            // An ARM64EC archive's EC symbol index precedes the long-name table.
            if prefix.name_field().starts_with(b"/<ECSYMBOLS>/") {
                at = bald_ar::decimal_field(prefix.size_field())
                    .and_then(|size| bald_ar::next_member(prefix.body_start(), size))
                    .context("invalid archive metadata")?;
                continue;
            }
            let member = prefix.regular_member(data, &mut long_names).context("invalid archive metadata")?;
            if !long_names.is_empty() {
                break;
            }
            at = member.next;
        }
    }
    if field.starts_with(b"#1/") {
        return header
            .regular_member(data, &mut long_names)
            .and_then(|member| member.name)
            .context("invalid BSD archive member name");
    }
    member_name(field, long_names).context("invalid archive member name")
}

/// A header's inline bytes or its entry in the GNU long-name table.
fn member_name<'a>(field: &'a [u8], long_names: &'a [u8]) -> Option<&'a [u8]> {
    let Some(offset) = field.strip_prefix(b"/") else {
        return Some(field.strip_suffix(b"/").unwrap_or(field));
    };
    let offset = match bald_ar::decimal_field(offset) {
        Some(offset) => offset,
        None => std::str::from_utf8(offset).ok()?.trim().parse::<usize>().ok()?,
    };
    let entry = long_names.get(offset..)?;
    let end = bald_ar::long_name_end::<0>(entry)?;
    Some(&entry[..end])
}

fn parse_first_linker_member<'a>(
    (par, named): (Option<&bald_par::Par>, bool),
    body: &'a [u8],
    index: &mut Vec<(&'a [u8], u64)>,
    wide: bool,
) -> Result<()> {
    let word = |at| {
        if wide {
            bald_binary_read::read_u64_be(body, at)
        } else {
            bald_binary_read::read_u32_be(body, at).map(u64::from)
        }
    };
    let width = if wide { 8 } else { 4 };
    let count = usize::try_from(word(0).context("archive linker member is too small")?)
        .map_err(|e| int_context(e, "archive symbol count exceeds memory"))?;
    let names_start =
        bald_binary_read::array_end(body, width, count, width).context("archive symbol index is truncated")?;
    if !named {
        index.extend((0..count).map(|i| (&[][..], word(width + i * width).unwrap())));
        // The names of an object follow each other.
        index.dedup();
        return Ok(());
    }
    // Below a megabyte of names, one thread is as fast.
    if let Some(par) = par.filter(|_| body.len() - names_start >= 1 << 20 && index.is_empty())
        && let Some(names) = index_names(par, &body[names_start..], count)
    {
        use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
        index.reserve(count);
        par.extend(index, par.iter(&names).enumerate().map(|(i, &name)| (name, word(width + i * width).unwrap())));
        return Ok(());
    }
    let mut name_cur = names_start;
    index.reserve(count);
    for i in 0..count {
        let offset = word(width + i * width).unwrap();
        let rest = body.get(name_cur..).context("archive symbol index has fewer names than offsets")?;
        let length = memchr::memchr(0, rest).context("archive symbol-index name is not NUL-terminated")?;
        if length == 0 {
            bail!("archive symbol index has an empty symbol name");
        }
        index.push((&rest[..length], offset));
        name_cur += length + 1;
    }
    Ok(())
}

/// The first `count` of the NUL-terminated `names`; `None` if there are
/// fewer or one is empty, for the serial reader to report.
fn index_names<'a>(par: &bald_par::Par, names: &'a [u8], count: usize) -> Option<Vec<&'a [u8]>> {
    use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
    const CHUNK: usize = 1 << 18;
    // Each name is of the chunk with its terminator.
    let ends: Vec<Vec<usize>> = (par.chunks(names, CHUNK).enumerate())
        .map(|(chunk, bytes)| memchr::memchr_iter(0, bytes).map(|at| chunk * CHUNK + at).collect())
        .collect();
    let starts: Vec<usize> = std::iter::once(0)
        .chain(ends.iter().scan(0, |start, ends| {
            *start = ends.last().map_or(*start, |end| end + 1);
            Some(*start)
        }))
        .collect();
    let mut found: Vec<Vec<&[u8]>> = (par.iter(&ends).zip(&starts))
        .map(|(ends, &start)| {
            let mut start = start;
            ends.iter().map(|&end| &names[std::mem::replace(&mut start, end + 1)..end]).collect()
        })
        .collect();
    let mut left = count;
    for names in &mut found {
        names.truncate(left);
        left -= names.len();
    }
    let whole = left == 0 && par.iter(&found).all(|names| names.iter().all(|name| !name.is_empty()));
    whole.then(|| bald_parallel_write::par_flatten(par, found))
}

/// BSD ranlib tables use byte lengths and (string offset, member offset)
/// pairs, unlike Microsoft's big-endian count followed by member offsets.
fn parse_bsd_linker_member<'a>(body: &'a [u8], index: &mut Vec<(&'a [u8], u64)>, wide: bool) -> Result<()> {
    let width = if wide { 8 } else { 4 };
    let word = |at, big| -> Option<u64> {
        match (wide, big) {
            (true, true) => bald_binary_read::read_u64_be(body, at),
            (true, false) => bald_binary_read::read_u64_le(body, at),
            (false, true) => bald_binary_read::read_u32_be(body, at).map(u64::from),
            (false, false) => bald_binary_read::read_u32_le(body, at).map(u64::from),
        }
    };
    // Either endian is used by BSD archives; only one normally fits the file.
    let layout = |big| -> Option<(usize, &'a [u8])> {
        let size = usize::try_from(word(0, big)?).ok()?;
        if !size.is_multiple_of(2 * width) {
            return None;
        }
        let end = bald_binary_read::range_end(body, width, size)?;
        let strings_size = usize::try_from(word(end, big)?).ok()?;
        let strings = bald_binary_read::slice(body, end.checked_add(width)?, strings_size)?;
        Some((size / (2 * width), strings))
    };
    let (big, (count, strings)) = layout(false)
        .map(|layout| (false, layout))
        .or_else(|| layout(true).map(|layout| (true, layout)))
        .context("invalid BSD archive symbol-index layout")?;
    index.reserve(count);
    for i in 0..count {
        let at = width + i * 2 * width;
        let string = usize::try_from(word(at, big).unwrap())
            .map_err(|e| int_context(e, "BSD archive string offset exceeds usize"))?;
        let name = strings.get(string..).context("BSD archive symbol name is out of bounds")?;
        let end = memchr::memchr(0, name).context("unterminated BSD archive symbol name")?;
        if end == 0 {
            bail!("empty BSD archive symbol name");
        }
        index.push((&name[..end], word(at + width, big).unwrap()));
    }
    Ok(())
}

pub const MSVC_GL_CLASS: [u8; 16] =
    [0x38, 0xfe, 0xb3, 0x0c, 0xa5, 0xd9, 0xab, 0x4d, 0xac, 0x9b, 0xd6, 0xb6, 0x22, 0x26, 0x53, 0xc2];

/// Short imports and bigobj share the anonymous prefix but differ in version and class.
pub fn is_msvc_gl(data: &[u8]) -> bool {
    data.starts_with(&[0, 0, 255, 255, 1, 0]) && data.get(12..28) == Some(&MSVC_GL_CLASS)
}

/// Request a second pass only on reaching a selected /GL object.
#[derive(Debug)]
pub struct MsvcGl;

impl std::fmt::Display for MsvcGl {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("MSVC /GL input requires /LTCG")
    }
}

#[doc(hidden)]
pub fn is_bigobj(body: &[u8]) -> bool {
    body.starts_with(&[0, 0, 0xff, 0xff])
        && body.get(12..28)
            == Some(&[0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8])
}

#[doc(hidden)]
pub fn parse_short_import(body: &[u8]) -> Result<ShortImport> {
    let import = parse_short_import_ref(body)?;
    // An ARM64EC import names a function by its ARM64EC spelling: the
    // import is of its plain name, as lld-link reads it.
    let demangled =
        (import.machine == IMAGE_FILE_MACHINE_ARM64EC).then(|| bald_pe_arm64ec_names::demangled(import.name)).flatten();
    Ok(ShortImport {
        machine: import.machine,
        dll: import.dll.into(),
        name: demangled.map_or_else(|| import.name.into(), BString::from),
        import_name: import.import_name.into(),
        import_type: import.import_type,
        name_type: import.name_type as u8,
        direct_dll: false,
        ordinal_or_hint: import.ordinal_or_hint,
        library: String::new(),
        member: (0, 0),
    })
}

struct ShortImportRef<'a> {
    machine: u16,
    dll: &'a [u8],
    name: &'a [u8],
    import_name: &'a [u8],
    import_type: u16,
    name_type: u16,
    ordinal_or_hint: u16,
}

/// The text before the first NUL, and what follows that.
fn nul_terminated(text: &[u8]) -> Option<(&[u8], &[u8])> {
    let end = text.iter().position(|&b| b == 0)?;
    Some((&text[..end], &text[end + 1..]))
}

fn parse_short_import_ref(body: &[u8]) -> Result<ShortImportRef<'_>> {
    let header = FixedRecord::<20>::at(body, 0).context("short import member too small")?;
    if header.u16_le::<0>() != 0 || header.u16_le::<2>() != 0xffff {
        bail!("invalid short-import signature");
    }
    let machine = header.u16_le::<6>();
    if !matches!(
        machine,
        IMAGE_FILE_MACHINE_AMD64 | IMAGE_FILE_MACHINE_ARM64 | IMAGE_FILE_MACHINE_ARM64EC | IMAGE_FILE_MACHINE_I386
    ) {
        return Err(bald_error::unsupported(format!("unsupported short-import machine {machine:#06x}")));
    }
    let size_of_data = header.u32_le::<12>() as usize;
    let version = header.u16_le::<4>();
    if version != 0 {
        return Err(bald_error::unsupported(format!("unsupported short-import version {version}")));
    }
    let ordinal_or_hint = header.u16_le::<16>();
    let type_field = header.u16_le::<18>();
    let rest =
        bald_binary_read::slice(body, 20, size_of_data).context("short import member has truncated name data")?;
    if rest.last() != Some(&0) {
        bail!("short import member name data is not NUL-terminated");
    }
    let import_type = type_field & 0x3;
    let name_type = (type_field >> 2) & 0x7;
    if type_field & !0x1f != 0 || import_type > IMPORT_TYPE_CONST || name_type > IMPORT_NAME_EXPORTAS {
        return Err(bald_error::unsupported(format!("unsupported short-import type field {type_field:#06x}")));
    }
    let (name, rest) = nul_terminated(rest).context("short import member has no NUL-terminated symbol name")?;
    let (dll, rest) = nul_terminated(rest).context("short import member has no NUL-terminated DLL name")?;
    if name.is_empty() || dll.is_empty() {
        bail!("short import member has an empty symbol or DLL name");
    }
    let stripped = if matches!(name[0], b'?' | b'@' | b'_') { &name[1..] } else { name };
    let import_name = match name_type {
        IMPORT_NAME_ORDINAL => b"",
        IMPORT_NAME_NAME => name,
        IMPORT_NAME_NOPREFIX => stripped,
        IMPORT_NAME_UNDECORATE => stripped.iter().position(|&b| b == b'@').map_or(stripped, |at| &stripped[..at]),
        // The type field was checked: this is IMPORT_NAME_EXPORTAS.
        _ => nul_terminated(rest).context("short IMPORT_NAME_EXPORTAS member has no export-name string")?.0,
    };
    if name_type != IMPORT_NAME_ORDINAL && import_name.is_empty() {
        bail!("short import member has an empty derived import name");
    }
    Ok(ShortImportRef { machine, dll, name, import_name, import_type, name_type, ordinal_or_hint })
}

/// Lazy symbol lookup for an archive in the ordered library search.
pub struct IndexedLibrary<'a> {
    pub slot: usize,
    pub members: Members<'a>,
    pub symbols: SymbolIndex<'a>,
    pub owners: FxHashMap<&'a [u8], usize>,
    pub sent: FxHashSet<u64>,
}

impl<'a> IndexedLibrary<'a> {
    pub fn read(par: &bald_par::Par, slot: usize, data: &'a [u8]) -> Result<Self> {
        let (mut symbols, _, members) = Archive::parse_index(par, data)?;
        // Keep each member's names together without allocating a vector per
        // member. The first linker member is normally already in this order.
        if !symbols.is_sorted_by_key(|s| s.1) {
            symbols.sort_by_key(|s| s.1);
        }
        let mut first = 0;
        let mut owners = FxHashMap::default();
        owners.reserve(symbols.len());
        for (i, &(name, offset)) in symbols.iter().enumerate() {
            if symbols[first].1 != offset {
                first = i;
            }
            owners.entry(name).or_insert(first);
        }
        Ok(Self { slot, members, symbols, owners, sent: FxHashSet::default() })
    }
}
