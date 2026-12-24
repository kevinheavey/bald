#![forbid(unsafe_code)]

//! Archive (.a) file parsing: GNU format, including long-name tables and
//! thin archives.
//!
//! Extraction ignores the armap, which lacks binding information. LLD
//! preserves its name order separately for PLT and dynamic-symbol numbering.

pub mod lto;
use anyhow::{Context, Result, anyhow};
use bald_error::implementation::message as msg;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use std::borrow::Cow;
use std::path::Path;

use bald_ar::{ARCHIVE_MAGIC, align2, decimal_field as dec_field};
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use bald_performance_policy::extraction::{ArchiveParseRoute, PRODUCTION};

/// A member's display name and raw contents.
pub struct Member<'link> {
    pub name: &'link str,
    pub data: &'link [u8],
}

/// A header position from the archive walk or its retained LTO metadata.
/// No textual module name can supply a physical position.
///
/// ```compile_fail,E0423
/// let offset = bald_input_archive::HeaderOffset(88);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub struct HeaderOffset(usize);
impl HeaderOffset {
    pub const fn get(self) -> usize {
        self.0
    }
}

/// The member order is fixed by the header offsets recorded in the parser.
///
/// ```compile_fail,E0616
/// fn replace(archive: &mut bald_input_archive::ExpandedArchive<'_>) {
///     archive.member_spans.reverse();
/// }
/// ```
pub struct ExpandedArchive<'link> {
    members: Vec<Member<'link>>,
    pub member_bytes: u64,
    /// Reuse the parser's spans until expansion can identify cold IR members.
    member_spans: Vec<(HeaderOffset, usize)>,
    index: Option<bald_input_archive_index::Index<'link>>,
}

pub type MemberPairs<'link> =
    rayon::iter::Zip<rayon::vec::IntoIter<Member<'link>>, rayon::vec::IntoIter<(HeaderOffset, usize)>>;

impl<'link> ExpandedArchive<'link> {
    pub fn members(&self) -> &[Member<'link>] {
        &self.members
    }

    /// Keep the index alive until indexed expansion has finished using the pairs.
    pub fn with_pairs<R>(
        self,
        par: &bald_par::Par,
        f: impl FnOnce(MemberPairs<'link>, Option<&bald_input_archive_index::Index<'link>>) -> R,
    ) -> R {
        f(par.into_iter(self.members).zip(par.into_iter(self.member_spans)), self.index.as_ref())
    }
}

pub fn parse_archive<'link, const THIN: bool>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    archive_path: &'link str,
    data: &'link [u8],
) -> Result<Vec<Member<'link>>> {
    parse_archive_impl::<false, _>(
        par,
        context,
        archive_path,
        data,
        THIN,
        Collect { parallel: true },
        (false, false),
        (None, 0),
    )
    .map(|archive| archive.members)
}

/// Visit members until the detector recognizes one. This is serial so it
/// can run before the linker forks, and skips LTO identity registration.
pub fn probe_archive<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    archive_path: &'link str,
    source_path: &Path,
    data: &'link [u8],
    thin: bool,
    probe: &mut dyn FnMut(&[u8]) -> bool,
) -> Result<()> {
    parse_archive_impl::<false, _>(
        par,
        context,
        archive_path,
        data,
        thin,
        probe,
        (false, false),
        (Some(source_path), 0),
    )
    .map(|_| ())
}

/// Expand an archive with its original filesystem path. The display name is
/// diagnostic only and must never determine where thin members are opened.
pub fn parse_archive_at_path<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    name: &'link str,
    path: &Path,
    data: &'link [u8],
    thin: bool,
) -> Result<Vec<Member<'link>>> {
    parse_archive_impl::<false, _>(
        par,
        context,
        name,
        data,
        thin,
        Collect { parallel: true },
        (false, false),
        (Some(path), 0),
    )
    .map(|archive| archive.members)
}

/// Expand an archive opened through a native script path. The textual name
/// is diagnostic only; thin members resolve against the original native path.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn parse_archive_at_path_with_stats<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    name: &'link str,
    path: &Path,
    data: &'link [u8],
    thin: bool,
    position: usize,
    gnu_index: bool,
) -> Result<ExpandedArchive<'link>> {
    parse_archive_impl::<false, _>(
        par,
        context,
        name,
        data,
        thin,
        Collect { parallel: true },
        (true, gnu_index),
        (Some(path), position),
    )
}

/// Include the member-header offset in each name. LLVM module identifiers and
/// Wasm input-order lookups must distinguish members with identical basenames.
pub fn parse_archive_with_unique_names<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    archive_path: &'link str,
    data: &'link [u8],
    thin: bool,
) -> Result<Vec<Member<'link>>> {
    parse_archive_impl::<true, _>(
        par,
        context,
        archive_path,
        data,
        thin,
        Collect { parallel: true },
        (false, false),
        (None, 0),
    )
    .map(|archive| archive.members)
}

/// Expand a small archive without initializing Rayon's global pool. Callers
/// that have not yet found enough work for a local pool can defer that startup.
pub fn parse_archive_with_unique_names_serial<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    archive_path: &'link str,
    data: &'link [u8],
) -> Result<Vec<Member<'link>>> {
    parse_archive_impl::<true, _>(
        par,
        context,
        archive_path,
        data,
        false,
        Collect { parallel: false },
        (false, false),
        (None, 0),
    )
    .map(|archive| archive.members)
}

/// Unique member identities with the opened native archive path kept separate
/// from its retained text label, including for thin-member resolution.
pub fn parse_archive_with_unique_names_at_path<'link, const ALLOW_PARALLEL: bool>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    archive_name: &'link str,
    path: &Path,
    data: &'link [u8],
    thin: bool,
) -> Result<Vec<Member<'link>>> {
    parse_archive_impl::<true, _>(
        par,
        context,
        archive_name,
        data,
        thin,
        Collect { parallel: ALLOW_PARALLEL },
        (false, false),
        (Some(path), 0),
    )
    .map(|archive| archive.members)
}

// Keep probing serial and compile LTO registration out of its member walker.
trait Expansion {
    const REGISTER_LTO: bool;
    fn expand<'link>(
        self,
        par: &bald_par::Par,
        spans: &[(HeaderOffset, usize)],
        thin: bool,
        bytes: usize,
        one: impl Fn(&bald_par::Par, &(HeaderOffset, usize)) -> Result<Member<'link>> + Sync + Send,
    ) -> Result<Option<Vec<Member<'link>>>>;
}

impl Expansion for &mut (dyn FnMut(&[u8]) -> bool + '_) {
    const REGISTER_LTO: bool = false;
    fn expand<'link>(
        self,
        par: &bald_par::Par,
        spans: &[(HeaderOffset, usize)],
        _: bool,
        _: usize,
        one: impl Fn(&bald_par::Par, &(HeaderOffset, usize)) -> Result<Member<'link>> + Sync + Send,
    ) -> Result<Option<Vec<Member<'link>>>> {
        for span in spans {
            if self(one(par, span)?.data) {
                break;
            }
        }
        Ok(None)
    }
}

struct Collect {
    parallel: bool,
}

impl Expansion for Collect {
    const REGISTER_LTO: bool = true;
    fn expand<'link>(
        self,
        par: &bald_par::Par,
        spans: &[(HeaderOffset, usize)],
        thin: bool,
        bytes: usize,
        one: impl Fn(&bald_par::Par, &(HeaderOffset, usize)) -> Result<Member<'link>> + Sync + Send,
    ) -> Result<Option<Vec<Member<'link>>>> {
        // Small archives are not worth a fan-out; a thin one is worth it sooner
        // because every member costs an open and an mmap.
        let route = if self.parallel {
            PRODUCTION.archive_parse(thin, spans.len(), bytes, rayon::current_num_threads)
        } else {
            ArchiveParseRoute::Serial
        };
        let members: Vec<Member<'link>> = match route {
            ArchiveParseRoute::ParallelCoarse => {
                { bald_input_storage::par_collect_ok(par, par.iter(spans).with_min_len(8).map_par(one)) }?
            }
            ArchiveParseRoute::Parallel => bald_input_storage::par_collect_ok(par, par.iter(spans).map_par(one))?,
            ArchiveParseRoute::Serial => spans.iter().map(|span| one(par, span)).collect::<Result<_>>()?,
        };
        Ok(Some(members))
    }
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn parse_archive_impl<'link, const UNIQUE_NAMES: bool, M: Expansion>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    archive_name: &'link str,
    data: &'link [u8],
    thin: bool,
    mode: M,
    (joined_thin_names, gnu_index): (bool, bool),
    (source_path, position): (Option<&Path>, usize),
) -> Result<ExpandedArchive<'link>> {
    // A library-search input was charged a nominal size during pool selection.
    if data.len() >= 16 << 20 {
        bald_memory_advice::process_heap::advise();
    }
    // Member headers form a chain — each member's size gives the next
    // member's offset — so finding the members is serial. Pass one walks it
    // reading only the size field and records where each member starts; pass
    // two does the real per-member work — long-name resolution, the display
    // name, and for a thin archive an mmap of the member's own file — across
    // every core.
    let mut spans: Vec<(HeaderOffset, usize)> = Vec::new();
    let mut index = None;
    let mut has_index = false;
    let mut long_names: &'link [u8] = &[];
    let mut inline_member_bytes = 0u64;
    let mut pos = ARCHIVE_MAGIC.len();

    loop {
        let header = match bald_ar::Header::at(data, pos) {
            Ok(header) => header,
            // EOF (including an omitted final alignment byte) ends the archive.
            // Remaining bytes belong to a member header, even if incomplete.
            Err(bald_ar::HeaderError::Truncated) if pos >= data.len() => break,
            Err(bald_ar::HeaderError::Truncated) => {
                return Err(msg(format!("{archive_name}: truncated member header at offset {pos}")));
            }
            Err(bald_ar::HeaderError::InvalidTrailer) => {
                return Err(msg(format!("{archive_name}: malformed member header at offset {pos}")));
            }
        };
        let Some(size) = dec_field(header.size_field()) else {
            return Err(msg(format!("{archive_name}: bad member size at offset {pos}")));
        };
        let name_field = header.name_field();
        let body_start = header.body_start();

        // Special members (symbol tables, long-name table) are always inline,
        // even in thin archives.
        if name_field.starts_with(b"/ ") || name_field.starts_with(b"/SYM64/") {
            has_index = true;
            // COFF archives carry a second, little-endian linker member with
            // the same name. Their first member is the GNU-compatible index.
            if gnu_index && index.is_none() {
                index = Some(
                    bald_input_archive_index::Index::deferred(
                        member_body(data, body_start, size, archive_name)?,
                        name_field.starts_with(b"/SYM64/"),
                    )
                    .ok_or_else(|| msg(format!("{archive_name}: malformed archive symbol index")))?,
                );
            }
            if context.storage().lld_input_validation() {
                let (body, wide) =
                    (member_body(data, body_start, size, archive_name)?, name_field.starts_with(b"/SYM64/"));
                context.archive_indexes.note_gnu(archive_name, body, wide);
            }
            pos = next_inline_member(data, body_start, size, archive_name)?;
            continue;
        }
        // BSD armap (what macOS `ar` writes): the name lives in the member
        // body under a "#1/<len>" header, so recognising it means peeking
        // there. Ignored for the same reason as the GNU one.
        let bsd_name_len = name_field.strip_prefix(b"#1/").and_then(dec_field).unwrap_or(0);
        if bsd_name_len != 0 {
            let head =
                body_start.checked_add(bsd_name_len.min(size)).and_then(|end| data.get(body_start..end)).unwrap_or(&[]);
            if head.starts_with(b"__.SYMDEF") {
                has_index = true;
                if context.storage().lld_input_validation() {
                    let body = member_body(data, body_start, size, archive_name)?;
                    if let Some(names) =
                        bald_input_archive_index::insertion::bsd(body.get(bsd_name_len..).unwrap_or(&[]))
                    {
                        context.archive_indexes.note_bsd(archive_name, names);
                    }
                }
                pos = next_inline_member(data, body_start, size, archive_name)?;
                continue;
            }
        }
        // GNU ld also takes the name in the header itself; LLD sees a member.
        if !context.lld() && (name_field.starts_with(b"__.SYMDEF ") || name_field.starts_with(b"__.SYMDEF/")) {
            has_index = true;
            pos = next_inline_member(data, body_start, size, archive_name)?;
            continue;
        }
        if name_field.starts_with(b"// ") {
            long_names = member_body(data, body_start, size, archive_name)?;
            pos = next_inline_member(data, body_start, size, archive_name)?;
            continue;
        }
        spans.push((HeaderOffset(pos), size));
        if !thin {
            // Inline member bodies are disjoint ranges of this one mapped
            // archive, so their total cannot exceed `data.len()` and therefore
            // cannot overflow u64. Keep overflow machinery out of the serial
            // per-header critical path.
            inline_member_bytes += size.saturating_sub(bsd_name_len) as u64;
        }
        // Thin members carry no inline body, so the next header follows
        // immediately.
        pos = if thin {
            align2(body_start).ok_or_else(|| msg(format!("{archive_name}: member offset overflow")))?
        } else {
            next_inline_member(data, body_start, size, archive_name)
                .map_err(|error| cut_off_member(error, archive_name, (&data[pos..], long_names)))?
        };
    }

    anyhow::ensure!(
        !gnu_index || has_index || spans.is_empty(),
        "{archive_name}: archive has no index; run ranlib to add one"
    );
    let archive_path =
        thin.then(|| context.remap_path_at(source_path.unwrap_or_else(|| Path::new(archive_name)), position));
    let archive_parent = archive_path.as_deref().and_then(Path::parent).unwrap_or_else(|| Path::new("."));
    let archive_bytes = source_path.map_or(archive_name.as_bytes(), |path| path.as_os_str().as_encoded_bytes());
    let native_archive = source_path.is_some_and(|path| path.to_str().is_none());
    let report_thin = thin && joined_thin_names && !context.lld() && context.report_names();
    use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
    let after_mapping = AtomicBool::new(false);
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    let reading_ahead = || context.reading_ahead();
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    let reading_ahead = || false;
    let can_defer = cfg!(all(target_os = "linux", target_arch = "x86_64")) && thin && joined_thin_names;
    let bitcode = |data: &[u8]| data.starts_with(b"BC\xc0\xde") || data.starts_with(&[0xde, 0xc0, 0x17, 0x0b]);
    let register = |member: &Member<'link>, offset: HeaderOffset| {
        context.storage().note_lto_archive_member(member.name, archive_name.len(), offset.get());
    };
    let one = |par: &bald_par::Par, &(offset, size): &(HeaderOffset, usize)| -> Result<Member<'link>> {
        let pos = offset.get();
        let hdr = &data[pos..pos + 60];
        let body_start = pos.checked_add(60).ok_or_else(|| msg(format!("{archive_name}: member offset overflow")))?;
        // BSD long names ("#1/<len>", written by macOS `ar`): the name is the
        // first <len> bytes of the BODY, NUL-padded, and those bytes are
        // counted in the member size — so the member's real contents start
        // after them. GNU archives keep names in the header or the "//" table
        // and set no prefix here.
        let bsd_name_len = hdr[..16].strip_prefix(b"#1/").and_then(dec_field).unwrap_or(0);
        let raw_name = if bsd_name_len > 0 {
            let raw = member_body(data, body_start, bsd_name_len.min(size), archive_name)?;
            let end = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
            &raw[..end]
        } else {
            bald_ar::gnu_member_name(&hdr[..16], long_names)
                .ok_or_else(|| msg(format!("{archive_name}: bad member name at offset {pos}")))?
        };
        let name = field_str(raw_name);
        let native_member = matches!(name, Cow::Owned(_));
        let body_start = body_start
            .checked_add(bsd_name_len)
            .ok_or_else(|| msg(format!("{archive_name}: member offset overflow")))?;
        let size = size.saturating_sub(bsd_name_len);
        let (data, name, report_path) = if thin {
            // Thin archives store no member data; the name is a path
            // relative to the archive's directory. mmap_input_meta so the
            // member lands in the null-link ledger — thin members are real
            // files that can change independently of the archive's header.
            let member_path = archive_parent.join(bald_script_text::native_path(raw_name).map_err(|e| anyhow!(e))?);
            let opened = match bald_ar::nested_origin(&hdr[..16]) {
                Some(origin) => nested_member(par, context, &member_path, origin, archive_name, position),
                None => { bald_input_load::mmap_archive_member(par, context, &member_path, Some(size), position) }
                    .map(|(data, _)| data),
            };
            let data = match opened {
                Ok(data) => data,
                Err(error)
                    if gnu_index
                        && index.is_some()
                        && error.chain().any(|cause| {
                            cause
                                .downcast_ref::<std::io::Error>()
                                .is_some_and(|io| io.kind() == std::io::ErrorKind::NotFound)
                        }) =>
                {
                    bald_input_cache_state::note_miss(context.cache_recorder(), &member_path);
                    bald_input_storage::MISSING_THIN_MEMBER.as_slice()
                }
                Err(error) => return Err(error.context(format!("{archive_name}: thin archive member"))),
            };
            (data, name, report_thin.then_some(member_path))
        } else {
            // Member bytes may be misaligned (ar guarantees only 2-byte
            // alignment); realignment happens in the parallel parse stage.
            (member_body(data, body_start, size, archive_name)?, name, None)
        };
        let name = join_member_name(context.storage(), archive_name, &name, UNIQUE_NAMES.then_some(offset));
        if native_member || native_archive || report_path.is_some() {
            let mut bytes = Vec::with_capacity(archive_bytes.len() + raw_name.len() + 2);
            bytes.extend_from_slice(archive_bytes);
            bytes.push(b'(');
            bytes.extend_from_slice(raw_name);
            bytes.push(b')');
            if let Some(path) = report_path {
                context.storage().note_thin_member(
                    name,
                    bytes,
                    archive_bytes.len(),
                    path.into_os_string().into_encoded_bytes(),
                );
            } else {
                context.storage().note_native_name(name, bytes, archive_bytes.len());
            }
        }
        let member = Member { name, data };
        if M::REGISTER_LTO && !UNIQUE_NAMES {
            if can_defer {
                // Until a cold sample, fault each header in the open pass. After
                // a miss let the next opens proceed while the kernel reads.
                // A bitcode member also commits this archive to a single late
                // registration pass so no member can be registered twice.
                if !after_mapping.load(Relaxed) && (reading_ahead() || bitcode(data)) {
                    after_mapping.store(true, Relaxed);
                }
            } else if bitcode(data) {
                register(&member, offset);
            }
        }
        Ok(member)
    };

    let Some(members) = mode.expand(par, &spans, thin, data.len(), one)? else {
        return Ok(ExpandedArchive { members: Vec::new(), member_bytes: 0, member_spans: Vec::new(), index: None });
    };
    check_counts(members.len(), spans.len())?;
    if M::REGISTER_LTO && !UNIQUE_NAMES && can_defer && after_mapping.load(Relaxed) {
        // Keep each member paired with its own header, even for duplicate names.
        // Let workers split a short run of cold members, as in the open pass.
        par.iter(&members).zip(par.iter(&spans)).for_each(|(member, &(offset, _))| {
            if bitcode(member.data) {
                register(member, offset);
            }
        });
    }
    let member_bytes = if thin {
        members.iter().fold(0u64, |bytes, member| bytes.saturating_add(member.data.len() as u64))
    } else {
        inline_member_bytes
    };
    Ok(ExpandedArchive { members, member_bytes, member_spans: spans, index })
}

fn nested_member<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    origin: usize,
    archive_name: &str,
    position: usize,
) -> Result<&'link [u8]> {
    let nested = bald_input_load::mmap_archive_member(par, context, path, None, position)
        .with_context(|| format!("{archive_name}: thin archive member"))?
        .0;
    if !nested.starts_with(ARCHIVE_MAGIC) {
        return Err(msg(format!("{archive_name}: {}: only a regular archive's members can be nested", path.display())));
    }
    let header = bald_ar::Header::at(nested, origin)
        .ok()
        .filter(|_| origin >= ARCHIVE_MAGIC.len())
        .ok_or_else(|| msg(format!("{archive_name}: no member of {} at {origin}", path.display())))?;
    let Some(size) = dec_field(header.size_field()) else {
        return Err(msg(format!("{}: bad member size at offset {origin}", path.display())));
    };
    member_body(nested, header.body_start(), size, archive_name)
}

fn member_body<'link>(data: &'link [u8], start: usize, size: usize, archive_name: &str) -> Result<&'link [u8]> {
    bald_ar::member_body(data, start, size).ok_or_else(|| msg(format!("{archive_name}: member data out of bounds")))
}

/// `error` about the member whose header `data` starts with, naming it.
#[cold]
fn cut_off_member(error: anyhow::Error, archive_name: &str, (data, long_names): (&[u8], &[u8])) -> anyhow::Error {
    let bsd = data.strip_prefix(b"#1/").and_then(|rest| data.get(60..)?.get(..dec_field(&rest[..13])?));
    let name = bsd.or_else(|| bald_ar::gnu_member_name(&data[..16], long_names)).unwrap_or_default();
    let name = name.split(|&byte| byte == 0).next().unwrap_or_default();
    let text = error.to_string();
    let Some(rest) = text.strip_prefix(archive_name).filter(|_| !name.is_empty()) else { return error };
    msg(format!("{archive_name}({}){rest}", String::from_utf8_lossy(name)))
}

fn next_inline_member(data: &[u8], body_start: usize, size: usize, archive_name: &str) -> Result<usize> {
    member_body(data, body_start, size, archive_name)?;
    bald_ar::next_member(body_start, size).ok_or_else(|| msg(format!("{archive_name}: member offset overflow")))
}

/// Build the `archive(member)` display name directly in one exactly-sized
/// arena allocation.
fn join_member_name<'link>(
    storage: &'link LinkStorage,
    archive: &str,
    member: &str,
    offset: Option<HeaderOffset>,
) -> &'link str {
    let a = archive.len();
    let m = member.len();
    let prefix = offset.map_or(0, |n| n.get().checked_ilog10().unwrap_or(0) as usize + 5);
    let out = storage.with_arena(|arena| arena.slice_zeroed::<u8>(a + m + 2 + prefix));
    out[..a].copy_from_slice(archive.as_bytes());
    out[a] = b'(';
    if let Some(HeaderOffset(offset)) = offset {
        use std::io::Write;
        // Exactly sized ASCII prefix, written directly into retained storage.
        write!(&mut &mut out[a + 1..a + 1 + prefix], "at {offset}:").unwrap();
    }
    out[a + 1 + prefix..a + 1 + prefix + m].copy_from_slice(member.as_bytes());
    out[a + 1 + prefix + m] = b')';
    std::str::from_utf8(out).expect("archive name, member name and ASCII punctuation are UTF-8")
}

/// The name wasm-ld gives a member in diagnostics, `archive(member)`.
/// [`parse_archive_with_unique_names`] keeps the member-header offset in the
/// name (`archive(at OFFSET:member)`) so that members with the same name stay
/// distinct inside the link, but wasm-ld names such members alike in its
/// messages and reports; it disambiguates only LTO module identifiers. Any
/// other name is returned as is.
pub fn display_name(name: &str) -> Cow<'_, str> {
    let (prefix, suffix) = display_name_parts(name);
    if suffix.is_empty() { Cow::Borrowed(prefix) } else { Cow::Owned([prefix, suffix].concat()) }
}

/// A port's public ThinLTO identifier, separate from the unique internal name.
pub fn lto_module_name(name: &str, macho: bool) -> Cow<'_, str> {
    if name.ends_with(')')
        && let Some(value) = bald_input_origin::native::get(name)
        && let Some(bald_input_origin::native::LtoMember { archive, member, physical_offset: offset }) =
            value.lto_parts(name)
    {
        return Cow::Owned(if macho {
            format!("{archive}({member}){offset}")
        } else {
            format!("{archive}({member} at {offset})")
        });
    }
    Cow::Borrowed(name)
}

/// Only a port that requested unique names embeds an offset in its identifier.
pub fn encoded_module_name(lto::EncodedName(name): lto::EncodedName<'_>, macho: bool) -> Cow<'_, str> {
    let (prefix, suffix) = display_name_parts(name);
    if suffix.is_empty() {
        return Cow::Borrowed(name);
    }
    let offset = &name[prefix.len() + 3..];
    let offset = offset.split_once(':').unwrap().0;
    let archive = prefix.strip_suffix('(').unwrap();
    let member = suffix.strip_suffix(')').unwrap();
    if macho {
        Cow::Owned(format!("{archive}({member}){offset}"))
    } else {
        Cow::Owned(format!("{archive}({member} at {offset})"))
    }
}

/// Borrowed pieces of the diagnostic spelling, omitting a unique member's
/// physical archive offset. The ordered member coordinate keeps duplicates
/// distinct when these pieces are used in a retained semantic proof.
pub fn display_name_parts(name: &str) -> (&str, &str) {
    let mut from = 0;
    while let Some(found) = name[from..].find("(at ") {
        let open = from + found + 1;
        let rest = &name[open + 3..];
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        if digits > 0 && rest.as_bytes().get(digits) == Some(&b':') && name.ends_with(')') {
            return (&name[..open], &rest[digits + 1..]);
        }
        from = open;
    }
    (name, "")
}

fn field_str(bytes: &[u8]) -> Cow<'_, str> {
    // Preserve the original spelling of ASCII fields, even a leading NUL.
    if let Ok(name) = std::str::from_utf8(bytes)
        && (!name.starts_with('\0') || name.is_ascii())
    {
        Cow::Borrowed(name)
    } else {
        bald_input_file_name::encode(bytes)
    }
}

#[cfg(test)]
fn member_name<'a>(field: &'a [u8], long_names: &'a [u8]) -> Result<Cow<'a, str>> {
    bald_ar::gnu_member_name(field, long_names).map(field_str).ok_or_else(|| anyhow!("bad long-name reference"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn member_names_keep_their_original_identity() {
        for name in ["", "x.o", "東京.o", "\0x.o"] {
            assert!(matches!(field_str(name.as_bytes()), Cow::Borrowed(same) if same == name));
        }
        for raw in [b"\xff.o".as_slice(), "\0東京.o".as_bytes()] {
            let name = field_str(raw);
            assert!(matches!(name, Cow::Owned(_)));
            assert_eq!(bald_input_file_name::decode(&name), raw);
        }
    }

    #[test]
    fn member_identity_preserves_name_and_distinguishes_offsets() {
        let storage = LinkStorage::default();
        assert_eq!(join_member_name(&storage, "lib.a", "same.o", None), "lib.a(same.o)");
        for offset in [0, 9, 10, 999, usize::MAX] {
            assert_eq!(
                join_member_name(&storage, "lib.a", "日本.rmeta", Some(HeaderOffset(offset))),
                format!("lib.a(at {offset}:日本.rmeta)")
            );
            let unique = join_member_name(&storage, "lib.a", "日本.rmeta", Some(HeaderOffset(offset)));
            assert_eq!(display_name(unique), "lib.a(日本.rmeta)");
        }
        for name in ["main.o", "lib.a(md.o)", "(at x:y)", "a(at 1:b", "(at :b)"] {
            assert!(matches!(display_name(name), Cow::Borrowed(same) if same == name));
        }
    }

    /// GNU `ar` writes a long-name reference as `/<offset>` padded with
    /// spaces — and, for some members of a thin archive built out of other
    /// thin archives (the kernel's `vmlinux.a`), with a trailing `/` after
    /// the padding.
    #[test]
    fn long_name_reference_ignores_what_follows_the_digits() {
        let names = b"init/main.o/\ninit/version.o/\n";
        assert_eq!(member_name(b"/0              ", names).unwrap(), "init/main.o");
        assert_eq!(member_name(b"/13            /", names).unwrap(), "init/version.o");
        // A reference past the end of the table is still an error.
        assert!(member_name(b"/9999           ", names).is_err());
    }
}

fn check_counts(members: usize, spans: usize) -> Result<()> {
    anyhow::ensure!(members == spans, "archive member and span counts differ");
    Ok(())
}

#[cfg(test)]
#[test]
fn parallel_expansion_never_truncates_unpaired_members_or_spans() {
    assert!(check_counts(0, 0).is_ok());
    assert!(check_counts(2, 2).is_ok());
    assert!(check_counts(2, 1).is_err());
    assert!(check_counts(1, 2).is_err());
}
