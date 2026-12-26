//! Whether a link's own objects carry debug information, read from the
//! section headers of a few of them before the link opens its inputs.
//!
//! A build compiles its objects with one set of flags, so a few answer for
//! all of them: debug information suggests an edit-and-relink build, its
//! absence a release build. The compiler's startup objects (`crt1.o` and
//! the like) are skipped, since their flags are the toolchain's, and so are
//! archives, which mostly hold other projects' code.

use bald_elf_abi::layout::Layout;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::ops::ControlFlow;
use std::path::Path;

mod archive;
mod script;

/// How many of the link's own objects to read.
pub const SAMPLE: usize = 8;

/// Section tables larger than this are not read: no object needs one, and
/// a corrupt header must not make the probe read a whole file.
const MAX_TABLE: u64 = 4 << 20;

/// An ELF section-name table up to this size is searched whole: 99% of
/// LLVM's own objects fit. Larger ones, and COFF section tables, are read
/// only for their last [`TAIL_SECTIONS`] sections, so that a few objects
/// with many sections cannot make the probe a measurable part of a small
/// link.
const WHOLE_NAMES: u64 = 64 << 10;

/// How many of an object's last sections hold its debug sections when it
/// has many: GCC and clang put them 20 to 25 from the end.
const TAIL_SECTIONS: u64 = 128;

/// Whether the first [`SAMPLE`] readable objects among `paths` (in order,
/// startup objects skipped) suggest an incremental link. Embedded AMDGPU
/// images always suggest a release link. Otherwise look for debug information
/// (ELF, Mach-O, COFF and WebAssembly objects):
/// `Some(true)` if one does, `Some(false)` if some were read and none does,
/// `None` if none could be read. Unreadable files and other formats are
/// passed over; the link reports them itself. A linker script given as an
/// input stands for the files its `INPUT` and `GROUP` commands name, read
/// where it names them, so `ld s.ld` with `INPUT(a.o b.o)` samples what
/// `ld a.o b.o` does.
pub fn sample<'a>(paths: impl IntoIterator<Item = &'a Path>) -> Option<bool> {
    any(paths, debug_info)
}

/// Whether one of the first [`SAMPLE`] objects among `paths`, taken as
/// [`sample`] does, holds GCC's LTO code: `None` if none could be read. A GCC
/// driver need not be given `-flto` to hand such objects to its LTO plugin.
/// They may all be in archives, so the first object of [`SAMPLE`] of those
/// answers too.
pub fn sample_gcc_lto<'a>(paths: impl IntoIterator<Item = &'a Path> + Clone) -> Option<bool> {
    let archives = paths.clone();
    let mut compiled = false;
    // Without the plugin, `collect2` links again with what `lto-wrapper` made of the objects.
    let paths = paths.into_iter().inspect(|path| compiled |= lto_output(path));
    let holds = any(paths, gcc_lto);
    if compiled || holds == Some(true) {
        return Some(true);
    }
    let mut read = archives.into_iter().filter_map(|path| archive::member(path, gcc_lto)).take(SAMPLE).peekable();
    if read.peek().is_some() { Some(read.any(|holds| holds)) } else { holds }
}

/// Whether one of the first [`SAMPLE`] objects among `paths`, taken as
/// [`sample`] does, can be placed again once it is edited: `Some(false)` if
/// some were read and each has a definition that takes a full link. Room for
/// patches is then no use. Clang's AddressSanitizer gives each object with
/// global data a common symbol, and its source-based coverage names records
/// that are not loaded; `-fcommon` leaves C's uninitialized data so.
pub fn sample_patchable<'a>(paths: impl IntoIterator<Item = &'a Path>) -> Option<bool> {
    any(paths, |file, head| {
        let elf = head.starts_with(b"\x7fELF").then(|| sections(file, head)).flatten()?;
        Some(patchable(file, &elf).unwrap_or(true))
    })
}

/// Whether an operand is an archive by its name. Opening each to see so took
/// 28 ms of TensorFlow's link, which has 3,224 archives and no object. The
/// linker scripts with such a name (glibc's `libm.a`) name archives. Bazel
/// names an archive that is always linked in full `libx.lo`; musl's objects
/// also end in `.lo`, but few of them begin with `lib`.
fn archive_name(path: &Path) -> bool {
    path.extension().is_some_and(|extension| {
        extension == "a"
            || extension == "rlib"
            || (extension == "lo" && path.file_name().is_some_and(|name| name.as_encoded_bytes().starts_with(b"lib")))
    })
}

/// Whether `lto-wrapper` names its objects so: `ccXXXXXX.ltrans0.ltrans.o`.
fn lto_output(path: &Path) -> bool {
    path.file_name().is_some_and(|name| {
        let name = name.as_encoded_bytes();
        name.ends_with(b".o") && memchr::memmem::find(name, b".ltrans").is_some()
    })
}

/// What a sampled object says, given its file and its first bytes.
type Question = fn(&mut File, &[u8]) -> Option<bool>;

fn any<'a>(paths: impl IntoIterator<Item = &'a Path>, question: Question) -> Option<bool> {
    let mut read = 0;
    for path in paths {
        if read == SAMPLE {
            break;
        }
        if archive_name(path) {
            continue;
        }
        if let ControlFlow::Break(incremental) = visit(path, &mut read, 0, question) {
            return Some(incremental);
        }
    }
    (read > 0).then_some(false)
}

/// Ask `question` of one input, counting the objects read that answer no
/// in `read`; `Break` on a decisive sample. `depth` counts the scripts that
/// named `path`.
fn visit(path: &Path, read: &mut usize, depth: usize, question: Question) -> ControlFlow<bool> {
    // Opening a FIFO even briefly can consume the link's only writer.
    if *read == SAMPLE || startup_object(path) || !path.is_file() {
        return ControlFlow::Continue(());
    }
    let Ok(mut file) = File::open(path) else {
        return ControlFlow::Continue(());
    };
    let mut head = [0u8; 64];
    let Some(len) = read_up_to(&mut file, &mut head) else {
        return ControlFlow::Continue(());
    };
    // HIP device objects often carry DWARF even in production. Padding
    // thousands of kernels for edits bloats every copy of the bundled
    // image. The ELF header alone settles this, including under INPUT().
    if len >= 20 && head.starts_with(b"\x7fELF\x02\x01") && head[18..20] == bald_elf_types::EM_AMDGPU.to_le_bytes() {
        return ControlFlow::Break(false);
    }
    match question(&mut file, &head[..len]) {
        Some(true) => ControlFlow::Break(true),
        Some(false) => {
            *read += 1;
            ControlFlow::Continue(())
        }
        None => {
            let inputs = script::inputs(&mut file, &head, path, depth).unwrap_or_default();
            inputs.iter().try_for_each(|input| visit(input, read, depth + 1, question))
        }
    }
}

/// The C runtime's and compiler's startup and teardown objects, which a
/// compiler driver adds to every link: glibc's, musl's, MinGW's (including
/// its `-municode` and profiling variants), GCC's, wasi-libc's and Emscripten's
/// (the SDKs ship theirs with debug information),
/// and compiler-rt's `clang_rt.crtbegin` and `clang_rt.crtend` (with or
/// without an architecture suffix).
pub fn startup_object(path: &Path) -> bool {
    const NAMES: [&str; 29] = [
        "crt0",
        "crt1",
        "crt2",
        // MinGW's -municode (wmain) startup objects.
        "crt1u",
        "crt2u",
        "Scrt1",
        "rcrt1",
        "gcrt0",
        "gcrt1",
        "gcrt2",
        "Mcrt1",
        "crti",
        "crtn",
        "crtbegin",
        "crtbeginS",
        "crtbeginT",
        "crtend",
        "crtendS",
        "crtfastmath",
        "crtprec32",
        "crtprec64",
        "crtprec80",
        "dllcrt1",
        "dllcrt2",
        "crt1-command",
        "crt1-reactor",
        "crt1_proxy_main",
        "crt1_reactor",
        "crtbegin-mt",
    ];
    let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
        return false;
    };
    let Some(stem) = name.strip_suffix(".o").or_else(|| name.strip_suffix(".obj")) else {
        return false;
    };
    if let Some(runtime) = stem.strip_prefix("clang_rt.") {
        let base = runtime.split_once('-').map_or(runtime, |(base, _)| base);
        return matches!(base, "crtbegin" | "crtend");
    }
    NAMES.contains(&stem)
}

/// Whether one object's sections include debug information: `None` when it
/// is not an ELF, Mach-O, COFF, WebAssembly or LLVM bitcode object, or its
/// headers cannot be read.
pub fn object_debug_info(file: &mut (impl Read + Seek)) -> Option<bool> {
    let mut head = [0; 64];
    let len = read_up_to(file, &mut head)?;
    debug_info(file, &head[..len])
}

fn debug_info(file: &mut (impl Read + Seek), head: &[u8]) -> Option<bool> {
    if head.starts_with(b"\x7fELF") {
        elf(file, head)
    } else if head.starts_with(b"\0asm\x01\0\0\0") {
        wasm(file)
    } else if head.starts_with(b"BC\xC0\xDE") || head.starts_with(&0x0b17_c0de_u32.to_le_bytes()) {
        bitcode(file)
    } else if let Some(magic) = head.get(..4) {
        match u32::from_le_bytes(magic.try_into().ok()?) {
            0xfeed_facf => macho::<true>(file, head),
            0xfeed_face => macho::<false>(file, head),
            _ => coff(file, head),
        }
    } else {
        None
    }
}

/// The section table of an ELF object, and where its section names are.
struct Sections {
    field: Fields,
    wide: bool,
    /// The table's place, the size of an entry and their number.
    shoff: u64,
    entsize: u64,
    count: u64,
    names: Header,
}

fn sections(file: &mut (impl Read + Seek), head: &[u8]) -> Option<Sections> {
    let wide = match head.get(4)? {
        1 => false,
        2 => true,
        _ => return None,
    };
    let big = match head.get(5)? {
        1 => false,
        2 => true,
        _ => return None,
    };
    let field = Fields { big };
    // e_type must be ET_REL: executables and shared objects are not the
    // project's code as compiled.
    if field.u16(head, 16)? != 1 {
        return None;
    }
    let layout = Layout::of(wide);
    let shoff = if wide { field.u64(head, layout.e_shoff)? } else { u64::from(field.u32(head, layout.e_shoff)?) };
    let (entsize, shnum, shstrndx) =
        (field.u16(head, layout.e_shentsize)?, field.u16(head, layout.e_shnum)?, field.u16(head, layout.e_shstrndx)?);
    let entsize = u64::from(entsize);
    if entsize < layout.shdr_size as u64 {
        return None;
    }
    // The section count and the section-name table's index, from section 0
    // when they do not fit the header (`SHN_XINDEX`).
    let first = (shnum == 0 || shstrndx == 0xffff).then(|| read_at(file, shoff, entsize)).flatten();
    let count = match (shnum, &first) {
        (0, Some(first)) if wide => field.u64(first, 0x20)?,
        (0, Some(first)) => u64::from(field.u32(first, 0x14)?),
        (0, None) => return None,
        (count, _) => u64::from(count),
    };
    let strings = match (shstrndx, &first) {
        (0xffff, Some(first)) => u64::from(field.u32(first, if wide { 0x28 } else { 0x18 })?),
        (0xffff, None) => return None,
        (index, _) => u64::from(index),
    };
    if strings >= count {
        return None;
    }
    let table = read_at(file, shoff.checked_add(strings.checked_mul(entsize)?)?, entsize)?;
    let names = Header::read(field, wide, &table, 0)?;
    Some(Sections { field, wide, shoff, entsize, count, names })
}

/// Whether an ELF or COFF object holds what GCC's LTO reads, alone (`-flto`)
/// or beside its machine code (`-ffat-lto-objects`): `None` if it is no object.
/// Debug information in either makes [`debug_info`] say yes.
fn gcc_lto(file: &mut (impl Read + Seek), head: &[u8]) -> Option<bool> {
    let (offset, size) = if head.starts_with(b"\x7fELF") {
        let names = sections(file, head)?.names;
        (names.offset, names.size)
    } else {
        // The names do not fit a section's header, so they are in the string table.
        let strings = coff_strings(head)?;
        (strings, u64::from(Fields { big: false }.u32(&read_at(file, strings, 4)?, 0)?))
    };
    let names = read_at(file, offset, size)?;
    Some(memchr::memmem::find(&names, b".gnu.lto_").is_some())
}

/// Whether every global symbol an object of 64 bits defines is in a section
/// that is loaded: `None` if its tables cannot be read. The definitions of
/// `GsymMeta::REPLACE_FULL_LINK` are in none, and an edited object's name in
/// a section that is not loaded has no address to keep.
fn patchable(file: &mut File, sections: &Sections) -> Option<bool> {
    let &Sections { field, wide, shoff, entsize, count, .. } = sections;
    if !wide {
        return Some(true);
    }
    let headers = read_at(file, shoff, count.checked_mul(entsize)?)?;
    let header = |index: usize| Header::read(field, wide, &headers, index.checked_mul(entsize as usize)?);
    let (at, symtab) = (0..count as usize)
        .filter_map(|index| Some((index * entsize as usize, header(index)?)))
        .find(|(_, header)| header.kind == bald_elf_types::SHT_SYMTAB)?;
    // The local symbols come first.
    let locals = u64::from(field.u32(&headers, at + 0x2c)?).checked_mul(24)?;
    let globals = read_at(file, symtab.offset.checked_add(locals)?, symtab.size.checked_sub(locals)?)?;
    let stays = |symbol: &[u8; 24]| match field.u16(symbol, 6) {
        // Undefined, or in a section whose number is elsewhere.
        None | Some(0 | 0xffff) => true,
        Some(0xff00..) => false,
        Some(section) => header(section.into()).is_none_or(|header| header.flags & bald_elf_types::SHF_ALLOC != 0),
    };
    Some(globals.as_chunks::<24>().0.iter().all(stays))
}

fn elf(file: &mut (impl Read + Seek), head: &[u8]) -> Option<bool> {
    let Sections { field, wide, shoff, entsize, count, names } = sections(file, head)?;
    if names.size <= WHOLE_NAMES {
        // A name in the table is a section's, or the tail of one's
        // (assemblers share suffixes, so `.debug_info` may live in
        // `.rela.debug_info`): either way the object has debug information.
        // One pass finds both `.debug_info` and `.zdebug_info`.
        let names = read_at(file, names.offset, names.size)?;
        return Some(
            memchr::memmem::find_iter(&names, b"debug_info\0")
                .any(|at| matches!(names[..at], [.., b'.'] | [.., b'.', b'z'])),
        );
    }
    // Many sections: GCC and clang put the debug sections last but for
    // their relocations, `.symtab` and a few more, so the last headers
    // hold them. Only data sections outside the image can be debug ones.
    let tail = count.min(TAIL_SECTIONS);
    let table = read_at(file, shoff.checked_add((count - tail).checked_mul(entsize)?)?, tail * entsize)?;
    for index in 0..tail as usize {
        let section = Header::read(field, wide, &table, index * entsize as usize)?;
        if section.kind == 1 && section.flags & 2 == 0 {
            let name = read_at(
                file,
                names.offset.checked_add(section.name)?,
                13.min(names.size - section.name.min(names.size)),
            )?;
            if name.starts_with(b".debug_info\0") || name.starts_with(b".zdebug_info\0") {
                return Some(true);
            }
        }
    }
    Some(false)
}

/// The parts of an ELF section header the probe reads.
struct Header {
    name: u64,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
}

impl Header {
    fn read(field: Fields, wide: bool, table: &[u8], at: usize) -> Option<Self> {
        let (name, kind, flags) = if wide {
            (field.u32(table, at)?, field.u32(table, at + 4)?, field.u64(table, at + 8)?)
        } else {
            (field.u32(table, at)?, field.u32(table, at + 4)?, u64::from(field.u32(table, at + 8)?))
        };
        let (offset, size) = if wide {
            (field.u64(table, at + 0x18)?, field.u64(table, at + 0x20)?)
        } else {
            (u64::from(field.u32(table, at + 0x10)?), u64::from(field.u32(table, at + 0x14)?))
        };
        Some(Header { name: u64::from(name), kind, flags, offset, size })
    }
}

fn macho<const WIDE: bool>(file: &mut (impl Read + Seek), head: &[u8]) -> Option<bool> {
    let field = Fields { big: false };
    // MH_OBJECT only, as for ELF.
    if field.u32(head, 12)? != 1 {
        return None;
    }
    let (ncmds, sizeofcmds) = (field.u32(head, 16)?, field.u32(head, 20)?);
    let commands = read_at(file, if WIDE { 32 } else { 28 }, u64::from(sizeofcmds).min(MAX_TABLE))?;
    let (segment, header, section) = if WIDE { (0x19, 72, 80) } else { (0x1, 56, 68) };
    let mut at = 0usize;
    for _ in 0..ncmds {
        let (command, size) = (field.u32(&commands, at)?, field.u32(&commands, at + 4)? as usize);
        if command == segment {
            let count = field.u32(&commands, at + header - 8)? as usize;
            for index in 0..count {
                let start = at + header + index * section;
                let name = commands.get(start..start + 16)?;
                if name.starts_with(b"__debug_info") {
                    return Some(true);
                }
            }
        }
        at = at.checked_add(size).filter(|_| size >= 8)?;
    }
    Some(false)
}

/// Where the string table of a COFF object is, after the symbols. Objects of
/// the machines bald links, with no optional header.
fn coff_strings(head: &[u8]) -> Option<u64> {
    let field = Fields { big: false };
    if !matches!(field.u16(head, 0)?, 0x8664 | 0x14c | 0xaa64 | 0x1c4) || field.u16(head, 16)? != 0 {
        return None;
    }
    let (symbols, nsyms) = (u64::from(field.u32(head, 8)?), u64::from(field.u32(head, 12)?));
    symbols.checked_add(nsyms.checked_mul(18)?)
}

fn coff(file: &mut (impl Read + Seek), head: &[u8]) -> Option<bool> {
    let field = Fields { big: false };
    let strings = coff_strings(head)?;
    let count = u64::from(field.u16(head, 2)?);
    // Many sections: as for ELF, the last headers hold the debug ones
    // (CodeView's `.debug$S` also follows each function).
    let first = count.saturating_sub(if count * 40 > WHOLE_NAMES { TAIL_SECTIONS } else { count });
    let table = read_at(file, 20 + first * 40, (count - first) * 40)?;
    for header in table.as_chunks::<40>().0 {
        let name = &header[..8];
        let name = &name[..name.iter().position(|&byte| byte == 0).unwrap_or(8)];
        if (name == b".debug$T" && field.u32(header, 16)? > 4)
            || (name == b".debug$S" && codeview_debug(file, field, header))
        {
            return Some(true);
        }
        // A long name is `/offset` into the string table after the symbols.
        let Some(offset) =
            name.strip_prefix(b"/").and_then(|digits| std::str::from_utf8(digits).ok()?.parse::<u64>().ok())
        else {
            continue;
        };
        if read_at(file, strings.checked_add(offset)?, 12).is_some_and(|name| name == b".debug_info\0") {
            return Some(true);
        }
    }
    Some(false)
}

fn codeview_debug(file: &mut (impl Read + Seek), field: Fields, header: &[u8; 40]) -> bool {
    let size = u64::from(field.u32(header, 16).unwrap_or(0));
    // Clang can emit compiler identification alone at -g0. Inspect a
    // bounded prefix for line tables or symbols beyond that identification.
    let offset = u64::from(field.u32(header, 20).unwrap_or(0));
    let Some(bytes) = read_at(file, offset, size.min(4096)) else { return false };
    if field.u32(&bytes, 0) != Some(4) {
        return false;
    }
    let mut subsection = 4;
    while let (Some(kind), Some(len)) = (field.u32(&bytes, subsection), field.u32(&bytes, subsection + 4)) {
        let start = subsection + 8;
        let Some(end) = start.checked_add(len as usize) else { break };
        if end as u64 > size {
            break;
        }
        if matches!(kind, 0xf2 | 0xf6) && len != 0 {
            return true;
        }
        if kind == 0xf1 {
            let mut symbol = start;
            while symbol + 4 <= end.min(bytes.len()) {
                let len = usize::from(field.u16(&bytes, symbol).unwrap_or(0));
                if len < 2 || symbol + 2 + len > end {
                    break;
                }
                if !matches!(field.u16(&bytes, symbol + 2), Some(0x1101 | 0x1116 | 0x113c)) {
                    return true;
                }
                symbol += 2 + len;
            }
        }
        subsection = end.next_multiple_of(4);
    }
    false
}

/// A WebAssembly object keeps DWARF in custom sections; its few dozen
/// section headers are read in turn, skipping their contents.
fn wasm(file: &mut (impl Read + Seek)) -> Option<bool> {
    let end = file.seek(SeekFrom::End(0)).ok()?;
    let mut at = 8u64;
    // Room for a section's id, its size and a custom section's name.
    let mut header = [0u8; 1 + 5 + 5 + 12];
    while at < end {
        file.seek(SeekFrom::Start(at)).ok()?;
        let len = read_up_to(file, &mut header)?;
        let header = &header[..len];
        let (&id, rest) = header.split_first()?;
        let (size, used) = leb128(rest)?;
        if id == 0 {
            let (name_len, name_used) = leb128(&rest[used..])?;
            let name = rest.get(used + name_used..)?;
            if name_len == 11 && name.starts_with(b".debug_info") {
                return Some(true);
            }
        }
        at = at.checked_add(1 + used as u64)?.checked_add(size)?;
    }
    (at == end).then_some(false)
}

/// An unsigned LEB128 of up to five bytes, as wasm section sizes are, and
/// how many bytes it took.
fn leb128(bytes: &[u8]) -> Option<(u64, usize)> {
    let mut value = 0u64;
    for (index, &byte) in bytes.iter().take(5).enumerate() {
        value |= u64::from(byte & 0x7f) << (7 * index);
        if byte & 0x80 == 0 {
            return Some((value, index + 1));
        }
    }
    None
}

#[derive(Clone, Copy)]
struct Fields {
    big: bool,
}

impl Fields {
    fn bytes<const N: usize>(self, data: &[u8], at: usize) -> Option<[u8; N]> {
        let mut bytes: [u8; N] = data.get(at..at.checked_add(N)?)?.try_into().ok()?;
        if self.big {
            bytes.reverse();
        }
        Some(bytes)
    }
    fn u16(self, data: &[u8], at: usize) -> Option<u16> {
        self.bytes(data, at).map(u16::from_le_bytes)
    }
    fn u32(self, data: &[u8], at: usize) -> Option<u32> {
        self.bytes(data, at).map(u32::from_le_bytes)
    }
    fn u64(self, data: &[u8], at: usize) -> Option<u64> {
        self.bytes(data, at).map(u64::from_le_bytes)
    }
}

/// Bitcode larger than this is not searched whole: `None` unless its first
/// part settles it.
const BITCODE_SCAN: u64 = 16 << 20;

/// An LLVM bitcode module (bare or in its wrapper) built with debug
/// information names the `Debug Info Version` module flag, which its
/// metadata string table holds verbatim (about a tenth of the way in).
fn bitcode(file: &mut (impl Read + Seek)) -> Option<bool> {
    file.seek(SeekFrom::Start(0)).ok()?;
    let mut bytes = Vec::new();
    file.take(BITCODE_SCAN).read_to_end(&mut bytes).ok()?;
    if memchr::memmem::find(&bytes, b"Debug Info Version").is_some() {
        Some(true)
    } else {
        (bytes.len() as u64 != BITCODE_SCAN).then_some(false)
    }
}

fn read_up_to(file: &mut impl Read, buffer: &mut [u8]) -> Option<usize> {
    let mut filled = 0;
    while filled < buffer.len() {
        match file.read(&mut buffer[filled..]) {
            Ok(0) => break,
            Ok(read) => filled += read,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => return None,
        }
    }
    Some(filled)
}

fn read_at(file: &mut (impl Read + Seek), offset: u64, len: u64) -> Option<Vec<u8>> {
    let len = usize::try_from(len).ok().filter(|&len| len as u64 <= MAX_TABLE)?;
    file.seek(SeekFrom::Start(offset)).ok()?;
    let mut buffer = Vec::with_capacity(len);
    file.take(len as u64).read_to_end(&mut buffer).ok()?;
    (buffer.len() == len).then_some(buffer)
}
