use anyhow::Result;
use bald_error::implementation::integer_context as int_context;
use bald_macho_core::{
    ARM_THREAD_STATE64, ARM_THREAD_STATE64_COUNT, Arch, BUILD_VERSION_CMD_SIZE, DYLD_INFO_CMD_SIZE, DYSYMTAB_CMD_SIZE,
    LINKEDIT_DATA_CMD_SIZE, MAIN_CMD_SIZE, OutSec, OutputMode, SOURCE_VERSION_CMD_SIZE, SYMTAB_CMD_SIZE, SegOut,
    X86_THREAD_STATE64, X86_THREAD_STATE64_COUNT, command_string_size, padded_string_size, put, put_load_dylib_kind,
    put_rpath, put_words, put_zeros,
};
use bald_macho_ids::OutputSectionId;
use bald_macho_types::{
    LC_BUILD_VERSION, LC_CODE_SIGNATURE, LC_DATA_IN_CODE, LC_DYLD_CHAINED_FIXUPS, LC_DYLD_EXPORTS_TRIE,
    LC_DYLD_INFO_ONLY, LC_DYSYMTAB, LC_FUNCTION_STARTS, LC_ID_DYLIB, LC_LOAD_DYLINKER, LC_MAIN, LC_SEGMENT_64,
    LC_SOURCE_VERSION, LC_SUB_FRAMEWORK, LC_SYMTAB, LC_UNIXTHREAD, LC_UUID, MH_APP_EXTENSION_SAFE, MH_BINDS_TO_WEAK,
    MH_BUNDLE, MH_DEAD_STRIPPABLE_DYLIB, MH_DYLDLINK, MH_DYLIB, MH_EXECUTE, MH_HAS_TLV_DESCRIPTORS, MH_MAGIC_64,
    MH_NO_REEXPORTED_DYLIBS, MH_NOUNDEFS, MH_PIE, MH_TWOLEVEL, MH_WEAK_DEFINES, S_THREAD_LOCAL_VARIABLES, SECTION_TYPE,
    SegmentCommand64, UUID_CMD_SIZE, VERSION_MIN_CMD_SIZE, VM_PROT_EXECUTE, VM_PROT_READ, to_name16,
    version_min_command,
};

/// 1-based output section number, given the section indices in the order the
/// segments emit them (`text_out` then `data_out`).
///
/// This has to be driven by the emission order rather than recomputed from
/// `out_secs`, because the two differ: the synthetic sections (__stubs, __got,
/// __thread_ptrs) are appended to `out_secs` after the input-derived ones but
/// emitted first within their segment.
pub fn out_sec_number(order: &[OutputSectionId], target: OutputSectionId) -> usize {
    order.iter().position(|&i| i == target).map_or(0, |p| p + 1)
}

pub struct CommandInputs<'a> {
    pub header: CommandHeader<'a>,
    pub segments: CommandSegments,
    pub linkedit: CommandLinkedit,
}

pub struct CommandHeader<'a> {
    pub mode: OutputMode,
    pub install_name: &'a str,
    /// `-flat_namespace`: clears MH_TWOLEVEL in the header flags.
    pub flat_namespace: bool,
    /// LC_ID_DYLIB versions; `None` uses LLD's 0.0.0 default.
    pub compatibility_version: Option<u32>,
    pub current_version: Option<u32>,
    /// LC_BUILD_VERSION: (platform id, minimum OS, SDK version).
    pub platform_version: (u32, u32, u32),
    /// Parallel to `dylib_names`: how each is loaded.
    pub dylib_uses: Vec<bald_macho_core::DylibUse>,
    /// MH_WEAK_DEFINES; see `DyldBlobs::weak_defines`.
    pub weak_defines: bool,
    /// MH_BINDS_TO_WEAK; see `DyldBlobs::binds_to_weak`.
    pub binds_to_weak: bool,
    pub dylib_names: Vec<String>,
    /// Parallel to `dylib_names`: each dependency's (compatibility, current)
    /// version, taken from its own LC_ID_DYLIB or text stub.
    pub dylib_versions: Vec<(u32, u32)>,
    /// `-rpath` entries, emitted as LC_RPATH.
    pub rpaths: &'a [Vec<u8>],
    /// Emit LC_DYLD_CHAINED_FIXUPS + LC_DYLD_EXPORTS_TRIE instead of
    /// LC_DYLD_INFO_ONLY.
    pub chained: bool,
    pub cputype: i32,
    pub cpusubtype: i32,
    pub arch: Arch,
    pub options: &'a bald_macho_core::HeaderOptions<'a>,
}

pub struct CommandSegments {
    pub sizeofcmds: u32,
    pub text_vmsize: u64,
    pub text_filesize: u64,
    /// The data segments, in address order.
    pub data_segs: Vec<SegOut>,
    pub linkedit_fileoff: u64,
    pub linkedit_vmaddr: u64,
    pub linkedit_vmsize: u64,
    pub linkedit_size: u64,
    pub entry_addr: u64,
    pub init_routine: Option<u64>,
    pub base: u64,
    pub page: u64,
}

/// Byte range in __LINKEDIT. The tag keeps ranges for different commands distinct.
pub struct Payload<K> {
    offset: u32,
    size: u32,
    kind: core::marker::PhantomData<K>,
}
impl<K> Payload<K> {
    pub const fn new(offset: u32, size: u32) -> Self {
        Self { offset, size, kind: core::marker::PhantomData }
    }

    fn write_command(&self, out: &mut [u8], offset: &mut usize)
    where
        K: LinkeditCommand,
    {
        let cmd = K::COMMAND;
        // These commands retain the planned file offset even for an empty payload.
        let dataoff = match cmd {
            LC_DATA_IN_CODE | LC_CODE_SIGNATURE => self.offset,
            _ => present(self.offset, self.size),
        };
        put_words(out, offset, &[cmd, LINKEDIT_DATA_CMD_SIZE, dataoff, self.size]);
    }
}
pub enum Rebase {}
pub enum Bind {}
pub enum WeakBind {}
pub enum Export {}
pub enum Chained {}
pub enum FuncStarts {}
pub enum DataInCode {}
pub enum CodeSig {}
// Rebase and bind payloads are fields of LC_DYLD_INFO_ONLY, never standalone commands.
trait LinkeditCommand {
    const COMMAND: u32;
}
impl LinkeditCommand for Export {
    const COMMAND: u32 = LC_DYLD_EXPORTS_TRIE;
}
impl LinkeditCommand for Chained {
    const COMMAND: u32 = LC_DYLD_CHAINED_FIXUPS;
}
impl LinkeditCommand for FuncStarts {
    const COMMAND: u32 = LC_FUNCTION_STARTS;
}
impl LinkeditCommand for DataInCode {
    const COMMAND: u32 = LC_DATA_IN_CODE;
}
impl LinkeditCommand for CodeSig {
    const COMMAND: u32 = LC_CODE_SIGNATURE;
}

pub struct CommandLinkedit {
    pub rebase: Payload<Rebase>,
    pub bind: Payload<Bind>,
    pub weak_bind: Payload<WeakBind>,
    pub export: Payload<Export>,
    pub chained: Payload<Chained>,
    pub func_starts: Payload<FuncStarts>,
    pub data_in_code: Payload<DataInCode>,
    pub symoff: u32,
    pub nsyms: u32,
    /// Locals come first in the symbol table; LC_DYSYMTAB's ranges
    /// describe that split and dyld relies on it.
    pub nlocal: u32,
    pub ndef: u32,
    pub nundef: u32,
    pub indirect_off: u32,
    pub nindirect: u32,
    pub stroff: u32,
    pub strsize: u32,
    pub code_sig: Payload<CodeSig>,
}

/// How many symbols of each kind an image has.
pub struct SymbolCounts {
    pub total: u32,
    pub local: u32,
    pub defined: u32,
    pub undefined: u32,
    pub indirect: u32,
}

impl CommandLinkedit {
    /// The pieces of `LinkeditLayout`, by `places` and `sizes` in the order of
    /// the file. Those of the strings and the signature are `last`.
    pub fn new(places: [u32; 11], sizes: [u32; 9], last: [u32; 2], symbols: &SymbolCounts) -> Self {
        Self {
            rebase: Payload::new(places[0], sizes[0]),
            bind: Payload::new(places[1], sizes[1]),
            weak_bind: Payload::new(places[2], sizes[2]),
            chained: Payload::new(places[3], sizes[3]),
            export: Payload::new(places[4], sizes[4]),
            func_starts: Payload::new(places[5], sizes[5]),
            data_in_code: Payload::new(places[6], sizes[6]),
            symoff: places[7],
            nsyms: symbols.total,
            nlocal: symbols.local,
            ndef: symbols.defined,
            nundef: symbols.undefined,
            indirect_off: places[8],
            nindirect: symbols.indirect,
            stroff: places[9],
            strsize: last[0],
            code_sig: Payload::new(places[10], last[1]),
        }
    }
}

/// Returns where the UUID goes, if the image has one. It is zero until then.
pub fn write_header_and_commands(
    out: &mut [u8],
    commands: &CommandInputs,
    out_secs: &[OutSec],
    text_out: &[OutputSectionId],
) -> Result<Option<usize>> {
    write_commands(out, commands, out_secs, text_out).map_err(refusal)
}

fn write_commands(
    out: &mut [u8],
    commands: &CommandInputs,
    out_secs: &[OutSec],
    text_out: &[OutputSectionId],
) -> std::result::Result<Option<usize>, Refused> {
    let CommandInputs { header, segments, linkedit } = commands;
    let header_size = header.arch.header_size() as usize;
    let commands_end = header_size.checked_add(segments.sizeofcmds as usize).ok_or(Refused::Range)?;
    if commands_end > out.len() {
        return Err(Refused::Past { end: commands_end, size: out.len() });
    }
    check_names(header)?;

    let mut offset = 0;
    put_mach_header(out, &mut offset, header, segments, linkedit, out_secs)?;
    write_segment_commands(out, &mut offset, header, segments, out_secs, text_out)?;
    write_dyld_commands(out, &mut offset, header, linkedit);
    write_symbol_commands(out, &mut offset, linkedit, header.options.no_dysymtab);
    write_init_routine(out, &mut offset, header.arch, segments.init_routine)?;
    write_dylib_identity(out, &mut offset, header)?;
    write_umbrella(out, &mut offset, header)?;
    write_strings(out, &mut offset, header)?;
    if header.mode.is_dylib_like() {
        write_dependencies(out, &mut offset, header);
    }

    if !header.options.no_function_starts {
        linkedit.func_starts.write_command(out, &mut offset);
    }
    if !header.options.no_data_in_code {
        linkedit.data_in_code.write_command(out, &mut offset);
    }
    write_encryption(out, &mut offset, header, segments.text_filesize, out_secs, text_out)?;
    let uuid = write_uuid_and_versions(out, &mut offset, header);
    match header.mode {
        OutputMode::DynamicExecutable => write_dynamic_executable_commands(out, &mut offset, header, segments),
        OutputMode::StaticExecutable => write_unix_thread(out, &mut offset, header.arch, segments.entry_addr),
        OutputMode::Dylib | OutputMode::Bundle => Ok(()),
    }?;
    if !header.options.no_code_signature {
        linkedit.code_sig.write_command(out, &mut offset);
    }
    if offset != commands_end {
        return Err(Refused::Written { reserved: segments.sizeofcmds, emitted: offset - header_size });
    }
    Ok(uuid)
}

/// The size of a command with a name behind `head` bytes.
fn string_size(head: u32, len: usize, field: &'static str) -> std::result::Result<u32, Refused> {
    let Ok(short) = u32::try_from(len) else {
        return Err(Refused::Name { head, len, field });
    };
    padded_string_size(head, short).ok_or(Refused::Name { head, len, field })
}

fn check_names(header: &CommandHeader<'_>) -> std::result::Result<(), Refused> {
    string_size(24, header.install_name.len(), "install name")?;
    for name in &header.dylib_names {
        string_size(24, name.len(), "dependency name")?;
    }
    for path in header.rpaths {
        string_size(12, path.len(), "rpath")?;
    }
    Ok(())
}

/// A command that holds only a name.
fn put_name(
    out: &mut [u8],
    offset: &mut usize,
    command: u32,
    name: &[u8],
    field: &'static str,
) -> std::result::Result<(), Refused> {
    let cmdsize = string_size(12, name.len(), field)?;
    put_words(out, offset, &[command, cmdsize, 12]);
    put(out, offset, name);
    put_zeros(out, offset, cmdsize as usize - 12 - name.len());
    Ok(())
}

/// Run by dyld before source constructors, with the image's slide added. Unlike
/// a pointer section, this needs no writable page or rebase.
fn write_init_routine(
    out: &mut [u8],
    offset: &mut usize,
    arch: Arch,
    address: Option<u64>,
) -> std::result::Result<(), Refused> {
    let Some(address) = address else {
        return Ok(());
    };
    if arch.is_64() {
        put_words(out, offset, &[bald_macho_types::LC_ROUTINES_64, bald_macho_core::ROUTINES_64_CMD_SIZE]);
        put(out, offset, &address.to_le_bytes());
        put_zeros(out, offset, 56);
    } else {
        put_words(out, offset, &[bald_macho_types::LC_ROUTINES, bald_macho_types::ROUTINES_CMD_SIZE]);
        put_word(out, offset, arch, address, "initializer address")?;
        put_zeros(out, offset, 28);
    }
    Ok(())
}

fn write_umbrella(out: &mut [u8], offset: &mut usize, header: &CommandHeader<'_>) -> std::result::Result<(), Refused> {
    match header.options.umbrella {
        Some(umbrella) if matches!(header.mode, OutputMode::Dylib) => {
            put_name(out, offset, LC_SUB_FRAMEWORK, umbrella.as_bytes(), "umbrella name")
        }
        _ => Ok(()),
    }
}

/// Commands which hold only a string.
fn write_strings(out: &mut [u8], offset: &mut usize, header: &CommandHeader<'_>) -> std::result::Result<(), Refused> {
    for (cmd, string) in &header.options.string_commands {
        put_name(out, offset, *cmd, string.as_bytes(), "load-command string")?;
    }
    Ok(())
}

/// LC_ENCRYPTION_INFO: the text's range from its first section on.
fn write_encryption(
    out: &mut [u8],
    offset: &mut usize,
    header: &CommandHeader<'_>,
    text_filesize: u64,
    out_secs: &[OutSec],
    text_out: &[OutputSectionId],
) -> std::result::Result<(), Refused> {
    if !header.options.encryptable {
        return Ok(());
    }
    let mut first = None;
    for section in text_out {
        let at = u64::from(out_secs[section.index()].offset);
        if first.is_none_or(|first| at < first) {
            first = Some(at);
        }
    }
    let cryptoff = first.unwrap_or(text_filesize);
    let cryptsize = text_filesize.checked_sub(cryptoff).ok_or(Refused::Encrypted)?;
    let cryptoff = u32::try_from(cryptoff).map_err(|e| Refused::Integer(e, "encrypted text offset exceeds u32"))?;
    let cryptsize = u32::try_from(cryptsize).map_err(|e| Refused::Integer(e, "encrypted text size exceeds u32"))?;
    if header.arch.is_64() {
        let command = bald_macho_types::LC_ENCRYPTION_INFO_64;
        put_words(out, offset, &[command, bald_macho_types::ENCRYPTION_INFO_64_CMD_SIZE, cryptoff, cryptsize, 0, 0]);
    } else {
        let command = bald_macho_types::LC_ENCRYPTION_INFO;
        put_words(out, offset, &[command, bald_macho_types::ENCRYPTION_INFO_CMD_SIZE, cryptoff, cryptsize, 0]);
    }
    Ok(())
}

fn header_flags(header: &CommandHeader<'_>, linkedit: &CommandLinkedit, out_secs: &[OutSec]) -> u32 {
    let dylib = matches!(header.mode, OutputMode::Dylib);
    let mut flags = 0;
    // dyld only installs the real thread-local accessor for images advertising
    // descriptors, even when the section contents themselves are correct.
    if out_secs.iter().any(|section| section.flags & SECTION_TYPE == S_THREAD_LOCAL_VARIABLES) {
        flags |= MH_HAS_TLV_DESCRIPTORS;
    }
    if header.weak_defines {
        flags |= MH_WEAK_DEFINES;
    }
    if header.binds_to_weak {
        flags |= MH_BINDS_TO_WEAK;
    }
    if dylib && header.options.app_extension_safe {
        flags |= MH_APP_EXTENSION_SAFE;
    }
    if dylib && header.options.dead_strippable_dylib {
        flags |= MH_DEAD_STRIPPABLE_DYLIB;
    }
    if matches!(header.mode, OutputMode::StaticExecutable) {
        return flags | MH_NOUNDEFS;
    }
    flags |= MH_DYLDLINK;
    if !header.flat_namespace {
        flags |= MH_TWOLEVEL;
    }
    // Only a flat-namespace image has undefined symbols in ld64's
    // sense: two-level imports each name the dylib to find them in.
    if !header.flat_namespace || linkedit.nundef == 0 {
        flags |= MH_NOUNDEFS;
    }
    if header.mode.is_dynamic_executable() && !header.options.no_pie {
        flags |= MH_PIE;
    }
    if dylib && !header.dylib_uses.iter().any(|dylib_use| dylib_use.reexport) {
        flags |= MH_NO_REEXPORTED_DYLIBS;
    }
    flags
}

fn add(count: u32, more: u32) -> std::result::Result<u32, Refused> {
    count.checked_add(more).ok_or(Refused::Count)
}

fn count_commands(header: &CommandHeader<'_>, segments: &CommandSegments) -> std::result::Result<u32, Refused> {
    let data_segments = u32::try_from(segments.data_segs.len())
        .map_err(|e| Refused::Integer(e, "Mach-O data-segment count exceeds u32"))?;
    let dependencies = u32::try_from(header.dylib_names.len())
        .map_err(|e| Refused::Integer(e, "Mach-O dependency count exceeds u32"))?;
    let rpaths =
        u32::try_from(header.rpaths.len()).map_err(|e| Refused::Integer(e, "Mach-O rpath count exceeds u32"))?;
    // Those that every image of the kind has, without data segments.
    let fixed = match header.mode {
        OutputMode::StaticExecutable => 12,
        OutputMode::DynamicExecutable => 14,
        OutputMode::Dylib => 12,
        OutputMode::Bundle => 11,
    };
    let mut count = add(fixed, data_segments)?;
    if header.mode.has_dyld() {
        count = add(count, u32::from(header.chained))?;
        count = add(count, dependencies)?;
        count = add(count, rpaths)?;
    }
    count = add(count, u32::from(segments.init_routine.is_some()))?;
    count.checked_add_signed(header.options.command_count_change(header.mode)).ok_or(Refused::Count)
}

fn put_mach_header(
    out: &mut [u8],
    offset: &mut usize,
    header: &CommandHeader<'_>,
    segments: &CommandSegments,
    linkedit: &CommandLinkedit,
    out_secs: &[OutSec],
) -> std::result::Result<(), Refused> {
    let count = count_commands(header, segments)?;
    let filetype = match header.mode {
        OutputMode::Bundle => MH_BUNDLE,
        OutputMode::Dylib => MH_DYLIB,
        OutputMode::DynamicExecutable | OutputMode::StaticExecutable => MH_EXECUTE,
    };
    let magic = if header.arch.is_64() { MH_MAGIC_64 } else { bald_macho_types::MH_MAGIC };
    let (platform, minimum, _) = header.platform_version;
    let library =
        header.mode.is_dynamic_executable() && header.arch == Arch::X86_64 && platform == 1 && minimum >= 0x000a_0500;
    let subtype = if library { header.cpusubtype | i32::MIN } else { header.cpusubtype };
    let flags = header_flags(header, linkedit, out_secs);
    let words = [magic, header.cputype as u32, subtype as u32, filetype, count, segments.sizeofcmds, flags];
    put_words(out, offset, &words);
    if header.arch.is_64() {
        put(out, offset, &[0; 4]);
    }
    Ok(())
}

/// The most and the first access of a segment, which options can change.
fn protections(header: &CommandHeader<'_>, name: &str, default: (i32, i32)) -> (i32, i32) {
    for (segment, max, init) in header.options.segment_protections {
        if segment.as_str() == name {
            return (*max, *init);
        }
    }
    default
}

fn write_page_zero(out: &mut [u8], offset: &mut usize, header: &CommandHeader<'_>) -> std::result::Result<(), Refused> {
    let size = header.options.base_for(header.mode, header.arch);
    if header.mode.is_dylib_like() || size == 0 {
        return Ok(());
    }
    let (maxprot, initprot) = protections(header, "__PAGEZERO", (0, 0));
    let page_zero = SegmentCommand64 {
        cmd: LC_SEGMENT_64,
        cmdsize: 72,
        segname: to_name16("__PAGEZERO"),
        vmaddr: 0,
        vmsize: size,
        fileoff: 0,
        filesize: 0,
        maxprot,
        initprot,
        nsects: 0,
        flags: 0,
    };
    put_segment(out, offset, header.arch, &page_zero)
}

fn write_data_segments(
    out: &mut [u8],
    offset: &mut usize,
    arch: Arch,
    segments: &[SegOut],
    out_secs: &[OutSec],
) -> std::result::Result<(), Refused> {
    for segment in segments {
        put_segment_with_sects(
            out,
            offset,
            out_secs,
            arch,
            &SegmentInputs {
                name: &segment.name,
                vmaddr: segment.vmaddr,
                vmsize: segment.vmsize,
                fileoff: segment.fileoff,
                filesize: segment.filesize,
                maxprot: segment.maxprot,
                initprot: segment.initprot,
                flags: segment.flags,
                members: &segment.members,
            },
        )?;
    }
    Ok(())
}

fn write_segment_commands(
    out: &mut [u8],
    offset: &mut usize,
    header: &CommandHeader<'_>,
    segments: &CommandSegments,
    out_secs: &[OutSec],
    text_out: &[OutputSectionId],
) -> std::result::Result<(), Refused> {
    write_page_zero(out, offset, header)?;
    let text = VM_PROT_READ | VM_PROT_EXECUTE;
    let (maxprot, initprot) = protections(header, "__TEXT", (text, text));
    put_segment_with_sects(
        out,
        offset,
        out_secs,
        header.arch,
        &SegmentInputs {
            name: "__TEXT",
            vmaddr: segments.base,
            vmsize: segments.text_vmsize,
            fileoff: 0,
            filesize: segments.text_filesize,
            maxprot,
            initprot,
            flags: 0,
            members: text_out,
        },
    )?;
    write_data_segments(out, offset, header.arch, &segments.data_segs, out_secs)?;
    let linkedit = SegmentCommand64 {
        cmd: LC_SEGMENT_64,
        cmdsize: 72,
        segname: to_name16("__LINKEDIT"),
        vmaddr: segments.linkedit_vmaddr,
        vmsize: segments.linkedit_vmsize.max(segments.page),
        fileoff: segments.linkedit_fileoff,
        filesize: segments.linkedit_size,
        maxprot: VM_PROT_READ,
        initprot: VM_PROT_READ,
        nsects: 0,
        flags: 0,
    };
    put_segment(out, offset, header.arch, &linkedit)
}

/// A __LINKEDIT table's offset, or zero when the table is empty.
fn present(offset: u32, size: u32) -> u32 {
    if size > 0 { offset } else { 0 }
}

fn write_dyld_commands(out: &mut [u8], offset: &mut usize, header: &CommandHeader<'_>, linkedit: &CommandLinkedit) {
    if !header.mode.has_dyld() {
        return;
    }
    if header.chained {
        linkedit.chained.write_command(out, offset);
        linkedit.export.write_command(out, offset);
        return;
    }

    let words = [
        LC_DYLD_INFO_ONLY,
        DYLD_INFO_CMD_SIZE,
        present(linkedit.rebase.offset, linkedit.rebase.size),
        linkedit.rebase.size,
        present(linkedit.bind.offset, linkedit.bind.size),
        linkedit.bind.size,
        present(linkedit.weak_bind.offset, linkedit.weak_bind.size),
        linkedit.weak_bind.size,
        // Nothing is bound at its first call.
        0,
        0,
        present(linkedit.export.offset, linkedit.export.size),
        linkedit.export.size,
    ];
    put_words(out, offset, &words);
}

fn write_symbol_commands(out: &mut [u8], offset: &mut usize, linkedit: &CommandLinkedit, no_dysymtab: bool) {
    let words = [LC_SYMTAB, SYMTAB_CMD_SIZE, linkedit.symoff, linkedit.nsyms, linkedit.stroff, linkedit.strsize];
    put_words(out, offset, &words);
    if no_dysymtab {
        return;
    }
    let words = [
        LC_DYSYMTAB,
        DYSYMTAB_CMD_SIZE,
        // The first and the number of local symbols, definitions and imports.
        0,
        linkedit.nlocal,
        linkedit.nlocal,
        linkedit.ndef,
        linkedit.nlocal + linkedit.ndef,
        linkedit.nundef,
        // Contents, modules and references of old images.
        0,
        0,
        0,
        0,
        0,
        0,
        present(linkedit.indirect_off, linkedit.nindirect),
        linkedit.nindirect,
        // Relocations.
        0,
        0,
        0,
        0,
    ];
    put_words(out, offset, &words);
}

fn write_dylib_identity(
    out: &mut [u8],
    offset: &mut usize,
    header: &CommandHeader<'_>,
) -> std::result::Result<(), Refused> {
    if !matches!(header.mode, OutputMode::Dylib) {
        return Ok(());
    }
    let name = header.install_name.as_bytes();
    let cmdsize = string_size(24, name.len(), "install name")?;
    let current = header.current_version.unwrap_or(0);
    let compatibility = header.compatibility_version.unwrap_or(0);
    // The name's offset and a timestamp, then the versions.
    put_words(out, offset, &[LC_ID_DYLIB, cmdsize, 24, 1, current, compatibility]);
    put(out, offset, name);
    put_zeros(out, offset, cmdsize as usize - 24 - name.len());
    Ok(())
}

fn write_dependencies(out: &mut [u8], offset: &mut usize, header: &CommandHeader<'_>) {
    for (index, dependency) in header.dylib_names.iter().enumerate() {
        put_load_dylib_kind(
            out,
            offset,
            dependency,
            header.dylib_uses.get(index).copied().unwrap_or_default(),
            header.dylib_versions.get(index).copied().unwrap_or((0x1_0000, 0x1_0000)),
        );
    }
    for rpath in header.rpaths {
        put_rpath(out, offset, rpath);
    }
}

/// Fill in the UUID, which depends on the rest of the file.
pub fn put_uuid(out: &mut [u8], mut at: usize, uuid: &[u8; 16]) {
    put(out, &mut at, uuid);
}

/// Returns where the UUID goes.
fn write_uuid_and_versions(out: &mut [u8], offset: &mut usize, header: &CommandHeader<'_>) -> Option<usize> {
    let uuid = if header.options.no_uuid {
        None
    } else {
        put_words(out, offset, &[LC_UUID, UUID_CMD_SIZE]);
        let uuid = *offset;
        put(out, offset, &[0; 16]);
        Some(uuid)
    };
    if !header.options.no_version_command {
        write_version(out, offset, header, header.platform_version);
        if let Some(variant) = header.options.platform_variant {
            write_version(out, offset, header, variant);
        }
    }
    if !header.options.no_source_version {
        put_words(out, offset, &[LC_SOURCE_VERSION, SOURCE_VERSION_CMD_SIZE]);
        put(out, offset, &header.options.source_version.to_le_bytes());
    }
    uuid
}

fn write_version(
    out: &mut [u8],
    offset: &mut usize,
    header: &CommandHeader<'_>,
    (platform, minos, sdk): (u32, u32, u32),
) {
    if header.options.platform_variant.is_none()
        && let Some(command) = version_min_command(platform, minos, header.arch == Arch::Arm64)
    {
        put_words(out, offset, &[command, VERSION_MIN_CMD_SIZE, minos, sdk]);
    } else {
        put_words(out, offset, &[LC_BUILD_VERSION, BUILD_VERSION_CMD_SIZE, platform, minos, sdk, 0]);
    }
}

fn write_dynamic_executable_commands(
    out: &mut [u8],
    offset: &mut usize,
    header: &CommandHeader<'_>,
    segments: &CommandSegments,
) -> std::result::Result<(), Refused> {
    put_name(out, offset, LC_LOAD_DYLINKER, b"/usr/lib/dyld", "dynamic-linker path")?;

    // An absolute entry symbol may lie below the image: LC_MAIN holds an
    // offset into it, which must not wrap.
    let Some(entry) = segments.entry_addr.checked_sub(segments.base) else {
        return Err(Refused::Entry(segments.entry_addr));
    };
    put_words(out, offset, &[LC_MAIN, MAIN_CMD_SIZE]);
    put(out, offset, &entry.to_le_bytes());
    put(out, offset, &header.options.stack_size.to_le_bytes());
    write_dependencies(out, offset, header);
    Ok(())
}

fn write_unix_thread(
    out: &mut [u8],
    offset: &mut usize,
    arch: Arch,
    entry_addr: u64,
) -> std::result::Result<(), Refused> {
    // The state count is in 32-bit words. The PC is the only nonzero
    // register, at 64-bit slot 32 on arm64 and slot 16 (RIP) on x86-64.
    let (flavor, count, pc) = match arch {
        Arch::Arm64 => (ARM_THREAD_STATE64, ARM_THREAD_STATE64_COUNT, 32),
        Arch::X86_64 => (X86_THREAD_STATE64, X86_THREAD_STATE64_COUNT, 16),
        Arch::Arm => (bald_macho_core::ARM_THREAD_STATE, bald_macho_core::ARM_THREAD_STATE_COUNT, 15),
    };
    let word = arch.ptr_size() as usize;
    put_words(out, offset, &[LC_UNIXTHREAD, 16 + count * 4, flavor, count]);
    put_zeros(out, offset, pc * word);
    put_word(out, offset, arch, entry_addr, "entry point")?;
    put_zeros(out, offset, count as usize * 4 - (pc + 1) * word);
    Ok(())
}

struct SegmentInputs<'a> {
    name: &'a str,
    vmaddr: u64,
    vmsize: u64,
    fileoff: u64,
    filesize: u64,
    maxprot: i32,
    initprot: i32,
    flags: u32,
    members: &'a [OutputSectionId],
}

/// Why the commands cannot be written.
enum Refused {
    /// A field that needs 64 bits in a 32-bit image.
    Wide(&'static str),
    Missing(usize),
    Sections,
    /// A number that does not fit its field.
    Integer(std::num::TryFromIntError, &'static str),
    Range,
    Past {
        end: usize,
        size: usize,
    },
    /// A name that is too long for a command with `head` bytes before it.
    Name {
        head: u32,
        len: usize,
        field: &'static str,
    },
    Count,
    Encrypted,
    Entry(u64),
    Written {
        reserved: u32,
        emitted: usize,
    },
}

#[cold]
fn refusal(why: Refused) -> anyhow::Error {
    match why {
        Refused::Wide(field) => anyhow::anyhow!("32-bit Mach-O {field} exceeds u32"),
        Refused::Missing(index) => {
            anyhow::anyhow!("Mach-O segment references missing section {index}")
        }
        Refused::Sections => anyhow::anyhow!("Mach-O segment command size exceeds u32"),
        Refused::Integer(error, message) => int_context(error, message),
        Refused::Range => anyhow::anyhow!("Mach-O command range overflows usize"),
        Refused::Past { end, size } => {
            anyhow::anyhow!("Mach-O header reserves commands through {end:#x}, past the {size:#x}-byte image")
        }
        Refused::Name { head, len, field } => {
            let size = if head == 24 { command_string_size::<24> } else { command_string_size::<12> };
            size(len, field).err().unwrap_or_else(|| anyhow::anyhow!("Mach-O {field} is too long"))
        }
        Refused::Count => anyhow::anyhow!("Mach-O load-command count exceeds u32"),
        Refused::Encrypted => anyhow::anyhow!("encrypted text precedes its payload"),
        Refused::Entry(address) => anyhow::anyhow!("entry point address {address:#x} is outside the image"),
        Refused::Written { reserved, emitted } => {
            anyhow::anyhow!("Mach-O command plan reserved {reserved} bytes, but the writer emitted {emitted}")
        }
    }
}

/// Write an address or a size, which has the architecture's word size.
fn put_word(
    out: &mut [u8],
    off: &mut usize,
    arch: Arch,
    value: u64,
    field: &'static str,
) -> std::result::Result<(), Refused> {
    if arch.is_64() {
        put(out, off, &value.to_le_bytes());
    } else {
        let value = u32::try_from(value).map_err(|_| Refused::Wide(field))?;
        put(out, off, &value.to_le_bytes());
    }
    Ok(())
}

fn put_segment(
    out: &mut [u8],
    off: &mut usize,
    arch: Arch,
    seg: &SegmentCommand64,
) -> std::result::Result<(), Refused> {
    let command = if arch.is_64() { LC_SEGMENT_64 } else { bald_macho_types::LC_SEGMENT };
    put(out, off, &command.to_le_bytes());
    put(out, off, &arch.segment_command_size(seg.nsects).to_le_bytes());
    put(out, off, &seg.segname);
    put_word(out, off, arch, seg.vmaddr, "segment address")?;
    put_word(out, off, arch, seg.vmsize, "segment size")?;
    put_word(out, off, arch, seg.fileoff, "segment file offset")?;
    put_word(out, off, arch, seg.filesize, "segment file size")?;
    put(out, off, &seg.maxprot.to_le_bytes());
    put(out, off, &seg.initprot.to_le_bytes());
    put(out, off, &seg.nsects.to_le_bytes());
    put(out, off, &seg.flags.to_le_bytes());
    Ok(())
}

/// Write one section record. Its size leaves out the private tail.
fn put_section(out: &mut [u8], off: &mut usize, arch: Arch, section: &OutSec) -> std::result::Result<(), Refused> {
    put(out, off, &to_name16(&section.sectname));
    put(out, off, &to_name16(&section.segname));
    put_word(out, off, arch, section.addr, "section address")?;
    put_word(out, off, arch, section.extent.visible(), "section size")?;
    let offset = if section.zerofill { 0 } else { section.offset };
    put(out, off, &offset.to_le_bytes());
    put(out, off, &section.align_pow2.to_le_bytes());
    // The relocations' offset and count.
    put(out, off, &[0; 8]);
    put(out, off, &section.flags.to_le_bytes());
    // The indirect symbols' start and a stub's size, for stubs and slots.
    put(out, off, &section.reserved1.to_le_bytes());
    put(out, off, &section.reserved2.to_le_bytes());
    if arch.is_64() {
        put(out, off, &[0; 4]);
    }
    Ok(())
}

fn put_segment_with_sects(
    out: &mut [u8],
    off: &mut usize,
    out_secs: &[OutSec],
    arch: Arch,
    segment: &SegmentInputs<'_>,
) -> std::result::Result<(), Refused> {
    let &SegmentInputs { name, vmaddr, vmsize, fileoff, filesize, maxprot, initprot, flags, members } = segment;
    // The command's size has to fit, with 72 bytes before 80 for each section.
    if members.len() > (u32::MAX as usize - 72) / 80 {
        return Err(Refused::Sections);
    }
    let nsects = members.len() as u32;
    let seg = SegmentCommand64 {
        cmd: LC_SEGMENT_64,
        cmdsize: 72 + 80 * nsects,
        segname: to_name16(name),
        vmaddr,
        vmsize,
        fileoff,
        filesize,
        maxprot,
        initprot,
        nsects,
        flags,
    };
    put_segment(out, off, arch, &seg)?;
    let mut at = 0;
    while at < members.len() {
        let index = members[at].index();
        let section = out_secs.get(index).ok_or(Refused::Missing(index))?;
        put_section(out, off, arch, section)?;
        at += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_binary_read::endian::{ByteOrder, Le};

    static NO_OPTIONS: bald_par::Lazy<bald_macho_core::HeaderOptions<'static>> =
        bald_par::Lazy::new(bald_macho_core::HeaderOptions::default);

    fn static_commands(sizeofcmds: u32) -> CommandInputs<'static> {
        CommandInputs {
            header: CommandHeader {
                mode: OutputMode::StaticExecutable,
                install_name: "a.out",
                flat_namespace: false,
                compatibility_version: None,
                current_version: None,
                platform_version: (1, 11 << 16, 11 << 16),
                dylib_uses: Vec::new(),
                weak_defines: false,
                binds_to_weak: false,
                dylib_names: Vec::new(),
                dylib_versions: Vec::new(),
                rpaths: &[],
                chained: false,
                cputype: Arch::X86_64.cputype(),
                cpusubtype: Arch::X86_64.cpusubtype(),
                arch: Arch::X86_64,
                options: &NO_OPTIONS,
            },
            segments: CommandSegments {
                sizeofcmds,
                text_vmsize: 0x1000,
                text_filesize: 0x1000,
                data_segs: Vec::new(),
                linkedit_fileoff: 0x1000,
                linkedit_vmaddr: 0x1_0000_1000,
                linkedit_vmsize: 0x1000,
                linkedit_size: 0,
                entry_addr: 0x1_0000_0800,
                init_routine: None,
                base: 0x1_0000_0000,
                page: 0x1000,
            },
            linkedit: CommandLinkedit {
                rebase: Payload::new(0, 0),
                bind: Payload::new(0, 0),
                weak_bind: Payload::new(0, 0),
                export: Payload::new(0, 0),
                chained: Payload::new(0, 0),
                func_starts: Payload::new(0, 0),
                data_in_code: Payload::new(0, 0),
                symoff: 0,
                nsyms: 0,
                nlocal: 0,
                ndef: 0,
                nundef: 0,
                indirect_off: 0,
                nindirect: 0,
                stroff: 0,
                strsize: 0,
                code_sig: Payload::new(0, 0),
            },
        }
    }

    #[test]
    fn writes_and_counts_static_x86_commands() {
        const COMMAND_BYTES: u32 = 616;
        let mut output = vec![0u8; 32 + usize::try_from(COMMAND_BYTES).unwrap()];
        write_header_and_commands(&mut output, &static_commands(COMMAND_BYTES), &[], &[]).unwrap();
        assert_eq!(Le::get_at::<u32>(&output, 16), 12);
        assert_eq!(Le::get_at::<u32>(&output, 20), COMMAND_BYTES);
    }

    #[test]
    fn rejects_short_or_mismatched_command_regions() {
        const COMMAND_BYTES: u32 = 616;
        let error =
            write_header_and_commands(&mut vec![0u8; 647], &static_commands(COMMAND_BYTES), &[], &[]).unwrap_err();
        assert!(error.to_string().contains("past the"), "{error}");

        let error =
            write_header_and_commands(&mut vec![0u8; 1024], &static_commands(COMMAND_BYTES - 1), &[], &[]).unwrap_err();
        assert!(error.to_string().contains("writer emitted"), "{error}");
    }

    #[test]
    fn validates_variable_command_string_sizes() {
        assert_eq!(command_string_size::<12>("/usr/lib/dyld".len(), "path").unwrap(), 32);
        assert_eq!(command_string_size::<24>("libx.dylib".len(), "name").unwrap(), 40);
    }
}
