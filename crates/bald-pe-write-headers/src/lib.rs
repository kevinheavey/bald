use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_CNT_UNINITIALIZED_DATA};
use bald_error::Diagnostic;
use bald_error_core::ErrorKind;
use bald_pe_write_plan::OutSec;
use bald_pe_write_types::OutputSectionId;

// DOS stub code and message; the "MZ" header is written separately.
const DOS_STUB: [u8; 64] = [
    0x0e, 0x1f, 0xba, 0x0e, 0x00, 0xb4, 0x09, 0xcd, 0x21, 0xb8, 0x01, 0x4c, 0xcd, 0x21, b'T', b'h', b'i', b's', b' ',
    b'p', b'r', b'o', b'g', b'r', b'a', b'm', b' ', b'c', b'a', b'n', b'n', b'o', b't', b' ', b'b', b'e', b' ', b'r',
    b'u', b'n', b' ', b'i', b'n', b' ', b'D', b'O', b'S', b' ', b'm', b'o', b'd', b'e', b'.', b'\r', b'\r', b'\n',
    b'$', 0, 0, 0, 0, 0, 0, 0,
];

const LLD_DOS_STUB: [u8; 56] =
    *b"\x0e\x1f\xba\x0e\x00\xb4\x09\xcd\x21\xb8\x01\x4c\xcd\x21This program cannot be run in DOS mode.$\0\0";

pub struct HeaderInputs<'a> {
    pub options: HeaderOptions<'a>,
    /// lld-link's `/STUB`: the DOS program, header included, that replaces
    /// Bald's own.
    pub dos_stub: Option<&'a [u8]>,
    pub output_sections: &'a [OutSec],
    pub section_order: &'a [OutputSectionId],
    /// GNU ld: outputs only script data statements fill, which
    /// SizeOfInitializedData leaves out (`Prepared::statement_only`).
    pub statement_only: &'a [bool],
    /// The output that inherited `.text`, including /MERGE renames.
    pub text_section: Option<OutputSectionId>,
    pub entry_rva: u64,
    pub image_end: u64,
    pub headers_size: u64,
    pub reloc_rva: u64,
    pub reloc_size: u64,
    // [import_dir_rva, import_dir_size, iat_rva, iat_size]
    pub import_dirs: [u64; 4],
    // [exception_table_rva, size]
    pub exception_dir: [u64; 2],
    // [export_table_rva, size]
    pub export_dir: [u64; 2],
    // [tls_directory_rva, size]
    pub tls_dir: [u64; 2],
    // [IMAGE_DEBUG_DIRECTORY rva, size]
    pub debug_dir: [u64; 2],
    pub delay_dir: [u64; 2],
    pub load_config_dir: [u64; 2],
    pub resource_dir: [u64; 2],
}

#[derive(Clone, Copy)]
pub struct HeaderOptions<'a> {
    /// GNU ld 2.44 header versions and aggregate section-size policy.
    pub gnu_ld: bool,
    pub image: &'a bald_pe_write_plan::ImageOptions,
    /// `/align`, or more if an input section needs it.
    pub section_alignment: u32,
    pub timestamp: u32,
    pub guard_cf: bool,
    pub no_seh: bool,
}

struct EncodedSection {
    output_index: OutputSectionId,
    virtual_size: u32,
    rva: u32,
    raw_size: u32,
    file_offset: u32,
}

type DiagnosticResult<T> = std::result::Result<T, Diagnostic>;

#[cold]
fn invariant(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorKind::InternalInvariant, message)
}

fn u32_field(value: u64, field: &str) -> DiagnosticResult<u32> {
    u32::try_from(value).map_err(|_| invariant(format!("PE {field} value {value:#x} exceeds u32")))
}

fn align_section(value: u64, alignment: u64) -> DiagnosticResult<u64> {
    if alignment == 0 {
        return Err(invariant("PE section alignment must be nonzero"));
    }
    bald_arithmetic::checked_align_up(value, alignment)
        .ok_or_else(|| invariant(format!("PE section value {value:#x} overflows while aligning")))
}

fn encoded_directory([rva, size]: [u64; 2], name: &str) -> DiagnosticResult<[u32; 2]> {
    if size == 0 {
        return Ok([0, 0]);
    }
    Ok([
        u32::try_from(rva).map_err(|_| invariant(format!("PE {name} directory RVA value {rva:#x} exceeds u32")))?,
        u32::try_from(size).map_err(|_| invariant(format!("PE {name} directory size value {size:#x} exceeds u32")))?,
    ])
}

pub fn write_headers(file: &mut [u8], inputs: &HeaderInputs<'_>) -> bald_error_core::Result<()> {
    write_headers_inner(file, inputs)
        .map_err(|diagnostic| bald_error::categorize(ErrorKind::InternalInvariant, diagnostic))
}

/// What the headers say, with every number in the width of its field.
struct Encoded {
    pe_offset: u32,
    section_count: u16,
    entry_rva: u32,
    image_end: u32,
    headers_size: u32,
    /// By the index of the data directory. An empty one is zero.
    export: [u32; 2],
    import: [u32; 2],
    resource: [u32; 2],
    exception: [u32; 2],
    reloc: [u32; 2],
    debug: [u32; 2],
    tls: [u32; 2],
    load_config: [u32; 2],
    iat: [u32; 2],
    delay: [u32; 2],
    content: Content,
}

/// What the headers say of the sections.
struct Content {
    size_code: u32,
    size_init: u32,
    size_uninit: u32,
    base_of_code: u32,
    sections: Vec<EncodedSection>,
}

/// Check every field before the image changes, so callers never receive a
/// partially rewritten header after a range error.
fn encode(file_len: usize, inputs: &HeaderInputs<'_>) -> DiagnosticResult<Encoded> {
    let &HeaderInputs { section_order: order, import_dirs, .. } = inputs;
    let pe_off = pe_offset_for(inputs.dos_stub, inputs.options.gnu_ld);
    let pe_offset = u32::try_from(pe_off).map_err(|_| invariant("PE header offset exceeds u32"))?;
    let section_count =
        u16::try_from(order.len()).map_err(|_| invariant(format!("PE section count {} exceeds u16", order.len())))?;
    let required_size = (pe_off + 24)
        .checked_add(240)
        .and_then(|size| order.len().checked_mul(40).and_then(|headers| size.checked_add(headers)))
        .ok_or_else(|| invariant("PE header size overflows usize"))?;
    if file_len < required_size {
        return Err(invariant(format!("PE output is {file_len} bytes, but its headers require {required_size}")));
    }

    // The entry symbol's value is an object's, which may be anything.
    let entry_rva = inputs.entry_rva;
    let entry_rva = u32::try_from(entry_rva).map_err(|_| {
        Diagnostic::new(
            ErrorKind::InvalidInput,
            format!("the entry RVA {entry_rva:#x} (its symbol's value) is outside the image"),
        )
    })?;
    let image_end = u32_field(inputs.image_end, "image size")?;
    let headers_size = u32_field(inputs.headers_size, "headers size")?;
    let reloc = encoded_directory([inputs.reloc_rva, inputs.reloc_size], "base relocation")?;
    let import = encoded_directory([import_dirs[0], import_dirs[1]], "import")?;
    // GNU ld and lld leave an empty IAT out of the directory.
    let iat = encoded_directory([import_dirs[2], if import_dirs[1] == 0 { 0 } else { import_dirs[3] }], "IAT")?;
    let exception = encoded_directory(inputs.exception_dir, "exception")?;
    let export = encoded_directory(inputs.export_dir, "export")?;
    let tls = encoded_directory(inputs.tls_dir, "TLS")?;
    let debug = encoded_directory(inputs.debug_dir, "debug")?;
    let resource = encoded_directory(inputs.resource_dir, "resource")?;
    let load_config = encoded_directory(inputs.load_config_dir, "load configuration")?;
    let delay = encoded_directory(inputs.delay_dir, "delay import")?;
    let content = encode_sections(inputs)?;
    Ok(Encoded {
        pe_offset,
        section_count,
        entry_rva,
        image_end,
        headers_size,
        export,
        import,
        resource,
        exception,
        reloc,
        debug,
        tls,
        load_config,
        iat,
        delay,
        content,
    })
}

fn encode_sections(inputs: &HeaderInputs<'_>) -> DiagnosticResult<Content> {
    let outsecs = inputs.output_sections;
    let image = inputs.options.image;
    let file_align = u64::from(image.file_alignment);
    let direct_mapping = image.section_alignment < 0x1000 && u64::from(image.section_alignment) >= file_align;
    let mut sections = Vec::with_capacity(inputs.section_order.len());
    let mut totals = Totals { code: 0, init: 0, uninit: 0, base_of_code: 0 };
    for &index in inputs.section_order {
        let os = outsecs.get(index.index()).ok_or_else(|| {
            invariant(format!(
                "PE section order references index {}, but only {} sections exist",
                index.index(),
                outsecs.len()
            ))
        })?;
        let aligned_size = align_section(os.raw_size(), file_align)?;
        totals.add(inputs, index, os, aligned_size, file_align)?;
        sections.push(encode_section(index, os, aligned_size, direct_mapping)?);
    }
    Ok(Content {
        size_code: u32_field(totals.code, "code size")?,
        size_init: u32_field(totals.init, "initialized-data size")?,
        size_uninit: u32_field(totals.uninit, "uninitialized-data size")?,
        base_of_code: u32_field(totals.base_of_code, "base of code")?,
        sections,
    })
}

fn encode_section(
    index: OutputSectionId,
    os: &OutSec,
    aligned_size: u64,
    direct_mapping: bool,
) -> DiagnosticResult<EncodedSection> {
    let raw = os.raw_size() != 0;
    Ok(EncodedSection {
        output_index: index,
        virtual_size: u32_field(os.size, "section virtual size")?,
        rva: u32_field(os.rva, "section RVA")?,
        raw_size: u32_field(if raw { aligned_size } else { 0 }, "section raw size")?,
        file_offset: u32_field(if raw || direct_mapping { os.file_off } else { 0 }, "section file offset")?,
    })
}

/// The sizes of code, initialized and uninitialized data, and the address
/// of the first section with code.
struct Totals {
    code: u64,
    init: u64,
    uninit: u64,
    base_of_code: u64,
}

impl Totals {
    fn add(
        &mut self,
        inputs: &HeaderInputs<'_>,
        index: OutputSectionId,
        os: &OutSec,
        aligned_size: u64,
        file_align: u64,
    ) -> DiagnosticResult<()> {
        let is = |flag: u32| os.chars & flag != 0;
        let aggregate_size =
            if is(IMAGE_SCN_CNT_UNINITIALIZED_DATA) { align_section(os.size, file_align)? } else { aligned_size };
        let code = is(IMAGE_SCN_CNT_CODE) && (inputs.options.gnu_ld || inputs.text_section == Some(index));
        if code {
            if self.base_of_code == 0 {
                self.base_of_code = os.rva;
            }
            grow(&mut self.code, aggregate_size)?;
        }
        if !inputs.options.gnu_ld {
            // LLD's getSizeOfInitializedData sums the raw size of every
            // section flagged CNT_INITIALIZED_DATA (code sections included,
            // flagless ones not); SizeOfCode is the `.text` section's raw
            // size, and its writeHeader never sets SizeOfUninitializedData.
            return if is(IMAGE_SCN_CNT_INITIALIZED_DATA) { grow(&mut self.init, aligned_size) } else { Ok(()) };
        }
        if code {
            Ok(())
        } else if is(IMAGE_SCN_CNT_UNINITIALIZED_DATA) {
            grow(&mut self.uninit, aggregate_size)
        } else if uncounted(inputs, index, os) {
            Ok(())
        } else {
            grow(&mut self.init, aggregate_size)
        }
    }
}

fn grow(total: &mut u64, size: u64) -> DiagnosticResult<()> {
    *total = total.checked_add(size).ok_or_else(|| invariant("PE aggregate section size overflows u64"))?;
    Ok(())
}

/// GNU ld: sections that no size in the header counts.
fn uncounted(inputs: &HeaderInputs<'_>, index: OutputSectionId, os: &OutSec) -> bool {
    os.name.starts_with(b".debug")
        || os.name.starts_with(b".zdebug")
        || os.name.starts_with(b".stab")
        || inputs.statement_only.get(index.index()).copied().unwrap_or(false)
}

fn put16(file: &mut [u8], at: usize, value: u16) {
    Le::put_at::<u16>(file, at, value);
}

fn put32(file: &mut [u8], at: usize, value: u32) {
    Le::put_at::<u32>(file, at, value);
}

fn put64(file: &mut [u8], at: usize, value: u64) {
    Le::put_at::<u64>(file, at, value);
}

fn write_headers_inner(file: &mut [u8], inputs: &HeaderInputs<'_>) -> DiagnosticResult<()> {
    let encoded = encode(file.len(), inputs)?;
    write_encoded(file, inputs, &encoded)
}

fn write_encoded(file: &mut [u8], inputs: &HeaderInputs<'_>, encoded: &Encoded) -> DiagnosticResult<()> {
    let opts = &inputs.options;
    // A 32-bit x86 image's PE32 optional header: a 32-bit image base after
    // BaseOfData, 32-bit stack and heap sizes, 16 bytes shorter.
    let pe32 = opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    let pe_off = encoded.pe_offset as usize;
    let opt = pe_off + 24;
    let directories = if pe32 { 96 } else { 112 };
    write_dos(file, inputs.dos_stub, opts.gnu_ld, pe_off);
    put32(file, 0x3C, encoded.pe_offset);
    write_coff(file, pe_off, opts, pe32, encoded.section_count);
    write_sizes(file, opt, opts.gnu_ld, encoded);
    write_base(file, opt, opts.image.base, pe32, base_of_data(inputs, pe32, &encoded.content.sections))?;
    write_options(file, opt, opts);
    write_memory(file, opt, opts.image, pe32)?;
    write_directories(file, opt + directories, encoded);
    write_sections(file, opt + directories + 128, inputs.output_sections, &encoded.content.sections);
    Ok(())
}

/// BFD names .data specifically; LLD leaves this PE32 field zero.
fn base_of_data(inputs: &HeaderInputs<'_>, pe32: bool, sections: &[EncodedSection]) -> u32 {
    if !pe32 || !inputs.options.gnu_ld {
        return 0;
    }
    let outsecs = inputs.output_sections;
    sections.iter().find(|encoded| outsecs[encoded.output_index.index()].name == b".data").map_or(0, |data| data.rva)
}

/// The DOS program before the PE header, without the header's offset.
fn write_dos(file: &mut [u8], dos_stub: Option<&[u8]>, gnu_ld: bool, pe_off: usize) {
    if let Some(stub) = dos_stub {
        // As link.exe and lld-link do, whatever e_lfanew the stub holds.
        file[..stub.len()].copy_from_slice(stub);
        file[stub.len()..pe_off].fill(0);
        return;
    }
    file[0] = b'M';
    file[1] = b'Z';
    // As lld-link: the DOS program's size (last-page bytes and pages),
    // its 4-paragraph header and relocation table offset, so DOS loads
    // the stub's code at CS:0 rather than running the header.
    let stub: &[u8] = if gnu_ld { &DOS_STUB } else { &LLD_DOS_STUB };
    if gnu_ld {
        // bfd's fixed fields (peXXigen.c): 0x90 bytes in the last of 3
        // pages, the largest extra allocation, and SP 0xb8.
        put16(file, 2, 0x90);
        put16(file, 4, 3);
        put16(file, 0x0c, 0xffff);
        put16(file, 0x10, 0xb8);
    } else {
        let dos_size = 64 + stub.len();
        put16(file, 2, (dos_size % 512) as u16);
        put16(file, 4, dos_size.div_ceil(512) as u16);
    }
    put16(file, 8, 4);
    put16(file, 0x18, 64);
    file[64..64 + stub.len()].copy_from_slice(stub);
}

/// The signature and the COFF file header, up to the optional header.
fn write_coff(file: &mut [u8], pe_off: usize, opts: &HeaderOptions<'_>, pe32: bool, section_count: u16) {
    let image = opts.image;
    file[pe_off..pe_off + 4].copy_from_slice(b"PE\0\0");
    // An ARM64EC image is an x64 image to the loader, as lld-link writes it.
    let arm64ec = image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC;
    put16(file, pe_off + 4, if arm64ec { 0x8664 } else { image.machine });
    put16(file, pe_off + 6, section_count);
    put32(file, pe_off + 8, opts.timestamp); // TimeDateStamp
    put32(file, pe_off + 12, 0); // PointerToSymbolTable
    put32(file, pe_off + 16, 0); // NumberOfSymbols
    put16(file, pe_off + 20, if pe32 { 224 } else { 240 }); // SizeOfOptionalHeader
    // Characteristics: EXECUTABLE_IMAGE, optional LARGE_ADDRESS_AWARE, plus DLL.
    let mut characteristics = 0x0002 | u16::from(image.fixed) | image.file_characteristics;
    if image.large_address_aware {
        characteristics |= 0x0020;
    }
    if image.dll {
        characteristics |= 0x2000; // IMAGE_FILE_DLL
    }
    if pe32 {
        characteristics |= 0x0100; // IMAGE_FILE_32BIT_MACHINE
    }
    put16(file, pe_off + 22, characteristics);
}

/// The optional header's fields that depend on the layout.
fn write_sizes(file: &mut [u8], opt: usize, gnu_ld: bool, encoded: &Encoded) {
    file[opt + 2] = if gnu_ld { 2 } else { 14 }; // MajorLinkerVersion
    file[opt + 3] = if gnu_ld { 44 } else { 0 }; // MinorLinkerVersion
    put32(file, opt + 4, encoded.content.size_code);
    put32(file, opt + 8, encoded.content.size_init);
    put32(file, opt + 12, encoded.content.size_uninit);
    put32(file, opt + 16, encoded.entry_rva);
    put32(file, opt + 20, encoded.content.base_of_code);
    put32(file, opt + 52, 0); // Win32VersionValue
    put32(file, opt + 56, encoded.image_end); // SizeOfImage
    put32(file, opt + 60, encoded.headers_size); // SizeOfHeaders
    put32(file, opt + 64, 0); // CheckSum
}

/// The optional header's magic and image base (PE32+, or PE32).
fn write_base(file: &mut [u8], opt: usize, base: u64, pe32: bool, base_of_data: u32) -> DiagnosticResult<()> {
    if pe32 {
        let base = u32::try_from(base).map_err(|_| invariant("a 32-bit image's base exceeds u32"))?;
        put16(file, opt, 0x10b);
        put32(file, opt + 24, base_of_data);
        put32(file, opt + 28, base);
    } else {
        put16(file, opt, 0x20b);
        put64(file, opt + 24, base);
    }
    Ok(())
}

/// The optional header's fields that the options alone decide.
fn write_options(file: &mut [u8], opt: usize, opts: &HeaderOptions<'_>) {
    let image = opts.image;
    put32(file, opt + 32, opts.section_alignment);
    put32(file, opt + 36, image.file_alignment);
    put16(file, opt + 40, image.os_version.0);
    put16(file, opt + 42, image.os_version.1);
    put16(file, opt + 44, image.version.0);
    put16(file, opt + 46, image.version.1);
    put16(file, opt + 48, image.subsystem_version.0);
    put16(file, opt + 50, image.subsystem_version.1);
    put16(file, opt + 68, image.subsystem);
    // DllCharacteristics: HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT, and
    // whatever else the options asked for.
    put16(
        file,
        opt + 70,
        image.dll_characteristics
            | if opts.no_seh { 0x0400 } else { 0 }
            | if image.high_entropy_va { 0x0020 } else { 0 }
            | if image.dynamic_base { 0x0040 } else { 0 }
            | if image.nx_compat { 0x0100 } else { 0 }
            | if opts.guard_cf { 0x4000 } else { 0 },
    );
}

/// The optional header's stack and heap sizes.
fn write_memory(
    file: &mut [u8],
    opt: usize,
    image: &bald_pe_write_plan::ImageOptions,
    pe32: bool,
) -> DiagnosticResult<()> {
    if pe32 {
        put32(file, opt + 72, narrow(image.stack_reserve)?);
        put32(file, opt + 76, narrow(image.stack_commit)?);
        put32(file, opt + 80, narrow(image.heap_reserve)?);
        put32(file, opt + 84, narrow(image.heap_commit)?);
    } else {
        put64(file, opt + 72, image.stack_reserve);
        put64(file, opt + 80, image.stack_commit);
        put64(file, opt + 88, image.heap_reserve);
        put64(file, opt + 96, image.heap_commit);
    }
    Ok(())
}

fn narrow(value: u64) -> DiagnosticResult<u32> {
    u32::try_from(value).map_err(|_| invariant("a 32-bit image's stack or heap size exceeds u32"))
}

/// The end of the optional header, whose 16 data directories start at `dd`.
/// Absent optional directories leave their existing bytes untouched.
fn write_directories(file: &mut [u8], dd: usize, encoded: &Encoded) {
    put32(file, dd - 8, 0); // LoaderFlags
    put32(file, dd - 4, 16); // NumberOfRvaAndSizes
    if encoded.reloc[1] > 0 {
        put_directory(file, dd + 5 * 8, encoded.reloc);
    }
    if encoded.import[1] > 0 {
        put_directory(file, dd + 8, encoded.import);
        put_directory(file, dd + 12 * 8, encoded.iat);
    }
    if encoded.exception[1] > 0 {
        put_directory(file, dd + 3 * 8, encoded.exception);
    }
    if encoded.export[1] > 0 {
        put_directory(file, dd, encoded.export);
    }
    if encoded.tls[1] > 0 {
        put_directory(file, dd + 9 * 8, encoded.tls);
    }
    if encoded.debug[1] > 0 {
        put_directory(file, dd + 6 * 8, encoded.debug);
    }
    put_directory(file, dd + 2 * 8, encoded.resource);
    put_directory(file, dd + 10 * 8, encoded.load_config);
    put_directory(file, dd + 13 * 8, encoded.delay);
}

fn put_directory(file: &mut [u8], at: usize, [rva, size]: [u32; 2]) {
    put32(file, at, rva);
    put32(file, at + 4, size);
}

/// The section headers, from `at` on.
fn write_sections(file: &mut [u8], at: usize, outsecs: &[OutSec], sections: &[EncodedSection]) {
    let mut sh = at;
    for encoded in sections {
        let os = &outsecs[encoded.output_index.index()];
        let mut nm = [0u8; 8];
        let n = os.name.len().min(8);
        nm[..n].copy_from_slice(&os.name[..n]);
        file[sh..sh + 8].copy_from_slice(&nm);
        put32(file, sh + 8, encoded.virtual_size); // VirtualSize
        put32(file, sh + 12, encoded.rva); // VirtualAddress
        put32(file, sh + 16, encoded.raw_size); // SizeOfRawData
        put32(file, sh + 20, encoded.file_offset); // PointerToRawData
        put32(file, sh + 24, 0); // PointerToRelocations
        put32(file, sh + 28, 0); // PointerToLinenumbers
        put16(file, sh + 32, 0);
        put16(file, sh + 34, 0);
        put32(file, sh + 36, section_flags(os)); // Characteristics
        sh += 40;
    }
}

#[cfg(test)]
/// The PE header's offset in an image: after the DOS program, Bald's own
/// or `/STUB`'s padded to 8 bytes, as lld-link places it.
fn pe_offset(dos_stub: Option<&[u8]>) -> usize {
    pe_offset_for(dos_stub, false)
}

pub fn pe_offset_for(dos_stub: Option<&[u8]>, gnu_ld: bool) -> usize {
    dos_stub
        .map_or(64 + if gnu_ld { DOS_STUB.len() } else { LLD_DOS_STUB.len() }, |stub| stub.len().next_multiple_of(8))
}

/// The PE header's offset `file` records (`e_lfanew`).
fn recorded_pe_offset(file: &[u8]) -> usize {
    u32::from_le_bytes(file[0x3c..0x40].try_into().unwrap()) as usize
}

pub fn header_options(opts: &bald_pe_write_plan::PeOptions, no_seh: bool) -> HeaderOptions<'_> {
    HeaderOptions {
        image: &opts.image,
        section_alignment: opts.image.section_alignment,
        gnu_ld: opts.gnu_ld,
        timestamp: opts.timestamp,
        guard_cf: opts.guard_cf,
        no_seh,
    }
}

/// `/Brepro`: replace the COFF header's timestamp, and each debug directory
/// entry's (`debug_entries`: file offsets of 28-byte entries), with a hash
/// of the image, as lld-link does.
pub fn write_reproducible_timestamp(file: &mut [u8], debug_entries: &[usize]) {
    let stamp = twox_hash::XxHash3_128::oneshot(file) as u32;
    let stamp = stamp.to_le_bytes();
    let pe = recorded_pe_offset(file);
    file[pe + 8..pe + 12].copy_from_slice(&stamp);
    for &entry in debug_entries {
        if let Some(field) = file.get_mut(entry + 4..entry + 8) {
            field.copy_from_slice(&stamp);
        }
    }
}

pub fn dependent_load_warning(size: Option<u32>, pe32: bool) -> Option<bald_pe_warning::Warning> {
    use bald_pe_warning::LoadConfig;
    match size {
        None => Some(LoadConfig::MissingLoadConfig.into()),
        Some(size) if size < if pe32 { 0x38 } else { 0x50 } => Some(LoadConfig::NoDependentLoadFlags.into()),
        Some(_) => None,
    }
}

/// `/DEPENDENTLOADFLAG`: set the load configuration's DependentLoadFlags
/// (offset 0x4E, or 0x36 in a 32-bit image's), given the structure's file
/// offset. Returns lld-link's warning when there is nothing to set it in.
pub fn write_dependent_load_flags(
    file: &mut [u8],
    load_config: Option<usize>,
    flags: std::num::NonZeroU16,
    pe32: bool,
) -> Option<bald_pe_warning::Warning> {
    let Some(at) = load_config else {
        return dependent_load_warning(None, pe32);
    };
    let size = file.get(at..at + 4).map_or(0, |size| u32::from_le_bytes(size.try_into().unwrap()));
    let offset = if pe32 { 0x36 } else { 0x4e };
    match file.get_mut(at + offset..at + offset + 2) {
        Some(field) if size as usize >= offset + 2 => {
            field.copy_from_slice(&flags.get().to_le_bytes());
            None
        }
        _ => dependent_load_warning(Some(0), pe32),
    }
}

/// `/RELEASE`: the optional header's CheckSum, by the PE format's algorithm
/// (a folded 16-bit one's-complement sum of the image, plus its length).
/// Call it last: it covers every other byte.
pub fn write_checksum(par: &bald_par::Par, file: &mut [u8]) {
    let at = recorded_pe_offset(file) + 4 + 20 + 64;
    file[at..at + 4].fill(0);
    // Modulo 65535 every 16-bit lane has the same weight, so the image sums
    // as 32-bit words into 64-bit lanes, which vectorize and split into
    // chunks summed in parallel (2.5 ms serially for a 38 MB image). A u64
    // holds 2^32 such words: no image reaches 16 GiB.
    use rayon::prelude::*;
    let (words, tail) = file.as_chunks::<4>();
    let lanes = |words: &[[u8; 4]]| words.iter().map(|word| u64::from(u32::from_le_bytes(*word))).sum::<u64>();
    let mut sum = u128::from(if words.len() >= 1 << 18 {
        par.chunks(words, 1 << 16).map(lanes).sum::<u64>()
    } else {
        lanes(words)
    });
    let (halves, tail) = tail.as_chunks::<2>();
    for half in halves {
        sum += u128::from(u16::from_le_bytes(*half));
    }
    if let [byte] = tail {
        sum += u128::from(*byte);
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    let checksum = (sum as u32).wrapping_add(file.len() as u32);
    Le::put_at::<u32>(file, at, checksum);
}

/// Map accumulated content/permission bits to a PE section's Characteristics.
/// The permissions are the inputs' (or /SECTION's) as they stand, as in
/// lld-link: adding any here would undo a /SECTION that removed them.
fn section_flags(os: &OutSec) -> u32 {
    section_characteristics(os.chars) | (os.chars & 0x00f00000)
}

/// Canonical PE header flags for accumulated contribution content/permissions.
pub fn section_characteristics(chars: u32) -> u32 {
    // MEM_* perms. Bit 24 is IMAGE_SCN_LNK_NRELOC_OVFL, an object's
    // extended-relocation marker: in an image header it would make readers
    // take a relocation count from offset 0 (lld-link masks it too).
    let mut f = chars & 0xFE00_0000;
    let code = chars & IMAGE_SCN_CNT_CODE;
    f |= code;
    if chars & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0 {
        f |= IMAGE_SCN_CNT_UNINITIALIZED_DATA;
    }
    if chars & IMAGE_SCN_CNT_INITIALIZED_DATA != 0 {
        f |= IMAGE_SCN_CNT_INITIALIZED_DATA;
    }
    f
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_readonly_contents_need_no_data_type_bit() {
        assert_eq!(section_characteristics(0x40000000), 0x40000000);
        assert_eq!(section_characteristics(0x60000020), 0x60000020);
        assert_eq!(section_characteristics(0xc0000040), 0xc0000040);
    }

    use bald_pe_write_plan::PeOptions;

    fn inputs<'a>(
        options: &'a PeOptions,
        output_sections: &'a [OutSec],
        section_order: &'a [OutputSectionId],
    ) -> HeaderInputs<'a> {
        HeaderInputs {
            dos_stub: None,
            options: header_options(options, false),
            output_sections,
            section_order,
            statement_only: &[],
            text_section: output_sections
                .iter()
                .position(|section| section.name == b".text")
                .map(OutputSectionId::from_usize_unchecked),
            entry_rva: 0x1000,
            image_end: 0x2000,
            headers_size: 0x200,
            reloc_rva: 0,
            reloc_size: 0,
            import_dirs: [0; 4],
            exception_dir: [0; 2],
            export_dir: [0; 2],
            tls_dir: [0; 2],
            debug_dir: [0; 2],
            delay_dir: [0; 2],
            load_config_dir: [0; 2],
            resource_dir: [0; 2],
        }
    }

    #[test]
    fn checksum_matches_the_pe_algorithm() {
        let mut file = vec![0u8; 0x201];
        write_headers(&mut file, &inputs(&PeOptions::default(), &[], &[])).unwrap();
        file[0x200] = 0x7f;
        bald_test_support_par::par(|par| write_checksum(par, &mut file));
        let at = pe_offset(None) + 88;
        let stored = Le::get_at::<u32>(&file, at);
        // Recompute independently, with the CheckSum field zeroed.
        let mut copy = file.clone();
        copy[at..at + 4].fill(0);
        let mut sum = 0u32;
        for chunk in copy.chunks(2) {
            sum += u32::from(chunk[0]) | chunk.get(1).map_or(0, |&b| u32::from(b) << 8);
            sum = (sum & 0xffff) + (sum >> 16);
        }
        assert_eq!(stored, sum + copy.len() as u32);
        // Re-running over the stored checksum gives the same value.
        bald_test_support_par::par(|par| write_checksum(par, &mut file));
        assert_eq!(Le::get_at::<u32>(&file, at), stored);
    }

    #[test]
    fn flat_mapped_bss_header_retains_its_rva_pointer_without_raw_bytes() {
        let sections = [OutSec {
            number: None,
            name: b".bss".to_vec(),
            chars: IMAGE_SCN_CNT_UNINITIALIZED_DATA,
            align: 4,
            size: 1024,
            rva: 0x600,
            file_off: 0x600,
            has_raw: false,
            initialized_size: None,
        }];
        for (alignment, pointer) in [(0x200, 0x600u32), (0x1000, 0)] {
            let mut options = PeOptions::default();
            options.image.section_alignment = alignment;
            options.image.file_alignment = 0x200;
            let mut file = vec![0u8; 0x200];
            write_headers(&mut file, &inputs(&options, &sections, &[OutputSectionId::default()])).unwrap();
            let section_header = recorded_pe_offset(&file) + 24 + 240;
            assert_eq!(Le::get_at::<u32>(&file, section_header + 16), 0);
            assert_eq!(Le::get_at::<u32>(&file, section_header + 20), pointer);
        }
    }

    #[test]
    fn writes_a_minimal_header() {
        let options = PeOptions::default();
        let mut file = vec![0u8; 0x200];
        write_headers(&mut file, &inputs(&options, &[], &[])).unwrap();
        assert_eq!(&file[..2], b"MZ");
        let pe = recorded_pe_offset(&file);
        assert_eq!(&file[pe..pe + 4], b"PE\0\0");
    }

    #[test]
    fn range_errors_do_not_partially_write_the_header() {
        let options = PeOptions::default();
        let mut file = vec![0xa5; 0x200];
        let before = file.clone();
        let mut header = inputs(&options, &[], &[]);
        header.entry_rva = u64::from(u32::MAX) + 1;
        let error = write_headers(&mut file, &header).unwrap_err();
        assert!(error.to_string().contains("entry RVA"), "{error}");
        assert_eq!(file, before);
    }

    #[test]
    fn rejects_unencodable_section_counts() {
        let options = PeOptions::default();
        let order = vec![OutputSectionId::default(); usize::from(u16::MAX) + 1];
        let error = write_headers(&mut [], &inputs(&options, &[], &order)).unwrap_err();
        assert!(error.to_string().contains("section count"), "{error}");
    }

    #[test]
    fn rejects_unencodable_section_and_aggregate_sizes() {
        let options = PeOptions::default();
        let oversized = [OutSec {
            number: None,
            name: b".text".to_vec(),
            chars: IMAGE_SCN_CNT_CODE,
            align: 1,
            size: u64::from(u32::MAX) + 1,
            rva: 0x1000,
            file_off: 0x200,
            has_raw: true,
            initialized_size: None,
        }];
        let error = write_headers(&mut vec![0u8; 0x200], &inputs(&options, &oversized, &[OutputSectionId::default()]))
            .unwrap_err();
        assert!(error.to_string().contains("section virtual size"), "{error}");

        let sections: Vec<OutSec> = (0..2)
            .map(|_| OutSec {
                number: None,
                name: b".text".to_vec(),
                chars: IMAGE_SCN_CNT_CODE,
                align: 1,
                size: 0x8000_0000,
                rva: 0x1000,
                file_off: 0x200,
                has_raw: true,
                initialized_size: None,
            })
            .collect();
        let error = write_headers(
            &mut vec![0u8; 0x200],
            &inputs(
                // GNU aggregates all code outputs. LLD has one canonical
                // text output, so duplicate names are not multiple textSec's.
                &PeOptions { gnu_ld: true, ..options },
                &sections,
                &[OutputSectionId::from_usize_unchecked(0), OutputSectionId::from_usize_unchecked(1)],
            ),
        )
        .unwrap_err();
        assert!(error.to_string().contains("code size"), "{error}");
    }

    #[test]
    fn rejects_short_output_and_oversized_directories() {
        let options = PeOptions::default();
        let error = write_headers(&mut [], &inputs(&options, &[], &[])).unwrap_err();
        assert!(error.to_string().contains("headers require"), "{error}");

        let mut file = vec![0u8; 0x200];
        let mut header = inputs(&options, &[], &[]);
        header.debug_dir = [u64::from(u32::MAX) + 1, 28];
        let error = write_headers(&mut file, &header).unwrap_err();
        assert!(error.to_string().contains("debug directory RVA"), "{error}");
    }
}
