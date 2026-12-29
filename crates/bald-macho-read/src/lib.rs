use anyhow::{Context, Result, bail};
pub mod hints;
pub mod pairs;
pub mod relocations;

use bald_macho_types::{LoadCommand, MACH_HEADER_SIZE, MH_MAGIC, MH_MAGIC_64, MachHeader64};

/// Header size in bytes for a header's magic: 32-bit images drop the
/// reserved word.
pub fn header_size(magic: u32) -> usize {
    if magic == MH_MAGIC { MACH_HEADER_SIZE } else { 32 }
}

/// A zippered object can name both macOS and Mac Catalyst. Check every
/// version command rather than treating the last one as its only platform.
pub fn supports_platform(data: &[u8], expected: u32) -> Result<bool> {
    let header = read_header(data)?;
    let simulator = header.cputype == bald_macho_types::CPU_TYPE_X86_64;
    let family = |platform| match platform {
        7 => 2,
        8 => 3,
        9 => 4,
        other => other,
    };
    for (_, command, bytes) in command_iter(data, &header)? {
        let found = match command.cmd {
            bald_macho_types::LC_BUILD_VERSION => read_at::<u32>(bytes, 8, "platform")?,
            0x24 => 1,
            0x25 => 2,
            0x2f => 3,
            0x30 => 4,
            _ => continue,
        };
        if found == expected || (simulator && family(found) == family(expected)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `error` from reading `name`, which it names once.
#[cold]
pub fn error_in(name: &str, error: anyhow::Error) -> anyhow::Error {
    if error.to_string().starts_with(name) { error } else { error.context(name.to_owned()) }
}

/// The SDK version of an image's version command, if it has one.
pub fn sdk_version(data: &[u8]) -> Option<u32> {
    let header = read_header(data).ok()?;
    (command_iter(data, &header).ok()?).find_map(|(_, command, bytes)| match command.cmd {
        bald_macho_types::LC_BUILD_VERSION => read_at::<u32>(bytes, 16, "SDK version").ok(),
        0x24 | 0x25 | 0x2f | 0x30 => read_at::<u32>(bytes, 12, "SDK version").ok(),
        _ => None,
    })
}

/// A platform's name in a diagnostic.
pub fn platform_name(platform: u32) -> String {
    let name = match platform {
        1 => "macOS",
        2 => "iOS",
        3 => "tvOS",
        4 => "watchOS",
        5 => "bridgeOS",
        6 => "Mac Catalyst",
        7 => "iOS Simulator",
        8 => "tvOS Simulator",
        9 => "watchOS Simulator",
        10 => "DriverKit",
        11 => "xrOS",
        12 => "xrOS Simulator",
        _ => return format!("platform {platform}"),
    };
    name.to_owned()
}

/// Refuse a command table with a command that is too short or not all there.
/// `commands` are the header and the commands.
fn check_commands(commands: &[u8], header: &MachHeader64) -> Result<()> {
    let mut offset = header_size(header.magic);
    for _ in 0..header.ncmds {
        let command: LoadCommand = read_at(commands, offset, "load command")?;
        let size = command.cmdsize as usize;
        let align = if header.magic == MH_MAGIC { 4 } else { 8 };
        if size < 8 || !size.is_multiple_of(align) {
            bail!("bad Mach-O load command size {size}");
        }
        offset = array_bounds::<1>(commands, offset, size, "load command")?;
    }
    Ok(())
}

/// Iterate a command table, retaining each command's file offset. The table
/// is checked as a whole before any command's payload is read.
pub fn command_iter<'a>(data: &'a [u8], header: &MachHeader64) -> Result<Commands<'a>> {
    let offset = header_size(header.magic);
    let end = array_bounds::<1>(data, offset, header.sizeofcmds as usize, "load commands")?;
    let commands = &data[..end];
    check_commands(commands, header)?;
    Ok(Commands { commands, offset, remaining: header.ncmds })
}

/// The commands from `offset` on, in a table that `check_commands` accepts.
pub struct Commands<'a> {
    commands: &'a [u8],
    offset: usize,
    remaining: u32,
}

impl<'a> Iterator for Commands<'a> {
    type Item = (usize, LoadCommand, &'a [u8]);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let start = self.offset;
        // check_commands has seen the complete table, including this header.
        let command: LoadCommand = bytemuck::pod_read_unaligned(&self.commands[start..start + 8]);
        self.remaining -= 1;
        self.offset = start + command.cmdsize as usize;
        Some((start, command, &self.commands[start..self.offset]))
    }
}

/// The minimum OS version an object's version command names for
/// `platform`, read from its load commands alone.
pub fn minimum_os(data: &[u8], platform: u32) -> Option<u32> {
    os_versions(data)?.find_map(|(found, minimum)| (found == platform).then_some(minimum))
}

/// Every platform `data` names, with its oldest system.
pub fn os_versions(data: &[u8]) -> Option<impl Iterator<Item = (u32, u32)> + '_> {
    let header = read_header(data).ok()?;
    Some(command_iter(data, &header).ok()?.filter_map(|(_, command, bytes)| {
        let (platform, at) = match command.cmd {
            bald_macho_types::LC_BUILD_VERSION => (read_at::<u32>(bytes, 8, "platform").ok()?, 12),
            // LC_VERSION_MIN_*, one for each platform.
            0x24 => (1, 8),
            0x25 => (2, 8),
            0x2f => (3, 8),
            0x30 => (4, 8),
            _ => return None,
        };
        Some((platform, read_at::<u32>(bytes, at, "minimum version").ok()?))
    }))
}

/// Whether `object` needs a newer system than an image that targets
/// `targets`, which a full link warns about.
pub fn needs_newer_os(object: &[u8], targets: &[(u32, u32)]) -> bool {
    os_versions(object).is_some_and(|mut versions| {
        versions.any(|(platform, minimum)| targets.iter().any(|target| target.0 == platform && minimum > target.1))
    })
}

/// The offset of the 16 `LC_UUID` bytes in `image`. Walks the commands
/// rather than trusting a computed position: the command set varies with
/// output kind, chained-vs-classic fixups and dylib count, and a stale
/// offset would silently stamp the UUID over something else.
pub fn uuid_field(image: &[u8]) -> Option<usize> {
    let header = read_header(image).ok()?;
    let (at, _, command) =
        command_iter(image, &header).ok()?.find(|(_, command, _)| command.cmd == bald_macho_types::LC_UUID)?;
    (command.len() >= 24).then_some(at + 8)
}

/// Read either Mach-O header width into a common representation.
pub fn read_header(data: &[u8]) -> Result<MachHeader64> {
    if !is_macho_32(data) {
        return read_at(data, 0, "Mach-O header");
    }
    let h: bald_macho_types::MachHeader = read_at(data, 0, "Mach-O header")?;
    Ok(MachHeader64 {
        magic: h.magic,
        cputype: h.cputype,
        cpusubtype: h.cpusubtype,
        filetype: h.filetype,
        ncmds: h.ncmds,
        sizeofcmds: h.sizeofcmds,
        flags: h.flags,
        reserved: 0,
    })
}

/// Read a fixed-size Pod struct at `off`, bounds-checked. A malformed object
/// can point any load-command field anywhere, so every structured read from the
/// file goes through here rather than a raw `data[off..off+N]` slice (which
/// would panic on out-of-range input instead of erroring).
pub fn read_at<T: bytemuck::Pod>(data: &[u8], off: usize, what: &str) -> Result<T> {
    bald_binary_read::pod(data, off).with_context(|| format!("{what}: read past end of Mach-O object"))
}

/// Validate that `count` records of `size` bytes starting at `off` fit in the
/// file, returning the exclusive end offset. Guards both out-of-range reads and
/// the `Vec::with_capacity` that would otherwise abort on a huge count.
pub fn array_bounds<const SIZE: usize>(data: &[u8], off: usize, count: usize, what: &str) -> Result<usize> {
    bald_binary_read::array_end(data, off, count, SIZE)
        .with_context(|| format!("{what}: array out of range in Mach-O object"))
}

pub fn validate_string_table(name: &str, table: &[u8], what: &str) -> Result<()> {
    // n_strx == 0 means the empty name, so byte zero need not be NUL (Homebrew
    // libz3 puts padding there). The final NUL is required so every in-range
    // nonzero index has a bounded terminator.
    if table.last() != Some(&0) {
        bail!("{name}: {what} must end with a NUL byte");
    }
    Ok(())
}

/// The arguments of an `LC_LINKER_OPTION` command: a count, then that many
/// NUL-terminated strings, padded.
pub fn linker_option(name: &str, command: &[u8]) -> Result<Vec<String>> {
    let count = read_at::<u32>(command, 8, "LC_LINKER_OPTION count")? as usize;
    if count > 64 {
        bail!("{name}: LC_LINKER_OPTION contains too many arguments ({count})");
    }
    let mut rest = command.get(12..).unwrap_or_default();
    let mut args = Vec::with_capacity(count.min(16));
    for _ in 0..count {
        if rest.is_empty() {
            bail!("{name}: truncated LC_LINKER_OPTION arguments");
        }
        let end = rest.iter().position(|&byte| byte == 0);
        let end = end.with_context(|| format!("{name}: unterminated LC_LINKER_OPTION argument"))?;
        let arg = std::str::from_utf8(&rest[..end]);
        args.push(arg.with_context(|| format!("{name}: LC_LINKER_OPTION argument is not UTF-8"))?.to_owned());
        rest = &rest[end + 1..];
    }
    Ok(args)
}

pub fn is_macho(data: &[u8]) -> bool {
    matches!(bald_binary_read::read_u32_le(data, 0), Some(MH_MAGIC | MH_MAGIC_64))
}

/// Whether `data` starts with a 32-bit Mach-O header.
pub fn is_macho_32(data: &[u8]) -> bool {
    bald_binary_read::read_u32_le(data, 0) == Some(MH_MAGIC)
}

/// The Mach-O filetype of a byte slice (0 if not a Mach-O).
pub fn filetype(data: &[u8]) -> u32 {
    if !is_macho(data) || data.len() < 16 {
        return 0;
    }
    // Unaligned: a universal file's slice may start at any offset.
    bald_binary_read::read_u32_le(data, 12).unwrap_or(0)
}

/// Decode a segment's section table, widening 32-bit addresses and sizes.
pub fn section_headers(
    command: &[u8],
    is32: bool,
) -> Result<impl Iterator<Item = Result<bald_macho_types::Section64>> + '_> {
    use bald_macho_types::{Section, Section64, SegmentCommand, SegmentCommand64};
    let (start, stride, count) = if is32 {
        let segment: SegmentCommand = read_at(command, 0, "LC_SEGMENT")?;
        (56, 68, segment.nsects as usize)
    } else {
        let segment: SegmentCommand64 = read_at(command, 0, "LC_SEGMENT_64")?;
        (72, 80, segment.nsects as usize)
    };
    let bytes = count.checked_mul(stride).context("section headers overflow")?;
    array_bounds::<1>(command, start, bytes, "section headers")?;
    Ok((0..count).map(move |i| {
        let off = start + i * stride;
        if !is32 {
            return read_at(command, off, "Mach-O section header");
        }
        let s: Section = read_at(command, off, "Mach-O section header")?;
        Ok(Section64 {
            sectname: s.sectname,
            segname: s.segname,
            addr: u64::from(s.addr),
            size: u64::from(s.size),
            offset: s.offset,
            align: s.align,
            reloff: s.reloff,
            nreloc: s.nreloc,
            flags: s.flags,
            reserved1: s.reserved1,
            reserved2: s.reserved2,
            reserved3: 0,
        })
    }))
}

/// Bounds-check the whole table before the caller reserves space for it.
pub fn symbols<'a>(
    data: &'a [u8],
    start: usize,
    count: usize,
    is32: bool,
    what: &str,
) -> Result<impl Iterator<Item = Result<bald_macho_types::Nlist64>> + 'a> {
    if is32 {
        array_bounds::<12>(data, start, count, what)?;
    } else {
        array_bounds::<16>(data, start, count, what)?;
    }
    Ok((0..count).map(move |i| {
        if is32 {
            Ok(bald_macho_types::Nlist64::from(&read_at::<bald_macho_types::Nlist>(data, start + i * 12, "symbol")?))
        } else {
            read_at(data, start + i * 16, "symbol")
        }
    }))
}
