//! Independent checks for x86-64 executables and ordered objects and regular GNU archives.
//! See the package README for the exact input contract.
#![forbid(unsafe_code)]

mod binding;
mod fields;
mod gc;
use bald_validate_placement::{
    Location,
    ordinary::{Layout, family},
};

use bald_validate_elf::{Elf, ReadError, mapping, parse, properties};
use binding::Bindings;
use std::collections::BTreeMap;
use std::fmt;

/// These facts come from the invocation, never from the image.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub stripped: bool,
    /// Collect unreachable input sections from the entry and explicit retain roots.
    pub gc_sections: bool,
    /// The link uses the ordinary x86-64 incremental text reservation policy.
    pub reserved: bool,
    /// Unstripped incremental code and data with independent placement evidence.
    pub replaced: bool,
    /// Require ET_DYN and check the specified dynamic pointer representation.
    pub pie: Option<bald_validate_pie::Mode>,
    pub text: Option<u64>,
    pub data: Option<u64>,
}

/// Nonempty input contributions, checked relocation fields and contributed bytes
/// (including zero fill, excluding padding). Returned only after complete coverage.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    pub sections: usize,
    pub fields: usize,
    pub bytes: u64,
    /// Live unwind descriptions, checked separately from ordinary contributions.
    pub frames: usize,
    /// Relative rebases required by the PIE's input fields.
    pub dynamic_fields: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

impl Error {
    fn context(self, context: &str) -> Self {
        match self {
            Self::Unsupported(s) => Self::Unsupported(format!("{context}: {s}")),
            Self::Contradiction(s) => Self::Contradiction(format!("{context}: {s}")),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(s) => write!(f, "unsupported: {s}"),
            Self::Contradiction(s) => write!(f, "contradiction: {s}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<bald_validate_placement::Error> for Error {
    fn from(error: bald_validate_placement::Error) -> Self {
        match error {
            bald_validate_placement::Error::Unsupported(s) => Self::Unsupported(s),
            bald_validate_placement::Error::Contradiction(s) => Self::Contradiction(s),
        }
    }
}

fn inventory(objects: &[Elf<'_>], options: &Options, dead: &gc::Discarded) -> Result<(Layout, Coverage), Error> {
    let mut layout = Layout::default();
    let mut expected = Coverage::default();
    for (file, obj) in objects.iter().enumerate() {
        if obj.kind != 1 || obj.sections.is_empty() || !obj.segments.is_empty() {
            return Err(Error::Unsupported("expected a direct ET_REL input".into()));
        }
        for (idx, s) in obj.sections.iter().enumerate() {
            if s.kind == 4 && obj.sections[s.info].name != b".eh_frame" && !dead.contains(&(file, s.info)) {
                // Count advertised records independently from decoded rows.
                expected.fields += s.data.len() / 24;
            }
            if s.flags & 2 == 0 {
                if matches!(s.kind, 0 | 2 | 3 | 4) || matches!(s.name, b".note.GNU-stack" | b".comment") && s.kind == 1
                {
                    continue;
                }
                return Err(Error::Unsupported(format!("metadata section {idx}")));
            }
            if matches!(s.name, b".eh_frame" | b".note.gnu.property") {
                continue; // Checked separately below.
            }
            let discarded = dead.contains(&(file, idx));
            if !bald_validate_merge::is_merge(s) {
                layout.add((file, idx), s, discarded, options.gc_sections, options.reserved)?;
            }
            if !discarded && s.size != 0 {
                expected.sections += 1;
                expected.bytes = expected
                    .bytes
                    .checked_add(s.size)
                    .ok_or_else(|| Error::Unsupported("input byte count overflow".into()))?;
            }
        }
    }
    Ok((layout, expected))
}

type Locations = BTreeMap<(usize, usize), Location>;

fn archive_error(error: bald_validate_archive::Error) -> Error {
    match error {
        bald_validate_archive::Error::Unsupported(s) => Error::Unsupported(s),
        bald_validate_archive::Error::Contradiction(s) => Error::Contradiction(s),
    }
}

/// Validate a link with frozen arguments, resolved search order and per-operand options.
pub fn validate_invocation(cmd: &bald_validate_invocation::Invocation, image: &[u8]) -> Result<Coverage, Error> {
    use bald_validate_archive::{Input, Mode, select_with};
    use bald_validate_invocation::Driver;
    if !cmd.unchecked.is_empty() {
        return Err(Error::Unsupported(format!("unchecked output options {:?}", cmd.unchecked)));
    }
    if cmd.shared || cmd.build_id || !cmd.no_incremental || cmd.entry.as_deref().is_some_and(|s| s != "_start") {
        return Err(Error::Unsupported("expected a nonincremental executable with _start and no build ID".into()));
    }
    let mode = match cmd.driver {
        Driver::Gnu => Mode::BaldGnu,
        Driver::Lld => Mode::BaldLld,
    };
    let files: Vec<_> = cmd
        .inputs
        .iter()
        .map(|arg| Input {
            bytes: &arg.bytes,
            thin: &arg.thin,
            group: arg.group,
            whole_archive: arg.state.whole_archive,
        })
        .collect();
    let selected = select_with(mode, &files, cmd.entry.as_deref().map(str::as_bytes)).map_err(archive_error)?;
    let options = Options {
        stripped: cmd.stripped,
        gc_sections: cmd.gc_sections,
        pie: cmd.pie.then_some(if cmd.relr { bald_validate_pie::Mode::Relr } else { bald_validate_pie::Mode::Rela }),
        ..Options::default()
    };
    let coverage = validate(&options, &selected, image)?;
    if cmd.pie
        && let Some(hashes) = cmd.hash_style
    {
        use bald_validate_invocation::HashStyle;
        let elf = bald_validate_elf::parse_pie(image).map_err(|e| Error::Contradiction(e.to_string()))?;
        for (name, required) in
            [(b".hash".as_slice(), hashes != HashStyle::Gnu), (b".gnu.hash", hashes != HashStyle::Sysv)]
        {
            if elf.sections.iter().any(|s| s.name == name) != required {
                return Err(Error::Contradiction("PIE hash tables disagree with invocation".into()));
            }
        }
    }
    Ok(coverage)
}

/// Verify an image for the specified invocation. The input order includes repeated files.
pub fn validate(options: &Options, inputs: &[&[u8]], image: &[u8]) -> Result<Coverage, Error> {
    check(options, inputs, image, None).map(|(c, _)| c)
}

/// Each older image must pass in order before any of its bytes can be
/// evidence for an inactive range. No caller-supplied "verified" flag.
pub fn validate_history<'a>(
    options: &Options,
    history: impl IntoIterator<Item = (&'a [u8], Vec<&'a [u8]>)>,
    inputs: &[&[u8]],
    image: &[u8],
) -> Result<Coverage, Error> {
    if !options.replaced {
        return Err(Error::Unsupported("prior images require re-placement".into()));
    }
    let mut previous = None;
    for (stage, (bytes, objects)) in history.into_iter().enumerate() {
        let (_, verified) = check(options, &objects, bytes, previous.as_ref())
            .map_err(|e| e.context(&format!("history stage {stage}")))?;
        previous = Some(verified);
    }
    check(options, inputs, image, previous.as_ref()).map(|(c, _)| c)
}

fn check<'a>(
    options: &Options,
    inputs: &[&[u8]],
    image: &'a [u8],
    previous: Option<&Elf<'_>>,
) -> Result<(Coverage, Elf<'a>), Error> {
    if options.pie.is_some()
        && (options.replaced || options.reserved || options.text.is_some() || options.data.is_some())
    {
        return Err(Error::Unsupported("PIE with incremental or fixed layout".into()));
    }
    if options.replaced && (options.reserved || options.stripped) {
        return Err(Error::Unsupported("re-placement needs unstripped output and no fixed slots".into()));
    }
    let selected;
    let inputs = if inputs.iter().any(|b| b.starts_with(b"!<arch>\n")) {
        selected = bald_validate_archive::select(inputs).map_err(archive_error)?;
        &selected[..]
    } else {
        inputs
    };
    let mut objects = Vec::new();
    let mut bindings = Bindings::default();
    for (file, bytes) in inputs.iter().enumerate() {
        let obj = parse(bytes).map_err(|s| Error::Unsupported(format!("input {file}: {s}")))?;
        bindings.add(file, &obj).map_err(|e| e.context(&format!("input {file}")))?;
        objects.push(obj);
    }
    bindings.complete(options.gc_sections)?;
    let dead = if options.gc_sections { gc::discarded(&objects, &bindings)? } else { gc::Discarded::new() };
    let (layout, expected) = inventory(&objects, options, &dead)?;
    let output_error = |error| match error {
        ReadError::Unsupported(reason) => Error::Unsupported(reason),
        ReadError::Malformed(reason) => Error::Contradiction(reason),
    };
    let out =
        if options.pie.is_some() { bald_validate_elf::parse_pie(image) } else { parse(image) }.map_err(output_error)?;
    if !out.relas.is_empty() {
        return Err(Error::Unsupported("retained output relocation records".into()));
    }
    if options.pie.is_some() {
        mapping::check_pie(&out).map_err(output_error)?;
    } else {
        mapping::check(&out, options.text, options.data, options.replaced.then_some(image)).map_err(output_error)?;
    }
    properties::check(&objects, &out).map_err(output_error)?;
    let plain = layout.rodata_size();
    let pool =
        bald_validate_merge::check(&objects, &out, &dead, plain, options.gc_sections).map_err(|error| match error {
            bald_validate_merge::Error::Unsupported(s) => Error::Unsupported(s),
            bald_validate_merge::Error::Contradiction(s) => Error::Contradiction(s),
        })?;
    let pooled = (pool.sections > 0).then_some(pool.output_size);
    let locations = if options.replaced {
        let merged: Vec<_> = out
            .sections
            .iter()
            .enumerate()
            .filter(|(_, s)| pooled.is_some() && s.name == b".rodata" && s.flags & 2 != 0)
            .map(|(i, _)| (i, plain, pool.output_size))
            .collect();
        bald_validate_placement::locate_with_history(&objects, &out, layout.live(), &merged, previous)?
    } else {
        layout.locate(&objects, &out, options.gc_sections, pooled, |name| {
            options.pie.is_some() && bald_validate_pie::generated(name)
        })?
    };
    bindings.check_symbols(&objects, &locations, &out, options.stripped, &dead)?;
    let mut coverage = Coverage { sections: pool.sections, bytes: pool.bytes, ..Coverage::default() };
    for (file, obj) in objects.iter().enumerate() {
        let mut tables = BTreeMap::<usize, Vec<_>>::new();
        for rela in &obj.relas {
            if obj.sections[rela.section].name != b".eh_frame" && !dead.contains(&(file, rela.section)) {
                tables.entry(rela.section).or_default().push(*rela);
            }
        }
        for (idx, s) in obj.sections.iter().enumerate() {
            if s.flags & 2 == 0
                || s.size == 0
                || matches!(s.name, b".eh_frame" | b".note.gnu.property")
                || bald_validate_merge::is_merge(s)
                || dead.contains(&(file, idx))
            {
                continue;
            }
            let loc = locations.get(&(file, idx)).ok_or_else(|| Error::Contradiction("missing placement".into()))?;
            if s.kind != 8 {
                let dest = out.sections[loc.output];
                let at = (loc.address - dest.addr) as usize;
                let actual = dest
                    .data
                    .get(at..)
                    .and_then(|tail| tail.get(..s.data.len()))
                    .ok_or_else(|| Error::Contradiction("truncated output contribution".into()))?;
                let mut relas = tables.remove(&idx).unwrap_or_default();
                relas.sort_by_key(|r| r.offset);
                coverage.fields += fields::check(s.data, actual, loc.address, &relas, |r| {
                    pool.resolve(file, r).map_or_else(|| bindings.address(&objects, &locations, file, r.symbol), Ok)
                })
                .map_err(|e| e.context(&format!("input {file}, section {idx}")))?;
            }
            coverage.sections += 1;
            coverage.bytes =
                coverage.bytes.checked_add(s.size).ok_or_else(|| Error::Contradiction("size overflow".into()))?;
        }
        if !tables.is_empty() {
            return Err(Error::Unsupported(format!("input {file}: relocation outside initialized contributions")));
        }
    }
    if expected != coverage {
        return Err(Error::Contradiction(format!("incomplete scan, expected {:?}, checked {coverage:?}", expected)));
    }
    coverage.frames = bald_validate_frames::check(
        &objects,
        &out,
        |file, section| locations.get(&(file, section)).map(|loc| loc.address),
        options.replaced,
    )
    .map_err(|error| match error {
        bald_validate_frames::Error::Unsupported(s) => Error::Unsupported(s),
        bald_validate_frames::Error::Contradiction(s) => Error::Contradiction(s),
    })?;
    if let Some(mode) = options.pie {
        coverage.dynamic_fields = bald_validate_pie::check(
            &objects,
            &out,
            |file, section| locations.get(&(file, section)).map(|loc| loc.address),
            |file, r| {
                if let Some(target) = pool.resolve(file, r) {
                    return Some(target);
                }
                let row = r.symbol;
                bindings.target(file, row, objects[file].symbols[row]).ok().flatten()?;
                bindings.address(&objects, &locations, file, row).ok()
            },
            mode,
        )
        .map_err(output_error)?;
    }
    Ok((coverage, out))
}
