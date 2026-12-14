//! Independent checks for x86-64 executables and ordered objects and regular GNU archives.
//! See the package README for the exact input contract.
#![forbid(unsafe_code)]

use bald_validate_bindings::{Bindings, debug, gc};
use bald_validate_capture::Replay;
use bald_validate_elf::{Elf, ReadError, parse, properties};
use bald_validate_got::fields;
use bald_validate_input::{hosted, plugin};
use bald_validate_invocation::Invocation;
use bald_validate_mapping as mapping;
use bald_validate_placement::{Location, forward::Forwarders, ordinary::Layout};
use bald_validate_slots as retired;
use bald_validate_startup::ifunc;
use std::{collections::BTreeMap, fmt};

pub type Options<'a> = bald_validate_evidence::Options<'a>;
pub type Coverage = bald_validate_evidence::Coverage;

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

macro_rules! convert_error {
    ($($module:ident),+) => { $(
        impl From<$module::Error> for Error {
            fn from(error: $module::Error) -> Self {
                match error {
                    $module::Error::Unsupported(s) => Self::Unsupported(s),
                    $module::Error::Contradiction(s) => Self::Contradiction(s),
                }
            }
        }
    )+ };
}

convert_error!(bald_validate_got, bald_validate_bindings, bald_validate_frames, bald_validate_placement);
convert_error!(bald_validate_merge, bald_validate_relocatable, bald_validate_archive);

fn inventory(
    objects: &[Elf<'_>],
    options: &Options,
    dead: &gc::Discarded,
    common: u64,
    prior: &bald_validate_placement::ordinary::Prior,
    metadata: Option<(usize, usize)>,
) -> Result<(Layout, Coverage), Error> {
    let policy = bald_validate_input::Policy {
        metadata,
        gc: options.gc_sections,
        fold: options.icf.is_some(),
        reserved: options.reserved,
        driver: options.driver,
        replaced: options.replaced,
        header: options.eh_frame_hdr,
    };
    let (layout, c) = bald_validate_input::inventory(objects, policy, dead, common, prior)?;
    Ok((layout, Coverage { sections: c.sections, bytes: c.bytes, fields: c.fields, ..Coverage::default() }))
}

fn output_error(error: ReadError) -> Error {
    match error {
        ReadError::Unsupported(reason) => Error::Unsupported(reason),
        ReadError::Malformed(reason) => Error::Contradiction(reason),
    }
}

/// Validate a link with frozen arguments, resolved search order and per-operand options.
pub fn validate_invocation(cmd: &Invocation, image: &[u8]) -> Result<Coverage, Error> {
    command(cmd, image, None)
}

/// Verified initial state and at most one generation of read-only copies.
pub struct HostedHistory(retired::Baseline);

impl HostedHistory {
    pub fn start(initial: &Replay) -> Result<Self, Error> {
        Self::start_with_coverage(initial).map(|(state, _)| state)
    }

    pub fn start_with_coverage(initial: &Replay) -> Result<(Self, Coverage), Error> {
        let mut saved = None;
        let pass = retired::Pass::Start(&initial.invocation, &mut saved);
        let coverage =
            command(&initial.invocation, &initial.image, Some(pass)).map_err(|e| e.context("initial link"))?;
        saved
            .map(|state| (Self(state), coverage))
            .ok_or_else(|| Error::Unsupported("expected initial hosted incremental GNU link".into()))
    }

    /// Retain the new copy evidence only if the entire link passes.
    pub fn validate(&mut self, edit: &Replay) -> Result<Coverage, Error> {
        if !self.0.accepts(&edit.invocation) {
            return Err(Error::Unsupported("expected compatible hosted incremental GNU links".into()));
        }
        self.0.advance(&edit.invocation, |step| command(&edit.invocation, &edit.image, Some(retired::Pass::Edit(step))))
    }
}

pub fn validate_after(initial: impl std::borrow::Borrow<Replay>, edit: &Replay) -> Result<Coverage, Error> {
    let mut history = HostedHistory::start(initial.borrow())?;
    drop(initial);
    history.validate(edit)
}

fn command(cmd: &Invocation, image: &[u8], initial: Option<retired::Pass<'_>>) -> Result<Coverage, Error> {
    cmd.check_options().map_err(Error::Unsupported)?;
    if cmd.relocatable {
        let c = bald_validate_relocatable::validate_invocation(cmd, image)?;
        return Ok(c.into());
    }
    // Static mapping already excludes dynamic binding (-z now) and checks
    // PT_GNU_RELRO against every protected section. -O1 still has to satisfy
    // all byte, relocation and string merge obligations.
    let keep_unique: Vec<_> = cmd.keep_unique.iter().map(String::as_bytes).collect();
    let options = Options::command(cmd, &keep_unique);
    if cmd.uses_dsos() {
        let mode = options.pie.unwrap_or(bald_validate_pie::Mode::Rela);
        let options = Options { pie: None, ..options };
        return hosted::with_client(cmd, |objects, request, owners| {
            let request = Some((request, cmd.pie || cmd.shared, mode));
            let context = Some((cmd, initial.map(|pass| (pass, owners))));
            check(&options, objects, image, None, request, context).map(|(c, ..)| c)
        })
        .map_err(output_error)?;
    }
    if (cmd.shared || cmd.pie) && cmd.interpreter.is_some() {
        return Err(Error::Unsupported("dynamic interpreter without a provider".into()));
    }
    if cmd.shared && (cmd.no_incremental || cmd.incremental) && cmd.entry.is_none() {
        let request = hosted::library_request(cmd).map_err(output_error)?;
        let inputs = bald_validate_invocation::select_with_origins(cmd)?.objects;
        if cmd.symbols.no_undefined {
            cmd.symbols.check_defined(&bald_validate_input::objects(&inputs)?).map_err(output_error)?;
        }
        return validate_library_with_binding(&options, &inputs, image, request, hosted::binding(cmd)).map(|(c, _)| c);
    }
    hosted::executable(cmd, image).map_err(output_error)?;
    let selected = bald_validate_invocation::select_static(cmd)?;
    cmd.placement
        .check(image, &selected, cmd.driver == bald_validate_invocation::Driver::Gnu, cmd.pie)
        .map_err(output_error)?;
    check(&options, &selected, image, None, None, Some((cmd, None))).map(|(c, ..)| c)
}

/// Verify an image for the specified invocation. The input order includes repeated files.
pub fn validate(options: &Options, inputs: &[&[u8]], image: &[u8]) -> Result<Coverage, Error> {
    check(options, inputs, image, None, None, None).map(|(c, ..)| c)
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
    let previous = check_prior(options, history, None)?;
    check(options, inputs, image, previous.as_ref(), None, None).map(|(c, ..)| c)
}

/// Streaming raw history. The only surviving bytes are the last verified
/// image. No caller-provided image can become a baseline without validation.
pub struct RawHistory<'a>(Options<'a>, Option<(Vec<u8>, Forwarders)>);

impl<'a> RawHistory<'a> {
    pub fn new(options: Options<'a>) -> Self {
        Self(options, None)
    }

    /// Verify the named placement witness and stripped image together.
    /// Only a successful pair can advance the named history.
    pub fn validate_stripped(&mut self, inputs: &[&[u8]], named: Vec<u8>, stripped: &[u8]) -> Result<Coverage, Error> {
        mapping::stripped_pair(&named, stripped).map_err(output_error)?;
        let mut c = self.validate(inputs, named)?;
        c.checks.stripped_copy = true;
        Ok(c)
    }

    pub fn validate(&mut self, inputs: &[&[u8]], image: Vec<u8>) -> Result<Coverage, Error> {
        if !self.0.replaced {
            return Err(Error::Unsupported("prior images require re-placement".into()));
        }
        let (bytes, prior) = match self.1.take() {
            Some((bytes, forwarding)) => (bytes, Some(forwarding)),
            None => (Vec::new(), None),
        };
        let previous = prior
            .map(|forwarding| parse(&bytes).map(|elf| Prior { elf, bytes: &bytes, forwarding }))
            .transpose()
            .map_err(output_error)?;
        match check(&self.0, inputs, &image, previous.as_ref(), None, None) {
            Ok((coverage, verified, _)) => {
                let forwarding = verified.forwarding;
                self.1 = Some((image, forwarding));
                Ok(coverage)
            }
            Err(error) => {
                self.1 = previous.map(|p| p.forwarding).map(|f| (bytes, f));
                Err(error)
            }
        }
    }
}

struct Prior<'a> {
    elf: Elf<'a>,
    bytes: &'a [u8],
    forwarding: Forwarders,
}
type ClientRequest<'a> = (bald_validate_client::Request<'a>, bool, bald_validate_pie::Mode);

fn check_prior<'h>(
    options: &Options,
    history: impl IntoIterator<Item = (&'h [u8], Vec<&'h [u8]>)>,
    request: Option<ClientRequest<'_>>,
) -> Result<Option<Prior<'h>>, Error> {
    let mut previous = None;
    for (stage, (bytes, objects)) in history.into_iter().enumerate() {
        if !options.replaced || request.is_some() && objects.iter().any(|b| b.starts_with(b"!<arch>\n")) {
            return Err(Error::Unsupported("client history requires re-placement and direct objects".into()));
        }
        let (_, verified, _) = check(options, &objects, bytes, previous.as_ref(), request, None)
            .map_err(|why| why.context(&format!("history stage {stage}")))?;
        previous = Some(verified);
    }
    Ok(previous)
}

/// Verify an uncollected PIE client against an ordered set of checked providers.
pub fn validate_client<'a>(
    inputs: &[&[u8]],
    image: &'a [u8],
    request: bald_validate_client::Request<'_>,
    stripped: bool,
) -> Result<(Coverage, bald_validate_client::Client<'a>), Error> {
    validate_client_with_layout(inputs, image, request, &Options { stripped, ..Options::default() })
}

/// Verify a fixed-address ET_EXEC client with a dynamic loader.
pub fn validate_client_fixed<'a>(
    inputs: &[&[u8]],
    image: &'a [u8],
    request: bald_validate_client::Request<'_>,
    stripped: bool,
) -> Result<(Coverage, bald_validate_client::Client<'a>), Error> {
    if inputs.iter().any(|b| b.starts_with(b"!<arch>\n")) {
        return Err(Error::Unsupported("client requires direct objects".into()));
    }
    let opts = Options { stripped, driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
    let (coverage, _, client) =
        check(&opts, inputs, image, None, Some((request, false, bald_validate_pie::Mode::Rela)), None)?;
    Ok((coverage, client.ok_or_else(|| Error::Contradiction("missing client verdict".into()))?))
}

/// Require a PIE. Use `reserved` for incremental slots and
/// `pie: Some(Mode::Relr)` for packing. The default format is RELA.
pub fn validate_client_with_layout<'a>(
    inputs: &[&[u8]],
    image: &'a [u8],
    request: bald_validate_client::Request<'_>,
    options: &Options<'_>,
) -> Result<(Coverage, bald_validate_client::Client<'a>), Error> {
    validate_client_history([], inputs, image, request, options)
}

/// Older stages share the current ordered providers and options. Validate
/// them in order before using retired data or unwind search rows.
pub fn validate_client_history<'a, 'h>(
    history: impl IntoIterator<Item = (&'h [u8], Vec<&'h [u8]>)>,
    inputs: &[&[u8]],
    image: &'a [u8],
    request: bald_validate_client::Request<'_>,
    options: &Options<'_>,
) -> Result<(Coverage, bald_validate_client::Client<'a>), Error> {
    if inputs.iter().any(|b| b.starts_with(b"!<arch>\n")) {
        return Err(Error::Unsupported("client requires direct objects".into()));
    }
    if options.emit_relocs
        || options.text.is_some()
        || options.data.is_some()
        || options.gc_sections && !(options.replaced || options.reserved)
        || options.eh_frame_hdr
    {
        return Err(Error::Unsupported("unsupported direct client layout".into()));
    }
    let mode = options.pie.unwrap_or(bald_validate_pie::Mode::Rela);
    let opts = Options { pie: None, ..*options };
    let request = Some((request, true, mode));
    let previous = check_prior(&opts, history, request)?;
    let (coverage, _, client) = check(&opts, inputs, image, previous.as_ref(), request, None)?;
    Ok((coverage, client.ok_or_else(|| Error::Contradiction("missing client verdict".into()))?))
}

type Verdict<'a> = (Coverage, Prior<'a>, Option<bald_validate_client::Client<'a>>);

fn check<'a>(
    options: &Options,
    inputs: &[&[u8]],
    image: &'a [u8],
    previous: Option<&Prior<'_>>,
    request: Option<ClientRequest<'_>>,
    commands: Option<(&Invocation, Option<retired::Selected<'_>>)>,
) -> Result<Verdict<'a>, Error> {
    let (invocation, step) = commands.map(|(c, i)| (Some(c), i)).unwrap_or_default();
    let shared = invocation.is_some_and(|c| c.shared);
    let fixed = matches!(request, Some((_, false, _)));
    let dynamic = options.pie.is_some() || request.is_some();
    if options.icf.is_none() && !options.keep_unique.is_empty() {
        return Err(Error::Unsupported("--keep-unique requires explicit ICF mode".into()));
    }
    if options.icf.is_some() && request.is_some() {
        return Err(Error::Unsupported("folding requires a standalone image".into()));
    }
    if options.pie.is_some() && (options.replaced || options.text.is_some() || options.data.is_some()) {
        return Err(Error::Unsupported("PIE with re-placement or fixed bases".into()));
    }
    if options.replaced && (options.reserved || options.stripped) {
        return Err(Error::Unsupported("re-placement needs unstripped output and no fixed slots".into()));
    }
    let selected = inputs
        .iter()
        .any(|b| b.starts_with(b"!<arch>\n"))
        .then(|| bald_validate_archive::select(inputs))
        .transpose()?;
    let inputs = selected.as_deref().unwrap_or(inputs);
    let mut objects = bald_validate_input::objects(inputs)?;
    if let Some(cmd) = invocation {
        cmd.symbols.redirect(&mut objects).map_err(output_error)?;
        cmd.symbols.check_defined(&objects).map_err(output_error)?;
    }
    let mut bindings = Bindings::default();
    let plugin = plugin::read(invocation, &objects).map_err(output_error)?;
    bindings.metadata = plugin.as_ref().map(|p| p.id);
    let excluded_debug = debug::exclude(&mut objects)?;
    let gnu = options.driver == Some(bald_validate_invocation::Driver::Gnu);
    let groups = bald_validate_groups::select_for(&objects, gnu).map_err(|e| Error::Unsupported(e.to_string()))?;
    for (file, obj) in objects.iter().enumerate() {
        bindings.add(file, obj, &groups.discarded).map_err(|e| Error::from(e).context(&format!("input {file}")))?;
    }
    bindings.resolve(options.gc_sections || request.is_some(), shared)?;
    if let Some(p) = &plugin {
        bindings.localize_except(p.names)?;
    }
    let mut exports = if let Some((req, _, _)) = request
        && options.driver.is_some()
    {
        plugin::exports(invocation, plugin.as_ref(), &objects, &mut bindings, req).map_err(output_error)?
    } else {
        Default::default()
    };
    let forced = invocation
        .filter(|_| request.is_none())
        .map(|c| c.symbols.live_roots(&objects, bindings.winners()))
        .transpose()
        .map_err(output_error)?
        .unwrap_or_default();
    let dead = if options.gc_sections {
        gc::discarded(&objects, &bindings, &groups, fields::width, request.is_some(), exports.roots().chain(forced))?
    } else {
        groups.discarded.clone()
    };

    let out = if fixed {
        bald_validate_elf::parse_dynamic_exec(image)
    } else if options.pie.is_some() && options.emit_relocs {
        bald_validate_relocatable::parse_retained_pie(image)
    } else if dynamic {
        bald_validate_elf::parse_pie(image)
    } else {
        parse(image)
    }
    .map_err(output_error)?;
    if let Some(cmd) = invocation {
        hosted::check_output(cmd, &out).map_err(output_error)?;
    }
    let plain = gnu && request.is_some() && !shared && !options.reserved && !options.gc_sections;
    let tail = plain && bindings.has_common();
    if bindings.has_special_definitions(request.is_some(), tail, options.pie.is_some() && !options.reserved)
        && (dynamic || options.reserved || options.replaced || options.emit_relocs)
    {
        return Err(Error::Unsupported("absolute, COMMON or IFUNC definition in unsupported layout".into()));
    }
    let common = if tail { 0 } else { bindings.common_end(&objects, &dead, &out, options.gc_sections, 0)? };
    let step = match step {
        Some((pass, owners)) => pass.prepare(&out, image, inputs, owners, &dead).map_err(output_error)?,
        None => None,
    };
    let initial = step.as_ref().map(|s| s.initial);
    let mut old = retired::inputs(step, inputs, &objects, &dead).map_err(output_error)?;
    let (layout, expected) = inventory(&objects, options, &dead, common, &old.prior, bindings.metadata)?;
    if options.emit_relocs && (request.is_some() || options.reserved || options.replaced || options.stripped && !gnu) {
        return Err(Error::Unsupported("retained records need a full standalone link and GNU mode if stripped".into()));
    }
    if !options.emit_relocs && !out.relas.is_empty() {
        return Err(Error::Unsupported("retained output relocation records".into()));
    }
    let table_requested = options.replaced || options.eh_frame_hdr;
    if !table_requested && options.driver.is_some() && out.segments.iter().any(|p| p.kind == 0x6474_e550) {
        return Err(Error::Contradiction("unexpected PT_GNU_EH_FRAME without --eh-frame-hdr".into()));
    }
    if options.pie.is_some() && table_requested && options.reserved {
        return Err(Error::Unsupported("reserved PIE unwind search table".into()));
    }
    let has_frame = out.sections.iter().any(|s| s.name == b".eh_frame" && s.size != 0);
    let clone_table = objects.iter().any(|obj| obj.sections.iter().any(|s| s.name == b".tm_clone_table"));
    let mut tls_spare = None;
    let moved =
        dynamic && options.reserved && options.driver.is_some() && options.eh_frame_hdr && mapping::hosted_spares(&out);
    let predecessor = previous.map(|p| (&p.elf, p.bytes));
    if dynamic && options.reserved && options.driver.is_some() && options.eh_frame_hdr {
        let tables = initial.and_then(|i| i.tables.as_ref());
        tls_spare =
            mapping::check_incremental_client(&out, image, clone_table, shared, tables).map_err(output_error)?;
    } else if dynamic && (options.reserved || options.replaced) {
        mapping::check_reserved_pie(&out, image, options.replaced, predecessor).map_err(output_error)?;
    } else if shared {
        mapping::check_hosted_shared(&out, table_requested && has_frame, clone_table.then_some(image))
            .map_err(output_error)?;
    } else if request.is_some() && options.driver.is_some() {
        mapping::check_client(&out, !fixed, table_requested && has_frame, clone_table.then_some(image))
            .map_err(output_error)?;
    } else if dynamic {
        mapping::check_dynamic(&out, false, table_requested && has_frame).map_err(output_error)?;
    } else if invocation.is_some_and(|c| c.placement.scripted()) {
        mapping::check_script(&out).map_err(output_error)?;
    } else {
        mapping::check_static(
            &out,
            options.text,
            options.data,
            options.replaced.then_some(image),
            options.replaced || options.eh_frame_hdr && has_frame,
            clone_table,
            predecessor,
        )
        .map_err(output_error)?;
    }
    let mut checks = bald_validate_evidence::Checks { collection: options.gc_sections, ..Default::default() };
    options.build_id.check(&out, image).map_err(output_error)?;
    checks.build_id = true;
    properties::check_with_driver(&objects, &out, options.driver == Some(bald_validate_invocation::Driver::Lld))
        .map_err(output_error)?;
    bald_validate_startup::stack_policy(&objects, &out, options.driver, options.execstack, options.emit_relocs)
        .map_err(output_error)?;
    checks.protections = true;
    let mut layout =
        layout.aligned_for_edits(&objects, &out, &old.grown, &old.prior, &mut old.released, plugin.is_some())?;
    let plain = layout.rodata_size();
    retired::check(initial, &out, moved, plain).map_err(output_error)?;
    let mut pool = bald_validate_merge::check_pool(&objects, &out, &dead, plain, options.gc_sections, &old.atoms)?;
    let pooled = (pool.output_size > plain).then_some(pool.output_size);
    let lld = options.driver == Some(bald_validate_invocation::Driver::Lld);
    let pie_tls = options.pie.is_some() && out.segments.iter().any(|s| s.kind == 7);
    let mut forwarding = Forwarders::default();
    let mut shared_common = None;
    let code = if let Some(mode) = options.icf {
        let shape = bald_validate_icf::Layout::new(options.reserved, options.replaced, options.stripped);
        bald_validate_icf::locate(&objects, &out, &bindings, &dead, mode, options.keep_unique, shape)
            .map_err(output_error)?
    } else {
        Default::default()
    };
    let mut locations = if options.replaced {
        let merged: Vec<_> = out
            .sections
            .iter()
            .enumerate()
            .filter(|(_, s)| pooled.is_some() && s.name == b".rodata" && s.flags & 2 != 0)
            .map(|(i, _)| (i, plain, pool.output_size))
            .collect();
        let (locations, stubs) = bald_validate_placement::locate_accounted(
            &objects,
            &out,
            layout.live().chain(code.representatives()),
            &merged,
            previous.map(|p| (&p.elf, &p.forwarding)),
            lld,
            |name| {
                pool.owns_separate(name)
                    || bald_validate_startup::array_output(name)
                    || bald_validate_tls::generated(name)
                    || request.is_some() && bald_validate_client::generated(name)
            },
        )?;
        code.check_placements(&locations).map_err(output_error)?;
        forwarding = stubs;
        locations
    } else {
        if request.is_some() {
            for s in bald_validate_client::shared_storage(&out).map_err(output_error)? {
                if tail && s.name == b".bss" {
                    let align = bindings.common_align();
                    let prefix = s
                        .prefix
                        .checked_next_multiple_of(align)
                        .ok_or_else(|| Error::Contradiction("COMMON block alignment overflow".into()))?;
                    let size = layout.bss_size();
                    let start = layout.share(&objects, s.name, prefix, s.total)?;
                    let end = bindings.common_end(&objects, &dead, &out, false, start + size)?;
                    shared_common = Some((start, end, align));
                } else {
                    layout.share(&objects, s.name, s.prefix, s.total)?;
                }
            }
            if tail && shared_common.is_none() {
                let end = bindings.common_end(&objects, &dead, &out, false, layout.bss_size())?;
                layout.share(&objects, b".bss", 0, end)?;
            }
        }
        layout.locate(&objects, &out, options.gc_sections, pooled, |name| {
            moved && name.starts_with(b".bald.")
                || pool.owns_separate(name)
                || options.icf.is_some() && name == b".text"
                || bald_validate_tls::generated(name)
                || (!dynamic || pie_tls) && bald_validate_got::generated(name)
                || request.is_some() && bald_validate_client::generated(name)
                || bald_validate_startup::generated(name)
                || !dynamic && ifunc::generated(name)
                || options.pie.is_some() && bald_validate_pie::generated(name)
        })?
    };
    let mut handoff = if moved {
        if let (true, Some(spare)) = (shared, tls_spare) {
            old.protected(&objects, &out, &mut locations, spare).map_err(output_error)?;
        }
        bald_validate_replacement::update(&objects, &out, &dead, &mut locations, &mut pool, &mut old)
            .map_err(output_error)?
    } else {
        Default::default()
    };
    if moved {
        forwarding = std::mem::take(&mut handoff.forwarding);
        exports.forward(forwarding.entries()).map_err(output_error)?;
    }
    bindings.pooled = std::mem::take(&mut pool.symbols);
    locations.extend(code.locations);
    let tls = bald_validate_tls::locate(&objects, &out, &dead, &mut locations).map_err(output_error)?;
    checks.tls = true;
    if pie_tls {
        bald_validate_pie::tls_anchors(&out, options.reserved, options.stripped).map_err(output_error)?;
    }
    let mut startup = bald_validate_startup::locate(&objects, &out, &groups.discarded).map_err(output_error)?;
    startup.extend(
        bald_validate_input::registry::locate(&objects, &out, &dead, |id| locations.get(&id).map(|p| p.address))
            .map_err(output_error)?,
    );
    startup.extend(
        bald_validate_startup::crt::locate(&objects, &out, options.driver, &dead, moved).map_err(output_error)?,
    );
    startup.extend(bald_validate_frames::registration_start(&objects, &out, |file, section| {
        locations.get(&(file, section)).map(|loc| loc.address)
    })?);
    if options.replaced && startup.iter().any(|(_, i, _)| !bald_validate_startup::is_array(&out.sections[*i])) {
        return Err(Error::Unsupported("re-placed startup contributions".into()));
    }
    if let Some(p) = plugin {
        startup.push(p.placement(&out).map_err(output_error)?);
    }
    for (id, output, address) in startup {
        if locations.insert(id, Location { output, address }).is_some() {
            return Err(Error::Contradiction("duplicate startup placement".into()));
        }
    }
    groups.check_output(&out, |id| locations.get(&id).map(|p| (p.output, p.address))).map_err(output_error)?;
    let mut bounds =
        bald_validate_startup::boundaries(&objects, &out, options.driver, options.stripped).map_err(output_error)?;
    bounds.extend(
        bald_validate_input::registry::bounds(&objects, &out, options.stripped, &bindings).map_err(output_error)?,
    );
    let client = request
        .map(|(req, _, mode)| {
            bald_validate_client::check(
                &objects,
                &out,
                |file, section| locations.get(&(file, section)).map(|l| l.address),
                |f, s| bindings.pooled.range((f, s, 0)..=(f, s, u64::MAX)).next().is_some(),
                req,
                bald_validate_client::Options {
                    forced: invocation.map_or(&[], |c| c.symbols.roots.as_slice()),
                    common: shared_common,
                    prior_strings: initial.map_or(&[], |i| i.strings.as_ref()),
                    tls_spare,
                    main: handoff.main,
                    stub: handoff.stub,
                    reserved: options.reserved || options.replaced,
                    lld,
                    gc: options.gc_sections,
                    mode,
                    exports,
                },
            )
        })
        .transpose()
        .map_err(output_error)?;
    checks.versions = client.is_some();
    let hosted = client.as_ref().zip(request.map(|r| r.0));
    let discard = invocation.is_some_and(|c| c.placement.discard_all);
    let symbols = (options.stripped, lld, options.emit_relocs, discard);
    bindings.check_symbols(&objects, &locations, &out, symbols, (&dead, &code.folded), hosted)?;
    let mut iplt = if dynamic { ifunc::Table::default() } else { ifunc::Table::new(&out).map_err(output_error)? };
    let mut got = if dynamic {
        client.as_ref().map_or_else(bald_validate_got::Table::client, bald_validate_client::Client::local_got)
    } else {
        bald_validate_got::Table::with_driver(&out, options.replaced || options.reserved, gnu)?
    };
    let mut coverage = Coverage { sections: pool.sections, bytes: pool.bytes, ..Coverage::default() };
    for (file, obj) in objects.iter().enumerate() {
        let mut tables = vec![Vec::new(); obj.sections.len()];
        let mut local_exec = false;
        for rela in &obj.relas {
            if obj.sections[rela.section].name != b".eh_frame" && !dead.contains(&(file, rela.section)) {
                local_exec |= bald_validate_tls::is_tpoff(rela.kind);
                tables[rela.section].push(*rela);
            }
        }
        if local_exec && obj.symbols.iter().any(|s| s.name == b"_GLOBAL_OFFSET_TABLE_") {
            got.local_exec();
        }
        for (idx, s) in obj.sections.iter().enumerate() {
            if s.flags & 2 == 0 && s.name != b".note.stapsdt" && bindings.metadata != Some((file, idx))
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
                let direct = if forwarding.needs_decode(loc.address) {
                    bald_validate_icf::direct_targets(loc.address, s.data, actual)
                } else {
                    BTreeMap::new()
                };
                let mut relas = std::mem::take(&mut tables[idx]);
                relas.sort_by_key(|r| r.offset);
                if let Some(client) = &client {
                    coverage.fields +=
                        hosted::fields(file, &mut relas, &mut got, &client.tls, |sym| client.got(file, sym).is_some());
                }
                let base = loc.address;
                let via_got =
                    |r: &bald_validate_elf::Rela| client.as_ref().is_some_and(|c| c.got(file, r.symbol).is_some());
                let explain = |r: &bald_validate_elf::Rela| {
                    let sym = obj.symbols[r.symbol];
                    let name = String::from_utf8_lossy(sym.name);
                    let section = String::from_utf8_lossy(s.name);
                    let mut context = format!(", {section} symbol {name:?}");
                    if let Ok(Some((owner, row))) = bindings.target(file, r.symbol, sym) {
                        let definition = objects[owner].symbols[row];
                        context.push_str(&format!(
                            ", definition input {owner}, symbol {row}, section {} + {:#x}",
                            definition.section, definition.value
                        ));
                    }
                    context
                };
                let pair = (s.data, actual);
                coverage.fields += fields::check_tls::<Error>(pair, base, &relas, &mut got, via_got, explain, |r| {
                    let paired = bald_validate_got::tls::paired(r.kind);
                    if let Some(client) = &client
                        && let Some(address) = hosted::field_target(client, file, r, fixed).map_err(output_error)?
                    {
                        return Ok(address);
                    }
                    let sym = obj.symbols[r.symbol];
                    let target = bindings.target(file, r.symbol, sym)?;
                    let address = || bindings.resolved_address(&objects, &locations, target);
                    if request.is_some() && !fixed && r.kind == 1 && target.is_none() {
                        return Err(Error::Unsupported("unresolved absolute client pointer".into()));
                    }
                    let is_tls = target.is_some_and(|(owner, row)| {
                        let chosen = objects[owner].symbols[row];
                        objects[owner].sections.get(chosen.section).is_some_and(bald_validate_tls::is_tls)
                    });
                    if matches!(r.kind, 20 | 21) {
                        if !is_tls || sym.kind != 6 || s.flags & 4 == 0 {
                            return Err(Error::Unsupported("expected static TLSLD code".into()));
                        }
                        return tls
                            .as_ref()
                            .ok_or_else(|| Error::Unsupported("missing TLSLD module".into()))?
                            .local_dynamic(address()?, lld, r)
                            .map_err(output_error);
                    }
                    let indirect_tls = paired || r.kind == bald_validate_got::GOTTPOFF;
                    if bald_validate_tls::is_tpoff(r.kind) || indirect_tls {
                        if indirect_tls && s.flags & 4 == 0 {
                            return Err(Error::Unsupported("expected static TLS code".into()));
                        }
                        // -4 is the RIP bias for the input GOT reference,
                        // never an addend to the thread displacement.
                        let offset =
                            if indirect_tls { bald_validate_elf::Rela { kind: 23, addend: 0, ..*r } } else { *r };
                        if !dynamic
                            && !paired
                            && target.is_none()
                            && (sym.section, sym.bind, sym.kind, sym.value, sym.size) == (0, 2, 6, 0, 0)
                        {
                            return bald_validate_tls::Module::weak_tpoff(tls.as_ref(), lld, &offset)
                                .map_err(output_error);
                        }
                        if !is_tls || sym.kind != 6 {
                            return Err(Error::Unsupported("expected a TLS winner".into()));
                        }
                        return tls
                            .as_ref()
                            .ok_or_else(|| Error::Unsupported("missing TLS module".into()))?
                            .tpoff(address()?, &offset)
                            .map_err(output_error);
                    }
                    if is_tls || sym.kind == 6 {
                        return Err(Error::Unsupported("unexpected TLS relocation".into()));
                    }
                    if bald_validate_got::is_got(r.kind)
                        && (dynamic && request.is_none()
                            || s.flags & 4 == 0
                            || target.is_none() && sym.bind != 2 && !bounds.contains_key(sym.name))
                    {
                        return Err(Error::Unsupported("GOT relocation outside static code references".into()));
                    }
                    if let Some((owner, row)) = target
                        && objects[owner].symbols[row].kind == 10
                    {
                        let resolver = address()?;
                        return iplt
                            .resolve((owner, row), resolver, loc.address, s.flags & 1 != 0, r)
                            .map_err(output_error);
                    }
                    if let Some(&v) = bounds.get(sym.name) {
                        return Ok(v);
                    }
                    pool.field(file, r, base, actual)
                        .map_or_else(|| address().map_err(Error::from), Ok)
                        .map(|canonical| handoff.route((file, idx), r, forwarding.route(&direct, r, canonical)))
                })
                .map_err(|e| e.context(&format!("input {file}, section {idx}")))?;
            }
            coverage.sections += 1;
            coverage.bytes =
                coverage.bytes.checked_add(s.size).ok_or_else(|| Error::Contradiction("size overflow".into()))?;
        }
        if tables.iter().any(|v| !v.is_empty()) {
            return Err(Error::Unsupported(format!("input {file}: relocation outside initialized contributions")));
        }
    }
    let checked = got.inventory(coverage.fields)?;
    got.finish()?;
    if expected != coverage {
        return Err(Error::Contradiction(format!("incomplete scan, expected {:?}, checked {coverage:?}", expected)));
    }
    checks.contributions = true;
    coverage.checked = checked;
    checks.folding = options.icf.is_some();
    coverage.folded = code.folded.len();
    coverage.dynamic_fields = iplt.finish().map_err(output_error)?;
    coverage.excluded_debug = excluded_debug;
    coverage.frames = bald_validate_frames::check_resolved(
        &objects,
        &out,
        |file, section| locations.get(&(file, section)).map(|loc| loc.address),
        |file, symbol| {
            bindings.address(&objects, &locations, file, symbol).map_err(|why| match why {
                bald_validate_bindings::Error::Unsupported(s) => bald_validate_frames::Error::Unsupported(s),
                bald_validate_bindings::Error::Contradiction(s) => bald_validate_frames::Error::Contradiction(s),
            })
        },
        options.replaced || moved,
        table_requested,
    )?;
    checks.unwind = true;
    coverage.checks = checks;
    if options.replaced || moved {
        for (&(file, section), loc) in &locations {
            let size = objects[file].sections[section].size;
            if size > 0 && matches!(out.sections[loc.output].name, b".bald.text" | b".bald.data" | b".bald.rodata") {
                coverage.extensions.push((loc.address, size));
            }
        }
    }
    if let Some(client) = &client {
        coverage.dynamic_fields = client.dynamic_fields();
        coverage.checks.dynamic = true;
    } else if let Some(mode) = options.pie {
        use bald_validate_pie::Target;
        coverage.dynamic_fields = bald_validate_pie::check_resolved(
            &objects,
            &out,
            |file, section| locations.get(&(file, section)).map(|loc| loc.address),
            |file, r| {
                if let Some(target) = pool.resolve(file, r) {
                    return Some(Target::Relative(target));
                }
                let row = r.symbol;
                let sym = objects[file].symbols[row];
                let Some((owner, winner)) = bindings.target(file, row, sym).ok()? else {
                    return invocation.map(|cmd| Target::Weak(lld && cmd.symbols.dynamic_weak == Some(true)));
                };
                if objects[owner].symbols[winner].section == 0xfff1 {
                    return Some(Target::Absolute);
                }
                if objects[owner].symbols[winner].kind == 6 {
                    return Some(Target::ThreadOffset);
                }
                bindings.address(&objects, &locations, file, row).ok().map(Target::Relative)
            },
            mode,
        )
        .map_err(output_error)?;
        coverage.checks.dynamic = true;
    }
    if options.emit_relocs {
        // Re-read only when the runtime pass removed debug-origin fields.
        let complete;
        let sources = if excluded_debug.fields == 0 {
            &objects
        } else {
            complete = bald_validate_input::objects(inputs)?;
            &complete
        };
        coverage.retained_fields =
            bald_validate_relocatable::retained(sources, &out, &locations, &dead, options.stripped)?;
        coverage.checks.retained = true;
    }
    Ok((coverage, Prior { elf: out, bytes: image, forwarding }, client))
}

/// Validate a self-contained provider and return the checked loader view
/// for validating its clients. Ordinary symbol tables are not used to derive exports.
pub fn validate_library<'a>(
    options: &Options,
    inputs: &[&[u8]],
    image: &'a [u8],
    request: bald_validate_dynsym::Request<'_>,
) -> Result<(Coverage, bald_validate_dynsym::Library<'a>), Error> {
    validate_library_with_binding(options, inputs, image, request, bald_validate_dynsym::Binding::Preemptible)
}

/// Check internal calls under the binding policy selected by the library link.
pub fn validate_library_with_binding<'a>(
    options: &Options,
    inputs: &[&[u8]],
    image: &'a [u8],
    request: bald_validate_dynsym::Request<'_>,
    binding: bald_validate_dynsym::Binding,
) -> Result<(Coverage, bald_validate_dynsym::Library<'a>), Error> {
    validate_library_with_dependencies(options, inputs, image, request, binding, Default::default())
}

/// Validate a shared library and its direct link-time dependencies.
pub fn validate_library_with_dependencies<'a>(
    options: &Options,
    inputs: &[&[u8]],
    image: &'a [u8],
    request: bald_validate_dynsym::Request<'_>,
    binding: bald_validate_dynsym::Binding,
    dependencies: bald_validate_dynsym::Dependencies<'_>,
) -> Result<(Coverage, bald_validate_dynsym::Library<'a>), Error> {
    bald_validate_input::library::verify(options, inputs, image, request, binding, dependencies).map_err(output_error)
}
