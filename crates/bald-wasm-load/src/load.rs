use crate::Options;
use anyhow::{Context, Result, ensure};
use bald_wasm_archive::archive::Lazy;
use bald_wasm_incr_snapshot::record::{InputFile, InputKind};
use bald_wasm_input_queue::{Parse, Queue};
use bald_wasm_inputs::inputs::{ArchivePool, PARSE_MIN_BYTES, parse_native_inputs, substantial};
use bald_wasm_object::object::Object;
use hashbrown::{HashMap, HashSet};
use std::borrow::Cow;

pub struct LoadedInputs<'ctx, 'a> {
    pub context: &'ctx bald_input_load::InputContext<'a>,
    pub opts: &'ctx Options,
    pub storage: &'a bald_input_storage::LinkStorage,
    pub environment: bald_env::WorkerConfig,
}
pub struct Loaded<'ctx, 'a> {
    pub archive_pool: Option<ArchivePool>,
    pub environment: bald_env::WorkerConfig,
    pub input_names: Vec<Cow<'ctx, str>>,
    pub lazy: Vec<Lazy<'a>>,
    /// For each lazy member, how many eager objects precede it.
    pub lazy_positions: Vec<usize>,
    /// How many eager objects and lazy members precede each bitcode input,
    /// in LTO input order.
    pub bitcode_positions: Vec<(usize, usize)>,
    pub libraries: Vec<bald_wasm_dso::dso::Library>,
    /// How many eager objects, lazy members and bitcode inputs precede each
    /// library.
    pub library_positions: Vec<(usize, usize, usize)>,
    pub lto: bald_wasm_lto::lto::Lto<'a>,
    pub objects: Vec<Object<'a>>,
    pub shared_definitions: hashbrown::HashMap<String, usize>,
    pub stubs: hashbrown::HashMap<String, Vec<String>>,
    /// Each stub library's file, symbols and their dependencies, as listed.
    pub stub_requirements: Vec<(String, String, Vec<String>)>,
    /// Every input as the link read it, for a patch snapshot.
    pub files: Vec<InputFile<'a>>,
    /// Lazy archive members that are neither Wasm nor bitcode, which
    /// wasm-ld skips with a warning.
    pub skipped_members: Vec<String>,
}

/// Warn about the archive members a link leaves out: neither Wasm nor bitcode.
pub fn warn_skipped(diagnostics: &bald_args_diagnostics::Diagnostics, members: &[String]) {
    for member in members {
        diagnostics.warn(format_args!("archive member '{member}' is neither Wasm object file nor LLVM bitcode"));
    }
}

pub fn run<'ctx, 'a>(par: &bald_par::Par, input: LoadedInputs<'ctx, 'a>) -> Result<Loaded<'ctx, 'a>> {
    let LoadedInputs { context, opts, storage, environment } = input;
    let mut queue = Queue::new();
    let mut lto = crate::lto::Lto::new();
    let mut libraries = Vec::<crate::dso::Library>::new();
    let mut library_paths = Vec::new();
    let mut positions = Positions::default();
    let mut skipped_members = Vec::new();
    // Lookup-only maps: input/library order decides winners, not iteration.
    let mut shared_definitions = HashMap::new();
    let mut stubs = HashMap::<String, Vec<String>>::new();
    let mut stub_requirements = Vec::new();
    // The symbols a stub library listed: its dependencies are the first one's.
    let mut listed = HashSet::<String>::new();
    let mut preloaded = crate::heap::preload(par, context, opts, environment);
    let mut archive_pool = None;
    let mut archive_work = 0usize;
    let mut input_names = Vec::new();
    let mut files = Vec::new();
    // Before the first bitcode file opens libLTO, the inputs after it say
    // which release libLTO must read; a link that names libLTO skips this.
    let mut noted = opts.lto_library.is_some() || opts.lto_backend.is_some();
    macro_rules! note_inputs {
        ($bytes:expr) => {
            if !noted {
                noted = true;
                lto.note_inputs([$bytes]);
                lto.note_inputs(preloaded.remaining(par, context));
            }
        };
    }
    macro_rules! parser {
        () => {
            &mut Native { par, opts, environment, pool: &mut archive_pool }
        };
    }
    // Parse queued native inputs before anything that depends on their order.
    macro_rules! flush {
        () => {
            queue.flush(parser!())
        };
    }
    macro_rules! queue_eager {
        ($name:expr, $bytes:expr) => {
            queue.object(($name, $bytes), parser!())?;
            if opts.trace || opts.verbose {
                flush!()?;
            }
        };
    }
    while let Some(input) = preloaded.next(par, context) {
        let input_index = input.index;
        let (path, whole) = input.entry;
        input_names.push(bald_input_file_name::of_path(path));
        let bytes = input.bytes.or_else(|error| {
            flush!()?;
            Err(crate::heap::unopened(error, &opts.inputs[input_index + 1..], opts.diagnostics.error_limit))
        })?;
        // Archives replace this with their members, and loose native
        // objects keep it; anything else is opaque to a patch.
        files.push(InputFile {
            path: bald_input_file_name::of_path(path).into_owned(),
            data: bytes,
            kind: InputKind::Opaque,
        });
        if bytes.starts_with(b"#STUB") {
            flush!()?;
            let mut own = HashMap::new();
            for line in std::str::from_utf8(bytes)?
                .lines()
                .skip(1)
                // LLVM trims ASCII whitespace around records, but only spaces
                // within the colon/comma-separated fields.
                .map(|line| line.trim_matches([' ', '\t', '\n', '\x0b', '\x0c', '\r']))
                .filter(|line| !line.is_empty() && !line.starts_with('#'))
            {
                // As in wasm-ld, a symbol without a colon has no dependencies.
                let (symbol, deps) = line.split_once(':').unwrap_or((line, ""));
                let symbol = symbol.trim_matches(' ').to_owned();
                // Empty leading/interior slots are mandatory dependencies;
                // an empty list or one trailing delimiter adds no slot.
                let deps: Vec<_> =
                    deps.split_terminator(',').map(|name| name.trim_matches(' ')).map(str::to_owned).collect();
                if !deps.is_empty() && !listed.contains(&symbol) {
                    let file = bald_input_file_name::of_path(path).into_owned();
                    stub_requirements.push((file, symbol.clone(), deps.clone()));
                }
                own.insert(symbol, deps);
            }
            stubs.extend(own.into_iter().filter(|(symbol, _): &(String, _)| listed.insert(symbol.clone())));
            continue;
        }
        let library = crate::dso::Library::parse(path, bytes).with_context(|| format!("reading {}", path.display()));
        if !matches!(&library, Ok(None)) {
            flush!()?;
        }
        if let Some(library) = library? {
            ensure!(
                !opts.relocatable() && !opts.static_inputs.contains(&input_index),
                "attempted static link of dynamic object {}",
                path.display()
            );
            // The output names the library by its file name (dylink.0's
            // NEEDED), so a renamed one cannot reuse the cache.
            bald_input_cache_state::veto_rename(context.cache_recorder());
            let canonical = path.canonicalize()?;
            if let Some(index) = libraries.iter().position(|old| old.name == library.name) {
                ensure!(
                    library_paths[index] == canonical,
                    "conflicting shared-library dependency name: {}",
                    library.name
                );
                continue;
            }
            library_paths.push(canonical);
            for name in library.exports.keys() {
                shared_definitions.entry(name.clone()).or_insert(libraries.len());
            }
            positions.push_library(queue.counts(), &mut libraries, library);
            continue;
        }
        let thin = bytes.starts_with(bald_ar::THIN_MAGIC);
        if thin || bytes.starts_with(bald_ar::ARCHIVE_MAGIC) {
            let imports = path.with_extension("imports");
            if imports.is_file() {
                // The stub list is found by the archive's name.
                bald_input_cache_state::veto_rename(context.cache_recorder());
                let bytes = bald_input_load::mmap_input(par, context, &imports)?;
                for name in std::str::from_utf8(bytes)?.lines().map(str::trim).filter(|s| !s.is_empty()) {
                    stubs.entry(name.to_owned()).or_default();
                }
            } else {
                bald_input_cache_state::note_miss(context.cache_recorder(), &imports);
            }
            // Tiny eager batches cannot repay another parallel join. Finish
            // them before constructing the archive pool.
            if *whole || (!queue.waiting().is_empty() && !substantial(queue.waiting())) {
                flush!()?;
            }
            // Run the shared archive parser in bald's bounded local pool, not Rayon's
            // global one. A small archive cannot repay pool startup, so preceding
            // archives count too, and thin headers defer startup until the mapped
            // members show their bytes.
            if archive_pool.is_none() {
                archive_work = archive_work.saturating_add(bytes.len());
            }
            if archive_pool.is_none() && (archive_work >= PARSE_MIN_BYTES || substantial(queue.waiting())) {
                let eager_bytes: usize = queue.waiting().iter().map(|(_, bytes)| bytes.len()).sum();
                let pool_bytes = if queue.waiting().len() > 1 && eager_bytes >= PARSE_MIN_BYTES {
                    eager_bytes
                } else {
                    archive_work
                };
                archive_pool = Some(
                    ArchivePool::with_storage(opts, environment, pool_bytes, Some(storage), 0).or_else(|error| {
                        flush!()?;
                        Err(error)
                    })?,
                );
            }
            let archive_name = storage.retain(bald_input_file_name::of_path(path).into_owned());
            #[expect(
                clippy::disallowed_methods,
                reason = "a root: the link's archive pool, built just above, starts its archive parse here"
            )]
            let members = if let Some(pool) = archive_pool.as_ref() {
                bald_par::Par::install(pool, |par| {
                    bald_input_archive::parse_archive_with_unique_names_at_path::<true>(
                        par,
                        context,
                        archive_name,
                        path,
                        bytes,
                        thin,
                    )
                })
            } else {
                bald_input_archive::parse_archive_with_unique_names_at_path::<false>(
                    par,
                    context,
                    archive_name,
                    path,
                    bytes,
                    thin,
                )
            };
            let mut members = members.or_else(|error| {
                flush!()?;
                Err(error)
            })?;
            input_names.extend(members.iter().map(|m| Cow::Borrowed(m.name)));
            if !thin && let Some(file) = files.last_mut() {
                file.kind = InputKind::Archive(members.iter().map(|m| (m.name, m.data)).collect());
            }
            members.retain(|m| !m.name.ends_with(".rmeta)") && !m.name.ends_with(".rmeta"));
            if !whole {
                members.retain(|m| {
                    // Bitcode for another target is skipped like a foreign
                    // object: wasm-ld refuses it only if it is extracted.
                    let wasm_bitcode = || {
                        let triple = bald_llvm_irsymtab::target_triple(m.data)
                            .map(<[u8]>::to_vec)
                            .or_else(|| bald_llvm_irsymtab::bitstream::module_triple(m.data).ok().flatten());
                        triple.is_none_or(|t| t.starts_with(b"wasm32") || t.starts_with(b"wasm64"))
                    };
                    let usable = m.data.starts_with(b"\0asm") || (bald_llvm_lto::is_bitcode(m.data) && wasm_bitcode());
                    if !usable && !bald_llvm_lto::is_bitcode(m.data) {
                        skipped_members.push(bald_input_archive::display_name(m.name).into_owned());
                    }
                    usable
                });
            }
            if !whole && members.iter().all(|m| !bald_llvm_lto::is_bitcode(m.data)) {
                // Consecutive native archives share one metadata scan. Rust
                // archives often have just one object, so per-archive joins
                // leave the remaining workers idle. Selection stays ordered.
                queue.archive(members.into_iter().map(|member| (member.name, member.data)).collect());
                continue;
            }
            flush!()?;
            if thin && !noted {
                lto.note_inputs(members.iter().map(|member| member.data));
            }
            note_inputs!(bytes);
            for member in members {
                if bald_llvm_lto::is_bitcode(member.data) {
                    if *whole {
                        flush!()?;
                        positions.add_bitcode(queue.counts(), &mut lto, member.name, member.data, opts)?;
                    } else {
                        let metadata = lto.metadata(member.name, member.data, opts)?;
                        let member = Lazy::bitcode(member.name, member.data, metadata)?;
                        queue.member(member, parser!())?;
                    }
                } else if *whole {
                    queue_eager!(member.name.to_owned(), member.data);
                } else {
                    let member = Lazy::read(member.name, member.data, Some(opts.memory64.unwrap_or(false)))
                        .with_context(|| bald_input_archive::display_name(member.name).into_owned())?;
                    queue.member(member, parser!())?;
                }
            }
        } else if opts.lazy_inputs.contains(&input_index) {
            if !queue.waiting().is_empty() && !substantial(queue.waiting()) {
                flush!()?;
            }
            let name = storage.retain(bald_input_file_name::of_path(path).into_owned());
            if bald_llvm_lto::is_bitcode(bytes) {
                flush!()?;
                note_inputs!(bytes);
                let metadata = lto.metadata(name, bytes, opts)?;
                queue.member(Lazy::bitcode(name, bytes, metadata)?, parser!())?;
            } else {
                if let Some(file) = files.last_mut() {
                    file.kind = InputKind::Object;
                }
                queue.archive(vec![(name, bytes)]);
            }
        } else if bald_llvm_lto::is_bitcode(bytes) {
            flush!()?;
            note_inputs!(bytes);
            positions.add_bitcode(queue.counts(), &mut lto, &bald_input_file_name::of_path(path), bytes, opts)?;
        } else {
            if let Some(file) = files.last_mut() {
                file.kind = InputKind::Object;
            }
            queue_eager!(bald_input_file_name::of_path(path).into_owned(), bytes);
        }
    }
    flush!()?;
    let (mut objects, lazy, lazy_positions) = queue.finish();
    // One large object has no input-level parsing parallelism, but its code
    // still benefits from the shared emission worker budget.
    // Price actual code bytes so a large data-only input stays on its cheap path.
    if archive_pool.is_none() && bald_pool::threads(environment, opts.threads) > 1 {
        let code_bytes: usize = objects.iter().flat_map(|object| &object.code).map(|code| code.bytes.len()).sum();
        if code_bytes as u64 >= 1024 * 1024 {
            archive_pool = Some(ArchivePool::new(opts, environment, code_bytes)?);
        }
    }
    if !shared_definitions.is_empty() {
        for (oi, object) in objects.iter_mut().enumerate() {
            for (si, symbol) in object.symbols.iter().enumerate() {
                if symbol.weak()
                    && !symbol.undefined()
                    && !symbol.local()
                    && shared_definitions.get(symbol.name).is_some_and(|&lib| oi >= positions.libraries[lib].0)
                {
                    object.shared_weak.push(si);
                }
            }
        }
    }
    Ok(Loaded {
        archive_pool,
        environment,
        input_names,
        lazy,
        lazy_positions,
        bitcode_positions: positions.bitcode,
        libraries,
        library_positions: positions.libraries,
        lto,
        objects,
        shared_definitions,
        stubs,
        stub_requirements,
        files,
        skipped_members,
    })
}

/// Parses native inputs on the link's archive pool.
struct Native<'x> {
    par: &'x bald_par::Par,
    opts: &'x Options,
    environment: bald_env::WorkerConfig,
    pool: &'x mut Option<ArchivePool>,
}
impl<'a> Parse<(String, &'a [u8]), (&'a str, &'a [u8]), Object<'a>, Lazy<'a>> for Native<'_> {
    type Error = anyhow::Error;
    fn parse(
        &mut self,
        eager: &mut Vec<(String, &'a [u8])>,
        lazy: &mut Vec<(&'a str, &'a [u8])>,
        objects: &mut Vec<Object<'a>>,
        members: &mut Vec<Lazy<'a>>,
    ) -> Result<()> {
        parse_native_inputs(self.par, eager, lazy, objects, members, self.opts, self.environment, self.pool)
    }
}

/// How many objects and members precede other inputs. A lazy bitcode
/// member only joins the bitcode sequence if it is extracted later.
#[derive(Default)]
struct Positions {
    bitcode: Vec<(usize, usize)>,
    libraries: Vec<(usize, usize, usize)>,
}
impl Positions {
    fn add_bitcode<'a>(
        &mut self,
        before: (usize, usize),
        lto: &mut crate::lto::Lto<'a>,
        name: &str,
        bytes: &'a [u8],
        opts: &Options,
    ) -> Result<()> {
        lto.add(name, bytes, opts)?;
        self.bitcode.push(before);
        Ok(())
    }
    fn push_library(
        &mut self,
        (objects, members): (usize, usize),
        libraries: &mut Vec<crate::dso::Library>,
        library: crate::dso::Library,
    ) {
        libraries.push(library);
        self.libraries.push((objects, members, self.bitcode.len()));
    }
}
