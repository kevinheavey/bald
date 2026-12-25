//! Resolve bitcode through ordinary COFF archive extraction, then replace the
//! symbol-only views with objects from the shared LLVM code generator.
use super::{Arc, Context, InputContext, ParsedCoff, Result, coff, mmap_input};
use anyhow::{bail, ensure};
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bald_error::implementation::anyhow_context_message as context_error;
use bald_llvm_lto::Session;
use bald_llvm_lto::is_bitcode;
use bald_llvm_lto_types::ModuleMetadata;
use bald_pe_command_symbols::lto::Wrap;
use bald_pe_command_symbols::summary::object as summary_object;
use rustc_hash::FxHashMap;
use std::io::Write as _;
use std::path::{Path, PathBuf};
type Key = (usize, usize);
struct Input<'a> {
    bitcode: bald_llvm_lto::native::NativeInput<'a>,
    name: String,
    summary: &'a [u8],
    /// `summary` with `--wrap` applied to its references (LLD links; else `summary`).
    wrapped: &'a [u8],
    empty: &'a [u8],
    machine: u16,
    compiled: bool,
}
pub struct Lto<'ctx, 'link> {
    context: &'ctx InputContext<'link>,
    backend: Vec<String>,
    library: Option<PathBuf>,
    cache: Option<PathBuf>,
    /// Bald chose `cache` itself.
    own_cache: bool,
    tuning: bald_llvm_lto_types::Tuning,
    worker: Option<PathBuf>,
    generated_data: rustc_hash::FxHashSet<usize>,
    locally_imported_definitions: rustc_hash::FxHashSet<Vec<u8>>,
    visible: std::collections::BTreeSet<String>,
    optional: crate::optional::Includes,
    comdats: bald_pe_lto_selection::Selection,
    session: Option<Session>,
    inputs: FxHashMap<Key, Input<'link>>,
    summaries: FxHashMap<usize, Key>,
    selected: Vec<Key>,
    /// Native inputs whose definitions participated in each codegen.
    selected_native: Vec<Vec<usize>>,
    /// First selection order survives archive restarts after code generation.
    input_positions: FxHashMap<usize, usize>,
    thin_datas: FxHashMap<PathBuf, &'link [u8]>,
    /// Thin members read ahead, by archive slot and member offset, each with
    /// the dependency notes its read deferred until it is loaded.
    thin_ahead: rustc_hash::FxHashMap<(usize, u64), ThinMember<'link>>,
    /// Thin members selected and read, by archive slot and member offset.
    thin_selected: rustc_hash::FxHashSet<(usize, u64)>,
    /// Members `/verbose` reported loading: each round selects them again.
    reported_loads: rustc_hash::FxHashSet<(usize, u64)>,
    /// The link's inputs, whose bitcode decides which libLTO bald picks.
    link_inputs: Vec<&'link [u8]>,
    whole_bitcode: bald_coff_archive::BitcodeMembers,
    wrap: Wrap,
    /// `/lldemit:llvm` or `/lldemit:asm`: the image's path, and once LTO
    /// has run, the files it emitted instead (see `crate::emit`).
    output: PathBuf,
    emitted: Option<bald_pe_lto_support::emit::Files>,
}
impl<'ctx, 'link> Lto<'ctx, 'link> {
    pub fn gnu_ld(&self) -> bool {
        self.comdats.gnu_ld
    }
    pub fn is_generated(&self, data: &[u8]) -> bool {
        self.generated_data.contains(&(data.as_ptr() as usize))
    }
    pub fn locally_imported_definitions(&self) -> impl Iterator<Item = &[u8]> {
        self.locally_imported_definitions.iter().map(Vec::as_slice)
    }
    pub fn wrapped_aliases(&self) -> Option<bald_pe_command_symbols::lto::GeneratedAliases<'_>> {
        (!self.wrap.visible.is_empty()).then_some(bald_pe_command_symbols::lto::GeneratedAliases {
            generated: &self.generated_data,
            definitions: &self.wrap.strong,
        })
    }
    pub fn is_summary(&self, data: &[u8]) -> bool {
        self.summaries.contains_key(&(data.as_ptr() as usize))
    }
    /// The view of a summary whose references `--wrap` renamed, for an LLD
    /// link, which loads archives by the original names first. `None` for
    /// native data.
    pub fn wrapped_summary(&self, data: &[u8]) -> Option<&'link [u8]> {
        self.summaries.get(&(data.as_ptr() as usize)).map(|key| self.inputs[key].wrapped)
    }
    pub fn directive_view(&self, data: &[u8]) -> Option<&'link [u8]> {
        self.summaries.get(&(data.as_ptr() as usize)).map(|key| self.inputs[key].empty)
    }
    /// Whether [`Self::directive_view`] has any.
    pub fn has_summaries(&self) -> bool {
        !self.summaries.is_empty()
    }
    /// The names an input defined before its code generation, which may have
    /// used them up.
    pub fn defined_names(&self, data: &[u8]) -> Result<Box<[&'link [u8]]>> {
        let Some(key) = self.summaries.get(&(data.as_ptr() as usize)) else { return Ok(Box::default()) };
        let object =
            coff::CoffObject::parse("", self.inputs[key].summary).map_err(bald_error_core::Error::into_anyhow)?;
        let ids = (0..object.symbols.len())
            .filter(|&at| object.symbols.at(at).section_number != 0 || object.symbols.at(at).value != 0)
            .map(bald_coff_types::SymbolId::from_usize_unchecked);
        Ok(ids.map(|id| object.symbol_name_at(id)).collect())
    }
    /// `bald_pe_lto_policy::definition` in the bitcode with summary `data`.
    pub fn bitcode_definition(&self, data: &[u8], name: &[u8]) -> Option<(bool, bool)> {
        let bitcode = &self.inputs[self.summaries.get(&(data.as_ptr() as usize))?].bitcode;
        let metadata = bitcode.metadata(self.session.as_ref()?).ok().or_else(|| bitcode.minimized_metadata())?;
        bald_pe_lto_policy::definition(&metadata.symbols, name)
    }
    /// NOREF retains original undefineds that resolved to selected imports,
    /// even when codegen eliminated their last caller.
    pub fn directive_view_with_imports(
        &self,
        data: &[u8],
        imports: &rustc_hash::FxHashSet<&[u8]>,
        aliases: &FxHashMap<Vec<u8>, Vec<u8>>,
    ) -> Result<Option<&'link [u8]>> {
        let Some(key) = self.summaries.get(&(data.as_ptr() as usize)) else { return Ok(None) };
        let input = &self.inputs[key];
        if imports.is_empty() {
            return Ok(Some(input.empty));
        }
        let object =
            coff::CoffObject::parse(input.name.clone(), input.wrapped).map_err(bald_error_core::Error::into_anyhow)?;
        let symbols: Vec<_> = object
            .symbols
            .iter()
            .filter(|symbol| symbol.section_number == 0 && symbol.value == 0)
            .map(|symbol| object.symbol_name(&symbol))
            .filter(|&name| {
                let mut current = name;
                for _ in 0..=aliases.len() {
                    if imports.contains(current)
                        || current.strip_prefix(b"__imp_").is_some_and(|base| imports.contains(base))
                    {
                        return true;
                    }
                    let Some(next) = aliases.get(current) else { return false };
                    current = next;
                }
                false
            })
            .map(|name| (name, 0, 0))
            .collect();
        if symbols.is_empty() {
            return Ok(Some(input.empty));
        }
        let directives = object.sections.iter().enumerate().find_map(|(index, section)| {
            (object.section_name_at(index) == b".drectve").then(|| object.section_data(section))
        });
        let bytes = summary_object(input.machine, directives.unwrap_or_default(), &symbols)?;
        Ok(Some(self.context.storage().retain(bytes).as_slice()))
    }
    #[inline]
    pub fn has_ir(&self) -> bool {
        self.session.is_some()
    }
    /// Runtime definitions stay lazy unless this link has selected IR.
    pub fn runtime_symbols(&mut self, objects: &[ParsedCoff<'_>]) -> Result<Option<rustc_hash::FxHashSet<Vec<u8>>>> {
        if self.comdats.gnu_ld {
            return Ok(None);
        }
        let Some(session) = &self.session else {
            return Ok(None);
        };
        let selected: Vec<_> = objects
            .iter()
            .filter_map(|object| {
                self.summaries.get(&(object.data.as_ptr() as usize)).and_then(|key| self.inputs.get(key))
            })
            .collect();
        if selected.is_empty() {
            return Ok(None);
        }
        let compiler = session.runtime_libcalls()?;
        let mut triples = rustc_hash::FxHashSet::default();
        let mut symbols = rustc_hash::FxHashSet::default();
        for input in selected {
            let metadata = input.bitcode.metadata(session)?;
            if !triples.insert(metadata.triple.clone()) {
                continue;
            }
            let names = bald_lto_runtime_symbols::runtime_names(&metadata.triple, compiler.clone());
            symbols.extend(names.into_iter().map(|name| {
                if let Some(escaped) = name.strip_prefix(b"\x01") {
                    escaped.to_vec()
                } else if input.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 {
                    [b"_".as_slice(), name.as_slice()].concat()
                } else {
                    name
                }
            }));
        }
        self.visible.extend(
            symbols
                .iter()
                .map(|name| std::str::from_utf8(name).map(str::to_owned))
                .collect::<std::result::Result<Vec<_>, _>>()?,
        );
        Ok(Some(symbols))
    }
    pub fn take_comdats(&mut self) -> bald_pe_lto_selection::Selection {
        std::mem::take(&mut self.comdats)
    }
    /// Where `/lldemit` writes, the image's path.
    pub fn with_output(mut self, output: &Path) -> Self {
        output.clone_into(&mut self.output);
        if let Some(temps) = &mut self.tuning.save_temps {
            output.clone_into(&mut temps.output);
        }
        self
    }
    /// What `/lldemit:llvm` or `/lldemit:asm` emitted, to write instead of
    /// linking an image.
    pub fn take_emitted(&mut self) -> Option<bald_pe_lto_support::emit::Files> {
        if bald_pe_lto_support::index_only(&self.tuning) && self.emitted.is_none() {
            return Some(Vec::new());
        }
        self.emitted.take()
    }
    pub fn into_thin_paths(self) -> Vec<PathBuf> {
        self.thin_datas.into_keys().chain(self.thin_ahead.into_values().map(|(path, ..)| path)).collect()
    }
    pub fn new(
        context: &'ctx InputContext<'link>,
        library: Option<PathBuf>,
        (cache, mut tuning): (Option<PathBuf>, bald_llvm_lto_types::Tuning),
        backend: &[String],
        worker: Option<PathBuf>,
        (mingw, force_multiple, duplicate_weak, msvc_weak): (bool, bool, bool, bool),
    ) -> Self {
        // A PE link keeps a relink cache only under /INCREMENTAL. One naming
        // no ThinLTO cache keeps that beside it, as other formats do.
        // A cached module writes no DWARF object and no report: /dwodir and
        // LLVM's reporting options need each compiled.
        let wants = cache.is_none()
            && !bald_pe_lto_support::index_only(&tuning)
            && !tuning.emit_llvm
            && !tuning.emit_asm
            && tuning.dwo_dir.is_none()
            && !backend.iter().chain(&tuning.backend).any(|option| bald_lto_cache_dir::reports_modules(option));
        let chosen = bald_lto_cache_dir::beside(wants, context.cache_read().cache_path());
        if chosen.is_some() && tuning.cache_policy.is_none() {
            tuning.cache_policy = Some(bald_lto_cache_dir::POLICY.to_owned());
        }
        let own_cache = chosen.is_some();
        let cache = cache.or(chosen);
        Self {
            context,
            library,
            backend: backend.iter().chain(&tuning.backend).cloned().collect(),
            cache,
            own_cache,
            tuning,
            worker,
            generated_data: Default::default(),
            locally_imported_definitions: Default::default(),
            visible: Default::default(),
            optional: Default::default(),
            comdats: bald_pe_lto_selection::Selection {
                mingw,
                force_multiple,
                duplicate_weak,
                weak: bald_pe_lto_selection::weak::Selection::msvc(msvc_weak),
                ..Default::default()
            },
            session: None,
            inputs: FxHashMap::default(),
            summaries: FxHashMap::default(),
            selected: Vec::new(),
            selected_native: Vec::new(),
            input_positions: Default::default(),
            thin_datas: FxHashMap::default(),
            thin_ahead: Default::default(),
            thin_selected: Default::default(),
            reported_loads: Default::default(),
            link_inputs: Vec::new(),
            whole_bitcode: Default::default(),
            wrap: Wrap::default(),
            output: PathBuf::new(),
            emitted: None,
        }
    }
    /// Set the COMDAT policy before consuming native and IR definitions.
    pub fn with_gnu_comdats(mut self, gnu: bool) -> Self {
        self.comdats.gnu_ld = gnu;
        self
    }
    /// The link's `--wrap` names; `i386` decorates them.
    pub fn with_wrap(mut self, wrap: &[String], i386: bool) -> Self {
        self.wrap = Wrap::new(wrap, i386, self.comdats.gnu_ld);
        self
    }
    /// Inputs, archives included, select libLTO when none was named.
    pub fn with_inputs(mut self, inputs: &[&'link [u8]], whole_bitcode: bald_coff_archive::BitcodeMembers) -> Self {
        if self.library.is_none() {
            self.link_inputs = inputs.to_vec();
        }
        self.whole_bitcode = whole_bitcode;
        self
    }
    /// The link's inputs, for reads made outside this state (in parallel).
    pub fn input_context(&self) -> &'ctx InputContext<'link> {
        self.context
    }
    /// A thin member read ahead of its turn (`Ledger::deferring`): its later
    /// [`Self::take_thin`] returns these bytes without reading it again, and
    /// only then notes the dependencies its read deferred, in load order.
    pub fn adopt_thin(&mut self, member: (usize, u64), path: PathBuf, bytes: &'link [u8], deferred: Vec<PathBuf>) {
        self.thin_ahead.entry(member).or_insert((path, bytes, deferred));
    }
    /// The bytes of the thin member at `member`, if it was read ahead: by its
    /// place, as a large link takes tens of thousands of long paths here.
    pub fn take_thin(&mut self, member: (usize, u64)) -> Option<&'link [u8]> {
        let (_, bytes, deferred) = self.thin_ahead.get_mut(&member)?;
        if !deferred.is_empty() {
            let ledger = self.context.dependency_ledger();
            std::mem::take(deferred).iter().for_each(|path| ledger.record(path));
        }
        Some(bytes)
    }
    /// `more` thin members may be selected next.
    pub fn expect_thin(&mut self, more: usize) {
        self.thin_selected.reserve(more);
    }
    /// Whether the thin member at `member` was selected and read before;
    /// it is from now on. Its later selections need not read it again.
    pub fn thin_selected_before(&mut self, member: (usize, u64)) -> bool {
        !self.thin_selected.insert(member)
    }
    /// Whether `/verbose` has yet to report loading `member`; it has from now on.
    pub fn first_report(&mut self, member: (usize, u64)) -> bool {
        self.reported_loads.insert(member)
    }
    pub fn load_thin(&mut self, par: &bald_par::Par, path: &Path) -> Result<&'link [u8]> {
        if let Some(&bytes) = self.thin_datas.get(path) {
            return Ok(bytes);
        }
        let bytes = mmap_input(par, self.context, path)?;
        self.thin_datas.insert(path.to_owned(), bytes);
        Ok(bytes)
    }
    fn find_library(
        &self,
        par: &bald_par::Par,
        producers: bald_llvm_lto_adapter::discovery::Producers,
    ) -> Result<PathBuf> {
        let found = bald_llvm_lto_adapter::discovery::find_default(
            &bald_env::get(bald_env::Var::Path).unwrap_or_default(),
            &["LTO.dll", "libLTO.dll", "../lib/libLTO.dylib", "../lib/libLTO.so", "libLTO.so"],
            |path| bald_input_probe::is_file(self.context.cache_recorder(), path),
            |clang| {
                if bald_input_probe::is_file(self.context.cache_recorder(), clang) {
                    clang.canonicalize().ok()
                } else {
                    None
                }
            },
            producers,
        )?
        .context("libLTO was not found on PATH")?;
        if let Some(clang) = found.clang {
            mmap_input(par, self.context, &clang)?;
        }
        if self.context.verbose() {
            let _ = writeln!(std::io::stderr(), "bald: using libLTO {}", found.path.display());
        }
        Ok(found.path)
    }
    /// Open libLTO for the link on its first bitcode file.
    fn session(&mut self, par: &bald_par::Par, bytes: &[u8]) -> Result<&Session> {
        Session::require_support()?;
        if self.session.is_none() {
            let library = if let Some(path) = &self.library {
                path.clone()
            } else {
                let mut producers = bald_llvm_lto_adapter::discovery::Producers::of(self.link_inputs.iter().copied());
                producers.add(bytes);
                self.find_library(par, producers)
                    .context("LLVM bitcode requires libLTO; pass --lto-library with the compiler's LTO library")?
            };
            bald_pe_lto_support::profiles(par, self.context, &mut self.tuning)?;
            mmap_input(par, self.context, &library)?;
            let session = Session::open_with_options(&library, &self.backend)?;
            mmap_input(par, self.context, session.runtime().image())?;
            self.session = Some(session);
        }
        Ok(self.session.as_ref().unwrap())
    }
    /// Embedded COFF members need unique IDs. Thin members are files.
    pub fn parse_archive(
        &mut self,
        par: &bald_par::Par,
        name: String,
        bytes: &'link [u8],
        archive: &Path,
        archive_data: &[u8],
        offset: u64,
    ) -> Result<ParsedCoff<'link>> {
        let identifier = if is_bitcode(bytes) {
            Some(bald_coff_archive::bitcode_member_identifier(
                archive,
                archive_data,
                offset,
                self.suffix_replacement(),
            )?)
        } else {
            None
        };
        self.parse_identifier(par, name, bytes, identifier)
    }

    fn suffix_replacement(&self) -> Option<&str> {
        self.tuning.thin_lto.as_ref().and_then(|thin| thin.suffix_replace.as_deref())
    }

    /// LLVM's warnings from the code generation so far.
    pub fn take_warnings(&self) -> Vec<String> {
        self.session.as_ref().map_or_else(Vec::new, Session::take_warnings)
    }

    pub fn add_whole_bitcode(&mut self, archive_members: &mut bald_coff_archive::BitcodeMembers) {
        if !archive_members.is_empty() {
            self.whole_bitcode.extend(archive_members.drain());
        }
    }

    pub fn parse(&mut self, par: &bald_par::Par, name: String, bytes: &'link [u8]) -> Result<ParsedCoff<'link>> {
        let identifier = self
            .whole_bitcode
            .get(&(bytes.as_ptr() as usize, bytes.len()))
            .map(|member| member.identifier(self.suffix_replacement()))
            .transpose()?;
        self.parse_identifier(par, name, bytes, identifier)
    }
    fn parse_identifier(
        &mut self,
        par: &bald_par::Par,
        name: String,
        bytes: &'link [u8],
        identifier: Option<String>,
    ) -> Result<ParsedCoff<'link>> {
        if !is_bitcode(bytes) {
            return coff::CoffObject::parse(name, bytes)
                .map(|mut object| {
                    if self.comdats.gnu_ld && !bald_coff_types::SyntheticObject::from_options(&object.name) {
                        object.retain_gnu_directives();
                    }
                    Arc::new(object)
                })
                .map_err(bald_error_core::Error::into_anyhow);
        }
        let key = (bytes.as_ptr() as usize, bytes.len());
        if !self.inputs.contains_key(&key) {
            let bitcode = bald_llvm_lto::native::NativeInput::named(bytes, name.clone()).with_identifier(identifier);
            let index_only = bald_pe_lto_support::index_only(&self.tuning);
            let session = self.session(par, bytes)?;
            let metadata = bitcode
                .metadata(session)
                .or_else(|error| {
                    if index_only && let Some(metadata) = bitcode.minimized_metadata() {
                        return Ok(metadata);
                    }
                    Err(error)
                })
                .map_err(|error| {
                    let version = session.runtime().version();
                    context_error(
                        match bald_llvm_lto_adapter::discovery::too_new(version, bytes) {
                            Some(why) => context_error(error, why),
                            None => error,
                        },
                        format!("{name}: reading LLVM bitcode"),
                    )
                })?;
            let triple = std::str::from_utf8(&metadata.triple)?;
            ensure!(
                triple.split('-').any(|part| part == "windows" || part == "win32"),
                "{name}: LLVM target `{triple}` is not PE/COFF"
            );
            let machine = match triple.split('-').next() {
                Some("x86_64") => bald_coff_types::IMAGE_FILE_MACHINE_AMD64,
                Some("aarch64" | "arm64") => bald_coff_types::IMAGE_FILE_MACHINE_ARM64,
                Some("i386" | "i486" | "i586" | "i686") => bald_coff_types::IMAGE_FILE_MACHINE_I386,
                _ => bail!("{name}: unsupported PE LLVM target `{triple}`"),
            };
            let linker_options = bitcode.linker_options(session)?;
            let mut summary = if !self.comdats.gnu_ld {
                match bald_pe_lto_support::symbols::ordered(bytes) {
                    Some(symbols) => summary_object(machine, linker_options, &symbols)?,
                    None => summary_with_options::<true>(machine, metadata, linker_options)?,
                }
            } else {
                summary_with_options::<false>(machine, metadata, linker_options)?
            };
            let mut wrapped = bald_pe_command_symbols::rewrite(&summary, &self.wrap.renames);
            // GNU ld renames before loading archives, LLD after.
            if self.comdats.gnu_ld
                && let Some(renamed) = wrapped.take()
            {
                summary = renamed;
            }
            let summary = self.context.storage().retain(summary).as_slice();
            let wrapped = wrapped.map_or(summary, |renamed| self.context.storage().retain(renamed).as_slice());
            // Retain directives even after compilation so default-library and
            // weak-alias discovery see the same input contracts on every pass.
            let empty = summary_object(machine, linker_options, &[])?;
            let empty = self.context.storage().retain(empty).as_slice();
            self.summaries.insert(summary.as_ptr() as usize, key);
            self.summaries.insert(wrapped.as_ptr() as usize, key);
            self.summaries.insert(empty.as_ptr() as usize, key);
            self.inputs
                .insert(key, Input { bitcode, name: name.clone(), summary, wrapped, empty, machine, compiled: false });
        }
        let input = &self.inputs[&key];
        let data = if input.compiled && self.comdats.gnu_ld { input.empty } else { input.summary };
        coff::CoffObject::parse(name, data)
            .map(|mut object| {
                if self.comdats.gnu_ld {
                    object.retain_gnu_directives();
                }
                Arc::new(object)
            })
            .map_err(bald_error_core::Error::into_anyhow)
    }
    /// Code generation may introduce runtime calls. The caller reruns normal
    /// extraction with this object, discovering any newly needed libraries or
    /// bitcode members before the final link.
    pub fn compile(
        &mut self,
        par: &bald_par::Par,
        objects: &[ParsedCoff<'link>],
        roots: bald_pe_driver_lto_roots::Roots<'_>,
        unresolved: bald_pe_lto_policy::Unresolved<'_>,
    ) -> Result<Option<Vec<&'link [u8]>>> {
        if self.session.is_none() {
            return Ok(None);
        }
        let mut added = false;
        let mut seen = rustc_hash::FxHashSet::default();
        for object in objects {
            let Some(key) = self.summaries.get(&(object.data.as_ptr() as usize)) else {
                continue;
            };
            let input = self.inputs.get_mut(key).unwrap();
            if !seen.insert(*key) {
                continue;
            }
            if !input.compiled {
                input.compiled = true;
                self.selected.push(*key);
                added = true;
            }
        }
        let native_objects: Vec<_> = objects
            .iter()
            .filter(|object| {
                let address = object.data.as_ptr() as usize;
                !self.summaries.contains_key(&address)
                    && !self.generated_data.contains(&address)
                    && object.symbols.iter().any(|symbol| {
                        (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                            && (symbol.section_number != 0 || symbol.value != 0))
                            || symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL
                    })
            })
            .map(|o| o.as_ref())
            .collect();
        // The set of native objects, not their order: a round may load the
        // same members in another order, which needs no new compile.
        let mut native_ids = native_objects.iter().map(|object| object.data.as_ptr() as usize).collect::<Vec<_>>();
        native_ids.sort_unstable();
        if !added && (self.selected.is_empty() || self.selected_native.last() == Some(&native_ids)) {
            return Ok(None);
        }
        // Selections that alternate would compile forever.
        let repeats = self.selected_native.iter().filter(|&earlier| *earlier == native_ids).count();
        ensure!(added || repeats < 8, "the archive members selected keep changing after LTO code generation");
        self.selected_native.push(native_ids);
        let mut undefined = Vec::new();
        if roots.filter.lld && !unresolved.allowed {
            let mut weak_undefined = rustc_hash::FxHashSet::default();
            for key in &self.selected {
                let symbols = &self.inputs[key].bitcode.metadata(self.session.as_ref().unwrap())?.symbols;
                let weak = symbols.iter().filter(|(_, flags)| flags & 0x700 == 0x500);
                weak_undefined.extend(weak.map(|(name, _)| name.as_slice()));
            }
            undefined = bald_pe_lto_policy::undefined_with_weak(
                &objects.iter().map(Arc::as_ref).collect::<Vec<_>>(),
                &self.summaries.keys().copied().collect(),
                unresolved.imports,
                &weak_undefined,
            )?;
        }
        self.visible.extend(roots.collect(objects)?);
        self.visible.extend(self.wrap.visible.iter().cloned());
        // Native and IR dllimport references name __imp_X. Preserve the IR
        // definition X before optimization, whichever input holds the caller.
        let ir_definitions: rustc_hash::FxHashSet<&[u8]> = objects
            .iter()
            .filter(|object| self.summaries.contains_key(&(object.data.as_ptr() as usize)))
            .flat_map(|object| {
                object.symbols.iter().filter_map(move |symbol| {
                    (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && (symbol.section_number != 0 || symbol.value != 0))
                        .then_some(object.symbol_name(&symbol))
                })
            })
            .collect();
        self.optional.activate(roots.optional, &ir_definitions, &mut self.visible)?;
        for object in objects {
            for symbol in object.symbols.iter() {
                if symbol.section_number == 0
                    && symbol.value == 0
                    && let import = object.symbol_name(&symbol)
                    && let Some(name) = import.strip_prefix(b"__imp_")
                {
                    if ir_definitions.contains(import) {
                        self.visible.insert(std::str::from_utf8(import)?.to_owned());
                    }
                    if !ir_definitions.contains(name) {
                        continue;
                    }
                    self.visible.insert(std::str::from_utf8(name)?.to_owned());
                    // Codegen may erase the import after resolving it locally.
                    if roots.filter.lld && (roots.auto_export || roots.export_all) {
                        self.locally_imported_definitions.insert(name.to_vec());
                    }
                }
            }
        }
        for object in objects {
            let address = object.data.as_ptr() as usize;
            if self.summaries.contains_key(&address) {
                continue;
            }
            let generated = self.generated_data.contains(&address);
            for symbol in object.symbols.iter() {
                if matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL)
                    && (!generated || symbol.section_number == 0)
                {
                    self.visible.insert(std::str::from_utf8(object.symbol_name(&symbol))?.to_owned());
                }
            }
        }
        if roots.export_all
            || (roots.auto_export
                && roots.exports.is_empty()
                && objects.iter().all(|object| {
                    object.directive_values(bald_coff_directive_option::DirectiveOption::Export).next().is_none()
                }))
        {
            // GNU auto-export sees codegen definitions as regular objects;
            // --exclude-libs/--exclude-modules-for-implib cannot hide them.
            let filter = bald_pe_auto_export::filter::AutoExportFilter {
                lld: roots.filter.lld,
                symbols: roots.filter.symbols,
                excluded_bytes: roots.filter.excluded_bytes,
                version_script: roots.filter.version_script,
                i386: roots.filter.i386,
                no_default_excludes: roots.filter.no_default_excludes,
                ..Default::default()
            };
            for key in &self.selected {
                let input = &self.inputs[key];
                for (name, flags) in &input.bitcode.metadata(self.session.as_ref().unwrap())?.symbols {
                    if !matches!(flags & 0x700, 0x400 | 0x500)
                        && flags & 0x3800 != 0x800
                        && filter.allows(&input.name, name)
                    {
                        self.visible.insert(std::str::from_utf8(name)?.to_owned());
                    }
                }
            }
        }
        self.comdats.native.clear();
        self.comdats.duplicates.clear();
        let machine = self.inputs[&self.selected[0]].machine;
        if let Some(object) = objects.iter().find(|object| object.header.machine != machine) {
            bail!(
                "{}: machine {:#06x} does not match the LTO inputs' {machine:#06x}",
                object.name,
                object.header.machine
            );
        }
        let modules: Vec<_> = self.selected.iter().map(|key| &self.inputs[key].bitcode).collect();
        let session = self.session.as_ref().unwrap();
        if !self.wrap.visible.is_empty() {
            for module in &modules {
                self.wrap.strong.note(&self.wrap.visible, &module.metadata(session)?.symbols);
            }
        }
        let options = bald_llvm_lto_types::CompileOptions {
            threads: self.tuning.threads(rayon::current_num_threads()),
            cache_dir: self.cache.as_deref(),
            backend: &self.backend,
            tuning: Some(&self.tuning),
        };
        let mut adapter = bald_pe_lto_support::adapter(&self.tuning, self.comdats.force_multiple);
        if self.comdats.force_multiple {
            let mut modules = FxHashMap::default();
            for (module, key) in self.selected.iter().enumerate() {
                let input = &self.inputs[key];
                let strong = input
                    .bitcode
                    .metadata(session)?
                    .symbols
                    .iter()
                    .filter_map(|(name, flags)| {
                        (flags & 0x700 == 0x100 || flags & 0x700 == 0x300 && flags & 0x4000 != 0)
                            .then_some(name.clone())
                    })
                    .collect();
                modules.insert(input.wrapped.as_ptr() as usize, (module, strong));
            }
            self.comdats.strong =
                bald_pe_lto_policy::select(&objects.iter().map(Arc::as_ref).collect::<Vec<_>>(), &modules);
            adapter.discarded_comdats.clone_from(&self.comdats.strong.rejected);
        }
        let mut compilation = session.native_link(&modules, options).with_adapter_options(adapter);
        let worker = compilation.adapter(self.worker.as_deref(), self.context.verbose(), |path| {
            bald_input_probe::record_file_probe(par, self.context, path)
        })?;
        for object in objects {
            let address = object.data.as_ptr() as usize;
            if self.generated_data.contains(&address) {
                continue;
            }
            let address =
                self.summaries.get(&address).map_or(address, |key| self.inputs[key].summary.as_ptr() as usize);
            let next = self.input_positions.len();
            self.input_positions.entry(address).or_insert(next);
        }
        let native_positions: Vec<_> =
            native_objects.iter().map(|object| self.input_positions[&(object.data.as_ptr() as usize)]).collect();
        let module_positions: Vec<_> = self
            .selected
            .iter()
            .map(|key| self.input_positions[&(self.inputs[key].summary.as_ptr() as usize)])
            .collect();
        let mut generated = {
            let mut native = std::collections::BTreeSet::new();
            let mut native_weak = Vec::new();
            for object in objects {
                let address = object.data.as_ptr() as usize;
                if self.summaries.contains_key(&address) || self.generated_data.contains(&address) {
                    continue;
                }
                for symbol in object.symbols.iter() {
                    if (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && (symbol.section_number != 0 || symbol.value != 0))
                        || symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL
                    {
                        let name = object.symbol_name(&symbol);
                        if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                            native_weak.push(name);
                        }
                        if !self.comdats.strong.ir_winners.contains(name) {
                            native.insert(std::str::from_utf8(name)?.to_owned());
                        }
                    }
                }
            }
            let bindings = bald_pe_lto_support::symbols::bindings(
                modules.iter().map(|input| input.metadata(session)),
                &module_positions,
                native_weak.into_iter(),
            )?;
            if !bindings.definition_positions.is_empty() {
                self.comdats.select_weak(&native_objects, &bindings, &native_positions)?;
            }
            let mut select = |probes: &[bald_llvm_lto_bridge::Probe<'_>]| {
                self.comdats.select(par, &native_objects, probes, (&native_positions, &module_positions), &bindings)
            };
            let compiled = compilation.compile_selected(
                &worker,
                bald_llvm_lto_types::NativeSymbols {
                    native_prevailing: false,
                    definitions: &native.into_iter().collect::<Vec<_>>(),
                    visible: &self.visible.iter().cloned().collect::<Vec<_>>(),
                    interposable: &self.wrap.visible,
                    linker_redefined: !self.wrap.visible.is_empty(),
                },
                &mut select,
            );
            // LLVM caches a module even where it reports an error (a bad
            // profile), which the next link would then miss.
            if let (Err(_), true, Some(cache)) = (&compiled, self.own_cache, &self.cache) {
                let _ = std::fs::remove_dir_all(cache);
            }
            compiled?
        };
        if bald_pe_lto_support::index_only(&self.tuning) {
            self.emitted = Some(Vec::new());
            return Ok(None);
        }
        if self.tuning.emit_llvm || self.tuning.emit_asm {
            self.emitted = Some(bald_pe_lto_support::emit::files(&self.output, generated, self.tuning.emit_asm));
            return Ok(None);
        }
        if !self.comdats.directives.is_empty() {
            generated.push(summary_object(machine, &self.comdats.directives, &[])?);
        }
        // The restarted extraction takes no library member whose symbols the
        // generated objects define, and ThinLTO's drop the `/EXPORT` of an
        // inline function whose other copy prevails: keep the members' own.
        if roots.filter.lld {
            for key in &self.selected {
                let input = &self.inputs[key];
                let view = coff::CoffObject::parse(input.name.clone(), input.empty)
                    .map_err(bald_error_core::Error::into_anyhow)?;
                if view.directive_values(bald_coff_directive_option::DirectiveOption::Export).next().is_some() {
                    generated.push(input.empty.to_vec());
                }
            }
        }
        if let Some(includes) = self.optional.object(machine)? {
            generated.push(includes);
        }
        ensure!(generated.iter().all(|object| coff::is_coff(object)), "libLTO did not produce a supported COFF object");
        bald_pe_lto_policy::undefined_after_codegen(&undefined, &generated, (&unresolved, machine))?;
        Ok(Some(
            generated
                .into_iter()
                .map(|mut object| {
                    if let Some(redirected) =
                        bald_pe_command_symbols::redirect::redirect_definitions(&object, &self.wrap.definitions)
                    {
                        object = redirected;
                    }
                    if let Some(renamed) = bald_pe_command_symbols::rewrite(&object, &self.wrap.renames) {
                        object = renamed;
                    }
                    let bytes = self.context.storage().retain(object).as_slice();
                    self.generated_data.insert(bytes.as_ptr() as usize);
                    bytes
                })
                .collect(),
        ))
    }
}
pub fn summary(machine: u16, metadata: &ModuleMetadata) -> Result<Vec<u8>> {
    summary_for_linker::<false>(machine, metadata)
}
/// Model GNU's optional weak declarations or LLD's archive demand explicitly.
pub fn summary_for_linker<const LLD: bool>(machine: u16, metadata: &ModuleMetadata) -> Result<Vec<u8>> {
    summary_with_options::<LLD>(machine, metadata, &metadata.linker_options)
}
fn summary_with_options<const LLD: bool>(
    machine: u16,
    metadata: &ModuleMetadata,
    linker_options: &[u8],
) -> Result<Vec<u8>> {
    let mut symbols = Vec::new();
    for (name, attributes) in &metadata.symbols {
        // LLD reads weak IR undefineds as ordinary archive demand; native
        // COFF weak externals and GNU links keep their existing policy.
        let definition = attributes & 0x700;
        if attributes & 0x3800 == 0x800 || !LLD && definition == 0x500 {
            continue;
        }
        let section = if matches!(definition, 0x400 | 0x500 | 0x200) { 0i16 } else { 1 };
        // Tentative definitions satisfy roots.
        let value = u32::from(definition == 0x200);
        symbols.push((name.as_slice(), section, value));
    }
    summary_object(machine, linker_options, &symbols)
}

/// A thin member's path and bytes, and the dependencies its read noted.
type ThinMember<'link> = (PathBuf, &'link [u8], Vec<PathBuf>);
