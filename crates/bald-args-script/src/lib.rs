mod configured;
use configured::Configured;
pub struct LinkConfiguration<'view, 'arg> {
    pub common: &'view bald_args_common::CommonArgs<'arg>,
    pub elf: &'view mut bald_args_elf::ElfArgs,
}
impl<'arg> LinkConfiguration<'_, 'arg> {
    pub fn view(&self) -> bald_args_elf::LinkArgs<'_, 'arg> {
        bald_args_elf::LinkArgs { common: self.common, elf: self.elf }
    }
}
use anyhow::Result;
use bald_args_common::{Input, InputKind};
use bald_args_defsym_order::append_assignments;
use bald_args_implicit_directives::Replay;
use bald_args_values::fnv1a;
use bald_error::ResultExt as _;
use bald_error::implementation::{boundary_context_message, io_context_message, message};
use bald_error_core::ErrorKind;
use bald_script_expr::{Assign, AssignId, Expr};
use bald_script_sections::{Command, Sections};
use std::path::{Path, PathBuf};
fn chroot<'p, P: AsRef<Path> + ?Sized>(root: Option<&Path>, path: &'p P) -> std::borrow::Cow<'p, Path> {
    bald_chroot::resolve(root, path.as_ref())
}
fn find_command_file(root: Option<&Path>, path: &str, lib_dirs: &[PathBuf], aux_hash: &mut u64) -> String {
    let found = find_file(root, path, lib_dirs);
    *aux_hash = aux_hash.rotate_left(9) ^ fnv1a(found.as_bytes());
    found
}
fn find_file(root: Option<&Path>, path: &str, lib_dirs: &[PathBuf]) -> String {
    let found = if lib_dirs.is_empty() || Path::new(path).is_absolute() || chroot(root, path).exists() {
        None
    } else {
        (lib_dirs.iter()).map(|dir| dir.join(path)).find(|candidate| chroot(root, candidate).is_file())
    };
    found.map_or_else(|| path.to_string(), |p| p.to_string_lossy().into_owned())
}
pub fn check_default_path(
    root: Option<&Path>,
    path: &str,
    dirs: &[PathBuf],
    hash: &mut u64,
    remap: Option<&bald_args_elf::InputRemap>,
) -> Result<()> {
    let found = find_command_file(root, path, dirs, hash);
    let mapped = bald_args_script_files::opening::mapped_name(root, &found, remap.map(|r| r.as_ref()))?;
    std::fs::read(chroot(root, mapped.as_deref().unwrap_or(&found)))
        .map_err(|error| io_context_message(error, format!("cannot find linker script {path}")))?;
    Ok(())
}
pub fn r_is_just_symbols(root: Option<&Path>, path: &str, aux_hash: &mut u64) -> bool {
    let file = chroot(root, path).is_file();
    *aux_hash = aux_hash.rotate_left(13) ^ fnv1a(path.as_bytes()) ^ u64::from(file);
    file
}
/// Archive operands to GNU -R participate in ordinary archive extraction.
#[cold]
pub fn r_is_archive(root: Option<&Path>, path: &str, aux_hash: &mut u64) -> bool {
    use std::io::Read as _;
    let mut magic = [0; 8];
    let archive = std::fs::File::open(chroot(root, path)).and_then(|mut file| file.read_exact(&mut magic)).is_ok()
        && matches!(&magic, b"!<arch>\n" | b"!<thin>\n");
    *aux_hash = aux_hash.rotate_left(13) ^ u64::from(archive);
    archive
}
pub fn read_symbol_list(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    aux_hash: &mut u64,
    gnu_tokens: bool,
) -> Result<Vec<Vec<u8>>> {
    bald_args_script_files::read_symbol_list(aux_files, root, path, aux_hash, gnu_tokens)
}
pub fn read_remap_file(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    rules: &mut Vec<(Vec<u8>, PathBuf)>,
    aux_hash: &mut u64,
) -> Result<()> {
    bald_args_script_files::read_remap_file(aux_files, root, path, rules, aux_hash)
}
pub struct LinkerScriptState<'a, 'arg> {
    pub file_remap: Option<&'a bald_args_elf::InputRemap>,
    pub pages: (Option<u64>, Option<u64>),
    pub default_max_page_size: u64,
    pub lld: bool,
    pub no_standard_libraries: bool,
    pub cli_script_order: &'a mut Option<Box<bald_input_script::CliScriptOrder>>,
    pub sections: &'a mut Option<bald_script_sections::Sections>,
    /// The INSERT scripts `sections` came from, which another joins.
    pub insert_text: &'a mut bald_script_text::replay::InsertScripts,
    pub entry: &'a mut Option<bald_script_name::Name>,
    pub lib_dirs: &'a mut Vec<PathBuf>,
    /// Script `SEARCH_DIR`s (also used for DT_NEEDED) and whether a non-INSERT script replaced the default script and its directories.
    pub search_dirs: &'a mut (Vec<PathBuf>, bool),
    pub aux_hash: &'a mut u64,
    pub aux_files: &'a mut Vec<PathBuf>,
    pub targets: &'a mut Vec<String>,
    pub target_output: &'a mut Option<(usize, bool)>,
    pub format_events: &'a mut Vec<bald_script_types::OutputFormatEvent>,
    pub output_arch: &'a mut Option<String>,
    pub output: &'a mut Option<PathBuf>,
    pub startup: &'a mut Option<PathBuf>,
    pub externs: &'a mut Vec<bald_script_name::Name>,
    pub force_common: &'a mut bool,
    pub force_group_allocation: &'a mut bool,
    /// `--enable-linker-version` came before the script.
    pub linker_version: bool,
    pub inhibit_common: &'a mut bool,
    pub version_text: &'a mut Vec<bald_version_script::CheckedText>,
    pub no_cross_refs: &'a mut Vec<(bool, Vec<Vec<u8>>)>,
    pub inputs: &'a mut Vec<Input<'arg>>,
    pub no_input_scripts: &'a mut usize,
    /// The link's `--chroot`, under which absolute names are read.
    pub root: Option<&'a Path>,
    /// Warnings the scripts raised, reported once the command line is read.
    pub warnings: &'a mut Vec<String>,
}
/// Positional input flags in effect where the script appeared.
#[derive(Clone, Copy)]
pub struct ScriptInputMode {
    pub as_needed: bool,
    /// `--copy-dt-needed-entries` in force where the script appeared.
    pub copy_needed: bool,
    pub whole_archive: bool,
    pub link_static: bool,
    /// The `--start-group` the script was read in, or zero.
    pub group: u32,
    /// Between --start-lib and --end-lib: the script's objects stay lazy,
    /// as in lld.
    pub lazy: bool,
    /// `-b binary` in force: INPUT and GROUP files are data until `TARGET`.
    pub binary: bool,
}
/// Apply `-T` layout and directives, inserting INPUT/GROUP at the option position.
pub fn apply_linker_script(path: &str, mut state: LinkerScriptState<'_, '_>, mode: ScriptInputMode) -> Result<()> {
    match load_linker_script(path, &mut state, mode.binary)? {
        ScriptInputs::None => {}
        ScriptInputs::WholeScript(source) => state.inputs.push(Input {
            kind: InputKind::File(source.into()),
            direct: false,
            script_applied: true,
            as_needed: mode.as_needed,
            copy_needed: mode.copy_needed,
            weak: false,
            whole_archive: mode.whole_archive,
            link_static: mode.link_static,
            binary: mode.binary,
            lazy: mode.lazy,
            group: mode.group,
        }),
        ScriptInputs::Entries(entries, script) => push_script_inputs(entries, &script, &mut state, mode),
    }
    Ok(())
}
enum ScriptInputs {
    None,
    WholeScript(String),
    /// Files from a script whose non-input directives were already applied.
    Entries(Vec<bald_script_types::ScriptInput>, String),
}
/// Script readers take UTF-8 names; a transported non-UTF-8 one is refused
/// by name rather than opened as its transport spelling.
fn reject_native(path: &str, what: &str) -> Result<()> {
    if bald_native_argv::is_token(path) {
        return Err(message(format!("non-UTF-8 {what} file names are not supported")));
    }
    Ok(())
}
/// Read `-T`, applying its layout, entry and search-path directives.
fn load_linker_script(path: &str, state: &mut LinkerScriptState<'_, '_>, binary: bool) -> Result<ScriptInputs> {
    reject_native(path, "linker script")?;
    let root = state.root;
    let found = find_command_file(root, path, state.lib_dirs, state.aux_hash);
    let mapped = bald_args_script_files::opening::mapped_name(root, &found, state.file_remap.map(|r| r.as_ref()))?;
    let path = mapped.as_deref().unwrap_or(&found);
    let text = bald_args_script_files::read_aux_file::<9>(state.aux_files, root, path, state.aux_hash)
        .map_err(|error| io_context_message(error, format!("cannot read linker script {path}")))?;
    let dirs = state.lib_dirs.as_slice();
    let parsed_dirs = std::rc::Rc::new(std::cell::RefCell::new(Vec::<PathBuf>::new()));
    let replay = std::cell::RefCell::new(Vec::<Vec<u8>>::new().into_iter());
    let texts = std::cell::RefCell::new(Vec::<Vec<u8>>::new());
    let included_files =
        std::cell::RefCell::new(std::collections::BTreeMap::<std::ffi::OsString, std::sync::Arc<Path>>::new());
    let include_hash = std::cell::Cell::new(*state.aux_hash);
    let load = |name: &Path| -> bald_error_core::Result<Vec<u8>> {
        if let Some(text) = replay.borrow_mut().next() {
            return Ok(text);
        }
        let found = if chroot(root, name).exists() {
            Some(name.to_path_buf())
        } else {
            dirs.iter().chain(parsed_dirs.borrow().iter()).map(|d| d.join(name)).find(|p| chroot(root, p).exists())
        };
        let mapped = found.as_deref().and_then(|p| state.file_remap.and_then(|r| r(p, usize::MAX)));
        let found = mapped.or(found).unwrap_or_else(|| PathBuf::from(name));
        included_files.borrow_mut().insert(name.as_os_str().to_owned(), std::sync::Arc::from(found.as_path()));
        let bytes = std::fs::read(chroot(root, &found))
            .map_err(|error| io_context_message(error, format!("cannot read INCLUDEd script {}", found.display())))
            .with_kind(ErrorKind::Environment)?;
        include_hash.set(include_hash.get().rotate_left(9) ^ bald_args_values::content_hash(&bytes));
        texts.borrow_mut().push(bytes.clone());
        Ok(bytes)
    };
    let parse = |text: &[u8],
                 memory: Option<&bald_script_types::memory::Memory>,
                 classes: Option<&bald_script_sections::Classes>| {
        bald_script_parse::parse_linking_bytes_with_context(
            text,
            Some(&load),
            state.linker_version,
            state.lld,
            state.pages,
            state.default_max_page_size,
            bald_script_parse::Context {
                binary_inputs: binary,
                ..bald_script_parse::Context::deferred(
                    (!state.no_standard_libraries).then(|| parsed_dirs.clone()),
                    memory,
                    classes,
                )
            },
        )
    };
    let classes = state.sections.as_ref().and_then(|s| s.classes.as_deref());
    let mut memory = bald_script_types::memory::Memory::capture(state.sections.as_ref());
    let mut parsed = parse(&text, memory.as_ref(), classes);
    if parsed.is_err() && state.lld {
        let (prior, files) = bald_args_script_files::memory::before(
            state.inputs,
            root,
            memory.as_ref(),
            state.pages,
            &load,
            state.file_remap.map(|r| r.as_ref()),
        );
        if prior.is_some() {
            memory = prior;
            for (file, bytes) in files {
                state.aux_files.push(file);
                include_hash.set(include_hash.get().rotate_left(9) ^ bald_args_values::content_hash(&bytes));
            }
            parsed_dirs.borrow_mut().clear();
            parsed = parse(&text, memory.as_ref(), classes);
        }
    }
    let replay_memory = memory.as_ref().map(|memory| {
        memory.without_declarations(
            state.cli_script_order.as_ref().and_then(|order| order.memory.last().map(|(_, memory)| memory)),
        )
    });
    let mut script =
        parsed.map_err(|error| boundary_context_message(error, format!("failed to parse linker script {path}")))?;
    if script.invalid_input_target {
        return Err(message(format!("{path}: INPUT uses an unsupported TARGET")));
    }
    if let Some(name) = script.invalid_target.as_ref() {
        return Err(message(format!("{path}: unsupported script target `{name}`")));
    }
    let mut includes = texts.take();
    (state.warnings).extend(script.warnings.drain(..).map(|w| format!("{path}: {w}")));
    state.aux_files.extend(included_files.borrow().values().map(|path| path.to_path_buf()));
    *state.aux_hash = include_hash.get();
    let inserting =
        |sections: &bald_script_sections::Sections| sections.insert().is_some_and(|insert| insert.anchor().is_some());
    let mut text = text;
    let full = script.sections.as_ref().is_some_and(|new| new.inserts.is_empty())
        || state.sections.as_ref().is_some_and(|old| old.inserts.is_empty() || old.pending_inserts);
    state.search_dirs.1 |= !script.sections.as_ref().is_some_and(inserting);
    if !state.insert_text.text.is_empty() && state.sections.as_ref().is_some() && script.sections.is_some() {
        // Parse all fragments together; defer INSERT moves until every anchor exists.
        let mut earlier = std::mem::take(state.insert_text);
        earlier.text.reserve(1 + text.len());
        earlier.text.push(b'\n');
        earlier.text.extend(text);
        text = earlier.text;
        earlier.includes.extend(includes);
        includes = earlier.includes;
        *replay.borrow_mut() = includes.clone().into_iter();
        parsed_dirs.borrow_mut().clear();
        let joined = parse(&text, replay_memory.as_ref(), None)
            .map_err(|error| boundary_context_message(error, format!("failed to parse linker script {path}")))?;
        script.sections = joined.sections;
        if full
            && !state.lld
            && let Some(sections) = script.sections.as_mut()
        {
            // GNU's first INSERT owns every preceding SECTIONS command,
            // including replacing fragments. Resolve the complete ranges
            // only after later fragments can supply forward anchors.
            sections.pending_inserts = true;
        }
        *state.sections = None;
    }
    let initial_output = script.take_initial_output(state.lld, state.inputs.len() > *state.no_input_scripts);
    let replay_input_directives = state.lld && (!script.inputs.is_empty() || !script.search_dirs.is_empty());
    for dir in script.search_dirs.into_iter().filter(|_| !state.no_standard_libraries) {
        if !state.lld {
            state.lib_dirs.push(PathBuf::from(&dir));
        }
        state.search_dirs.0.push(dir);
    }
    let has_sections = script.sections.is_some();
    if let Some(new) = script.sections {
        // A directive-only GNU -T script installs an empty layout without
        // source text. It suppresses the default layout, but does not claim
        // SECTIONS; a later script can replace that synthetic placeholder.
        if state.sections.is_some() && !state.insert_text.text.is_empty() {
            return Err(message(format!("{path}: a second linker script with a SECTIONS command")));
        }
        *state.insert_text = bald_script_text::replay::InsertScripts { text, includes };
        *state.sections = Some(new);
    }
    bald_input_script::record_explicit(
        state.cli_script_order,
        state.inputs.len(),
        state.sections.as_ref(),
        &script.input_command_ends,
        script.output.is_some() || replay_input_directives,
        replay_memory.as_ref(),
    );
    if let Some(e) = script.entry {
        let keep = bald_script_clause_policy::Repeated::Entry.keep(state.lld);
        let _discarded = keep.offer(state.entry, e);
    }
    if let Some(binary) = script.input_target {
        *state.target_output = Some((state.inputs.len(), binary));
    }
    state.targets.extend(script.target_constraints);
    if script.output_arch.is_some() {
        *state.output_arch = script.output_arch;
    }
    if let Some(o) = initial_output {
        state.output.get_or_insert(o);
    }
    state.externs.extend(script.externs);
    *state.force_common |= script.force_common;
    *state.force_group_allocation |= script.force_group_allocation;
    *state.inhibit_common |= script.inhibit_common;
    for group in script.no_cross_refs {
        state.no_cross_refs.push((group.to_only, group.sections.into_iter().map(|s| s.into_bytes()).collect()));
    }
    for text in script.version {
        // Same grammar as --version-script, and it merges with one.
        let text = bald_version_script::VersionScript::check_syntax_owned(text, state.lld)
            .map_err(|error| boundary_context_message(error, format!("{path}: VERSION")))?;
        state.version_text.push(text);
    }
    if let Some(file) = script.startup {
        bald_args_startup::declare(state.startup, file)?;
    }
    if state.lld && (script.output.is_some() || replay_input_directives) {
        *state.no_input_scripts += usize::from(script.inputs.is_empty());
        return Ok(ScriptInputs::WholeScript(found));
    }
    let inputs = match (has_sections, script.inputs.is_empty()) {
        (_, true) => ScriptInputs::None,
        (false, false) => ScriptInputs::WholeScript(found),
        (true, false) => {
            for input in &mut script.inputs {
                if let Some(name) = &input.include {
                    input.include = included_files.borrow().get(name.as_os_str()).cloned();
                }
            }
            ScriptInputs::Entries(script.inputs, path.to_owned())
        }
    };
    if !state.lld || !matches!(&inputs, ScriptInputs::WholeScript(_)) {
        for mut event in script.output_formats {
            event.before_input += state.inputs.len();
            state.format_events.push(event);
        }
    }
    Ok(inputs)
}
fn push_script_inputs<'arg>(
    entries: Vec<bald_script_types::ScriptInput>,
    script_path: &str,
    state: &mut LinkerScriptState<'_, 'arg>,
    mode: ScriptInputMode,
) {
    let groups = entries.iter().map(|e| e.group).max().unwrap_or(0);
    let base = if groups != 0 && mode.group == 0 { bald_args_common::fresh_groups(groups) } else { 0 };
    for e in entries {
        let group = bald_args_common::script_entry_group(mode.group, base, e.group);
        let kind = match e.path.to_str().and_then(|path| path.strip_prefix("-l")) {
            Some(lib) => InputKind::Lib(lib.to_string()),
            None => {
                let registration = (!state.lld).then(|| e.path.clone());
                let path = bald_args_script_files::script_input_path(
                    state.root,
                    e.include.as_deref().unwrap_or(Path::new(script_path)),
                    e.path,
                    state.lib_dirs,
                    state.lld,
                );
                if let Some(registration) = registration {
                    InputKind::ScriptFile(Box::new(bald_args_common::ScriptFile {
                        path,
                        registration,
                        producer: false,
                        literal: false,
                    }))
                } else {
                    match path.into_os_string().into_string() {
                        Ok(path) => InputKind::File(path.into()),
                        Err(path) => InputKind::NativeFile(path.into()),
                    }
                }
            }
        };
        state.inputs.push(Input {
            kind,
            direct: false,
            script_applied: false,
            as_needed: mode.as_needed || e.as_needed,
            copy_needed: mode.copy_needed,
            weak: false,
            whole_archive: mode.whole_archive,
            link_static: mode.link_static,
            binary: e.binary,
            lazy: mode.lazy,
            group,
        });
    }
}
/// Read a version script and add it to the link's version text. Several of
/// them accumulate — `--version-script` twice, or once beside a `VERSION`
/// command in a linker script — because the grammar is a list of version
/// nodes and ld merges them the same way.
pub fn load_version_script(
    aux_files: &mut Vec<PathBuf>,
    (root, lib_dirs): (Option<&Path>, &[PathBuf]),
    path: &str,
    (text_out, lld): (&mut Vec<bald_version_script::CheckedText>, bool),
    aux_hash: &mut u64,
) -> Result<()> {
    reject_native(path, "version script")?;
    let found = find_file(root, path, lib_dirs);
    // By its stable name: rustc writes a cdylib's list to a new temporary
    // directory each link. Its contents are hashed below.
    *aux_hash = aux_hash.rotate_left(9) ^ fnv1a(bald_input_name::stable_input_name(&found).as_bytes());
    let path = found.as_str();
    aux_files.push(path.into());
    let bytes = bald_script_bytes::ScriptText::read(chroot(root, path).as_ref())
        .map_err(|error| io_context_message(error, format!("cannot read version script {path}")))?;
    // Check each file's syntax here; validate cross-file inheritance after joining.
    // A mapped (large) script is hashed on another thread while it parses.
    let (hash, text) = if let bald_script_bytes::ScriptText::Mapped(map) = &bytes {
        let map = map.clone();
        std::thread::scope(|scope| {
            let hash = scope.spawn(move || bald_args_values::content_hash(&map));
            let text = bald_version_script::VersionScript::check_syntax_owned(bytes, lld);
            (hash.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)), text)
        })
    } else {
        (bald_args_values::content_hash(&bytes), bald_version_script::VersionScript::check_syntax_owned(bytes, lld))
    };
    *aux_hash = aux_hash.rotate_left(9) ^ hash;
    let text = text.map_err(|error| boundary_context_message(error, path.to_string()))?;
    text_out.push(text);
    Ok(())
}
pub fn load_dynamic_list(
    aux_files: &mut Vec<PathBuf>,
    (root, lib_dirs): (Option<&Path>, &[PathBuf]),
    path: &str,
    list: &mut Option<bald_version_script::DynamicList>,
    aux_hash: &mut u64,
    lld: bool,
) -> Result<()> {
    reject_native(path, "dynamic list")?;
    let found = if lld { path.to_owned() } else { find_command_file(root, path, lib_dirs, aux_hash) };
    let path = found.as_str();
    let bytes = bald_args_script_files::read_aux_file::<9>(aux_files, root, path, aux_hash)
        .map_err(|error| io_context_message(error, format!("cannot read dynamic list {path}")))?;
    list.get_or_insert_with(Default::default)
        .add_bytes_for(&bytes, lld)
        .map_err(|error| boundary_context_message(error, path.to_string()))?;
    Ok(())
}
/// Preserve repeated --defsym assignments; unique definitions keep direct routes.
pub fn ordered_defsym_assignments(
    sections: &mut Option<Sections>,
    state: &mut bald_args_state::ElfDynamicState,
    relocatable: bool,
    lld: bool,
) -> Result<bool> {
    bald_args_defsym_order::ordered::ordered_defsym_assignments(sections, state, relocatable, lld)
}
/// Parse complex --defsym expressions as assignments outside SECTIONS.
/// Constants become absolute values; aliases wait until script symbols settle.
/// Return whether these assignments are the complete script.
pub fn add_defsym_assignments(
    sections: &mut Option<bald_script_sections::Sections>,
    exprs: &[(String, String)],
    defsyms: &mut Vec<(String, u64)>,
    aliases: &mut Vec<(String, String)>,
    _relocatable: bool,
    lld: bool,
) -> Result<bool> {
    let mut assigns = Vec::new();
    for (name, text) in exprs {
        let expr = bald_script::parse_expression_for(text, lld)
            .map_err(|error| boundary_context_message(error, format!("--defsym {name}={text}")))?;
        if let Expr::Num(value) = expr {
            defsyms.push((name.clone(), value));
        } else {
            assigns.push((name.clone(), bald_args_defsym_lex::command_line(expr, lld)));
        }
    }
    let mut assigned: Vec<Vec<u8>> = (sections.iter())
        .flat_map(|sections| sections.symbols())
        .map(|(name, _, _)| name.to_vec())
        .chain(assigns.iter().map(|(name, _)| name.as_bytes().to_vec()))
        .collect();
    while let Some(at) = (aliases.iter()).position(|(_, target)| assigned.iter().any(|name| name == target.as_bytes()))
    {
        let (name, target) = aliases.remove(at);
        assigned.push(name.as_bytes().to_vec());
        assigns.push((name, Expr::Sym(target.into())));
    }
    let assigns = (assigns.into_iter())
        .map(|(name, expr)| Assign {
            wrapped_name: None,
            id: AssignId::from_u32(0),
            name: name.into(),
            expr,
            overlay_boundary: false,
            provide: false,
            hidden: false,
        })
        .collect();
    let synthetic = append_assignments(sections, assigns);
    if lld && let Some(sections) = sections {
        for (name, _) in exprs {
            sections.cli_defined.insert(name.as_bytes());
        }
    }
    Ok(synthetic)
}
/// Apply input scripts' ENTRY, EXTERN and assignment directives to link options.
/// A plain GROUP script, such as libc.so, costs no copy.
pub fn implicit_script_args<'view, 'arg>(
    args: &bald_args_elf::LinkArgs<'view, 'arg>,
    scripts: &mut Vec<bald_input_script::ImplicitScript>,
) -> Result<Option<(std::borrow::Cow<'view, bald_args_common::CommonArgs<'arg>>, bald_args_elf::ElfArgs)>> {
    let replay = implicit_replay(args.common, args.elf, scripts)?;
    implicit_script_args_for(args.common, args.elf, scripts, replay)
}
/// Bind invocation-owned layouts without copying immutable argument groups.
/// Other directives retain the complete owned replay and its validation.
pub fn implicit_script_args_mut<'view, 'arg>(
    common: &'view bald_args_common::CommonArgs<'arg>,
    elf: &mut bald_args_elf::ElfArgs,
    scripts: &mut Vec<bald_input_script::ImplicitScript>,
) -> Result<Option<(std::borrow::Cow<'view, bald_args_common::CommonArgs<'arg>>, bald_args_elf::ElfArgs)>> {
    let replay = implicit_replay(common, elf, scripts)?;
    if matches!(replay, Replay::Bindings) {
        bind_implicit_inputs(elf, scripts);
        return Ok(None);
    }
    implicit_script_args_for(common, elf, scripts, replay)
}
fn bind_implicit_inputs(elf: &mut bald_args_elf::ElfArgs, scripts: &mut Vec<bald_input_script::ImplicitScript>) {
    if let Some(bindings) = std::mem::take(scripts).into_iter().filter_map(|script| script.bindings).last()
        && let Some(sections) = &mut elf.script.script_sections
    {
        bald_input_script::registration::bind_sections(std::sync::Arc::make_mut(sections), &bindings);
    }
}
fn implicit_replay(
    common: &bald_args_common::CommonArgs<'_>,
    elf: &bald_args_elf::ElfArgs,
    scripts: &mut Vec<bald_input_script::ImplicitScript>,
) -> Result<Replay> {
    scripts.retain(bald_input_script::ImplicitScript::has_directives);
    if scripts.is_empty()
        && !elf.script.cli_script_order.as_ref().is_some_and(|order| {
            !elf.linking.ld_lld && order.original_sections.is_some()
                || order.events.iter().any(|(_, event)| {
                    matches!(event, bald_input_script::CliScriptEvent::Frozen(_))
                        || order.original_sections.is_some()
                            && matches!(event, bald_input_script::CliScriptEvent::Defsym(_))
                })
        })
    {
        return Ok(Replay::None);
    }
    bald_args_implicit_directives::replay(common, elf, scripts)
}
fn implicit_script_args_for<'view, 'arg>(
    common: &'view bald_args_common::CommonArgs<'arg>,
    elf: &bald_args_elf::ElfArgs,
    scripts: &mut Vec<bald_input_script::ImplicitScript>,
    replay: Replay,
) -> Result<Option<(std::borrow::Cow<'view, bald_args_common::CommonArgs<'arg>>, bald_args_elf::ElfArgs)>> {
    match replay {
        Replay::None => {
            scripts.clear();
            return Ok(None);
        }
        Replay::Bindings => {
            let mut elf = elf.clone();
            bind_implicit_inputs(&mut elf, scripts);
            return Ok(Some((std::borrow::Cow::Borrowed(common), elf)));
        }
        Replay::Directives => {}
    }
    let (mut common, mut elf) = (common.clone(), elf.clone());
    bald_args_implicit_directives::prepare_formats(&mut elf, scripts);
    apply_implicit_scripts(&mut common, &mut elf, std::mem::take(scripts))?;
    Ok(Some((std::borrow::Cow::Owned(common), elf)))
}
/// Apply what linker scripts read as input files asked of the link, in
/// link order, as ld applies an implicit script when it loads it: ENTRY
/// (unless `-e` named the entry), EXTERN as `-u`, and the assignments as
/// top-level script assignments — `--defsym`'s, with PROVIDE and HIDDEN.
/// A `-r` link takes constants only, as numeric `--defsym`s.
#[expect(clippy::wildcard_enum_match_arm)]
pub fn apply_implicit_scripts(
    common: &mut bald_args_common::CommonArgs<'_>,
    elf: &mut bald_args_elf::ElfArgs,
    mut scripts: Vec<bald_input_script::ImplicitScript>,
) -> Result<()> {
    scripts.sort_by_key(|script| script.position);
    let entry_position =
        elf.script.cli_script_order.as_ref().and_then(|order| order.entry_position).unwrap_or_default();
    let ordered = bald_args_defsym_order::implicit::prepare(elf, &scripts)?;
    bald_args_implicit_directives::select_entry(common, elf, &mut scripts, entry_position);
    let mut provides = (!elf.linking.ld_lld).then(bald_input_script::provide::Capture::default);
    let mut assigns = Vec::new();
    let mut literal_bindings = None;
    let wrap = elf.dynamic.wrap.clone();
    let mut format_selected = false;
    for mut script in scripts {
        if let Some(bindings) = script.bindings.take() {
            literal_bindings = Some(bindings);
        }
        bald_args_implicit_directives::apply(common, elf, &mut script, &mut format_selected)?;
        if elf.linking.ld_lld {
            let reads = &mut elf.dynamic.wrap_script_reads;
            bald_script_wrap::roots::original_implicit(&script, &wrap, reads);
        }
        bald_script_wrap::rename_implicit_for(&mut script, &wrap, elf.linking.ld_lld);
        if !elf.linking.ld_lld {
            bald_input_script::opening::record(&mut elf.script.cli_script_order, &script);
        }
        if let Some(layout) = script.sections.take() {
            if let Some(capture) = &mut provides {
                capture.layout(elf.script.script_sections.as_deref(), elf.script.defsyms_only, &layout, &script);
            }
            replace_layout(elf, common, layout);
        }
        if !common.relocatable
            && let Some(capture) = &mut provides
        {
            capture.pending(assigns.len(), &script);
        }
        if elf.linking.ld_lld {
            elf.dynamic.undefined.extend(script.externs);
        }
        if !common.relocatable {
            assigns.extend(script.assignments);
            continue;
        }
        for mut assign in script.assignments {
            let path = &script.path;
            let folded = bald_script_fold::fold_constants_for(
                std::mem::replace(&mut assign.expr, Expr::Num(0)),
                elf.linking.ld_lld,
            )
            .map_err(bald_error_core::Error::into_anyhow)?;
            match folded {
                Expr::Num(value) if !assign.provide && !assign.hidden => {
                    bald_args_defsym_order::implicit_constant(assign, value, &mut elf.dynamic.defsyms, &mut assigns);
                }
                _ => {
                    return Err(message(format!(
                        "{path}: `{}`: a -r link takes only constant assignments from \
                     an implicit linker script",
                        assign.name
                    )));
                }
            }
        }
    }
    if let Some(capture) = &mut provides {
        capture.before_append(elf.script.script_sections.as_deref());
    }
    let missing = elf.script.script_sections.is_none();
    if !missing || !assigns.is_empty() || ordered.is_some() {
        let synthetic = missing && assigns.is_empty();
        elf.script.defsyms_only |= missing;
        let defsyms_only = elf.script.defsyms_only;
        let shared = elf.output_kind.is_shared();
        Configured::replay(elf, common.image_base, |layout, dynamic, order| {
            bald_args_defsym_order::append_to(layout, assigns);
            let aliases = bald_args_script_aliases::implicit_assignments(Some(layout), &mut dynamic.defsym_aliases);
            bald_args_defsym_order::append_to(layout, aliases);
            if layout.lld && defsyms_only {
                let end = layout.commands().len();
                for insert in layout.inserts.iter_mut().filter(|insert| insert.anchor().is_none()) {
                    insert.commands.end = end;
                }
            }
            layout.default_bounds_provided = shared;
            layout.default_precedes |= defsyms_only && !layout.lld;
            if let Some(ordered) = ordered {
                bald_args_defsym_order::implicit::finish(layout, dynamic, order, ordered, synthetic);
            }
        })
        .install(elf);
    }
    if let Some(capture) = provides {
        // Replay assigned final IDs; INSERT may now prune inactive duplicates.
        // Keep their opening observations even when their AST nodes disappear.
        capture.finish(elf.script.script_sections.as_deref(), &mut elf.script.cli_script_order)?;
    }
    if let Some(layout) = elf.script.script_sections.as_mut().map(std::sync::Arc::make_mut) {
        // Argument-order replay must finish before these ranges move.
        if !layout.lld && layout.default_precedes && layout.inserts.iter().any(|i| i.anchor().is_some()) {
            bald_script_inserts::default_prefix::apply(layout)?;
        } else if layout.pending_inserts {
            bald_script_inserts::apply(layout)?;
        }
        layout.pending_inserts = false;
    }
    if let (Some(bindings), Some(sections)) = (literal_bindings, &mut elf.script.script_sections) {
        bald_input_script::registration::bind_sections(std::sync::Arc::make_mut(sections), &bindings);
    }
    Ok(())
}
/// GNU appends positional SECTIONS after its default script, retaining the tail cursor.
/// LLD applies the positional layout as `-T`.
fn replace_layout(elf: &mut bald_args_elf::ElfArgs, common: &bald_args_common::CommonArgs<'_>, mut layout: Sections) {
    let previous = elf.script.script_sections.take();
    let explicit = previous.is_some() && !elf.script.defsyms_only;
    if let Some(previous) = previous {
        let mut previous = std::sync::Arc::unwrap_or_clone(previous);
        if explicit {
            // A later LLD layout replaces an assignments-only script's built-in anchor.
            if elf.linking.ld_lld
                && previous.regions().is_empty()
                && previous.phdrs().is_empty()
                && previous
                    .commands()
                    .iter()
                    .all(|command| matches!(command, Command::Assign(assign) if !assign.is_dot()))
            {
                previous.inserts.retain(|insert| insert.anchor().is_some());
            }
            // LLD runs an OVERWRITE_SECTIONS-only script's descriptions before
            // any INSERT, wherever either came from: the layout stays the default.
            let anchored = |s: &Sections| s.inserts.iter().any(|insert| insert.anchor().is_some());
            let overwrite = |s: &Sections, other: &Sections| s.lld && s.default_precedes && anchored(other);
            let full = (previous.insert().is_none() || layout.insert().is_none())
                && !overwrite(&previous, &layout)
                && !overwrite(&layout, &previous);
            let gnu_prefix = !elf.linking.ld_lld && previous.inserts.is_empty();
            layout = bald_script_append::append(previous, layout);
            if gnu_prefix && let Some(first) = layout.inserts.first_mut() {
                first.commands.start = 0;
            }
            // Appending another implicit GNU script must keep the empty
            // insert that anchors all of them after the built-in layout.
            if full && !layout.default_precedes {
                layout.pending_inserts = true;
            }
        } else {
            let assigns = previous
                .commands()
                .iter()
                .filter_map(|command| match command {
                    Command::Assign(assign) => Some(assign.clone()),
                    Command::Output(_) | Command::Discard(_) | Command::Assert(..) => None,
                })
                .collect();
            bald_args_defsym_order::append_to(&mut layout, assigns);
        }
    }
    elf.script.defsyms_only = false;
    // GNU splices a script without output descriptions in at its input,
    // ahead of the default script's, so its INSERTs move it as `-T`'s do.
    let spliced = layout.inserts.iter().any(|insert| insert.anchor().is_some())
        && layout.commands().iter().all(|command| matches!(command, Command::Assign(_) | Command::Assert(..)));
    if !elf.linking.ld_lld && !explicit && !spliced {
        layout.default_precedes = true;
        layout.common_before_default = elf.output_kind.is_relocatable();
    }
    if !elf.linking.ld_lld && layout.inserts.is_empty() && layout.default_precedes {
        layout.inserts.push(bald_script_decls::Insert::after_last(0..layout.commands().len()));
    }
    if elf.linking.orphan_handling == bald_args_elf::OrphanHandling::Discard {
        layout.set_discard_orphans();
    }
    layout.lld = elf.linking.ld_lld;
    layout.default_bounds_provided = elf.output_kind.is_shared();
    if let order @ (bald_args_elf::SectionOrder::SortByName | bald_args_elf::SectionOrder::SortByAlignment) =
        &elf.layout.section_order
    {
        bald_script_sort_section::apply(&mut layout, *order == bald_args_elf::SectionOrder::SortByAlignment);
    }
    Configured::new(layout, elf, common.image_base).install(elf);
}
/// Load the files the `-T` script's input descriptions name literally.
pub fn load_script_named_files(state: &mut bald_args_state::ParseState<'_>) -> Result<()> {
    if state.common.mode.lld() {
        return Ok(());
    }
    state.script.literal_input_mode = Some(state.input.named_file_position(0));
    let Some(sections) = (state.script.script_sections.as_mut()).filter(|_| !state.script.defsyms_only) else {
        return Ok(());
    };
    let position = state.input.named_file_position((state.script.script_position).unwrap_or(state.input.inputs.len()));
    let search = bald_args_script_files::named::Search {
        lib_dirs: &state.input.lib_dirs,
        sysroot: state.elf_link.args.sysroot.as_deref(),
        root: state.common.args.chroot.as_deref(),
    };
    bald_args_script_files::named::load_first(
        position,
        sections,
        &mut state.input.inputs,
        search,
        &mut state.common.aux_hash,
    )
}
/// The whole command line's addresses, for the script it ended with.
pub fn apply_address_overrides(state: &mut bald_args_state::ParseState<'_>) {
    if let Some(sections) = state.script.script_sections.as_mut() {
        if state.common.mode.lld() && state.script.defsyms_only {
            let end = sections.commands().len();
            if let [insert] = sections.inserts.as_mut_slice()
                && insert.anchor().is_none()
            {
                insert.commands.end = end;
            }
        }
        configured::apply_parsed(sections, &state.elf_link, &state.elf_layout, &state.common);
    }
}
/// `-Ttext=` and its kin place their section in a script's layout too, as
/// ld's address statements do, and name a segment `SEGMENT_START` reads;
/// `-Ttext-segment=` is that segment for "text-segment", and
/// `-Trodata-segment=`/`-Tldata-segment=` for theirs.
fn set_address_overrides(
    sections: &mut bald_script_sections::Sections,
    starts: &[(String, u64)],
    image_base: Option<u64>,
    control: &bald_layout_control::LayoutControl,
) {
    let named = [
        ("text-segment", image_base),
        ("rodata-segment", control.rodata_segment),
        ("ldata-segment", control.ldata_segment),
    ];
    let short = ["text", "data", "bss"]
        .into_iter()
        .zip(control.short_segment_starts)
        .filter_map(|(name, address)| address.map(|address| (name.to_owned(), address)));
    let segments = starts
        .iter()
        .filter(|_| control.ld_lld)
        .filter(|(name, _)| matches!(name.as_str(), ".text" | ".data" | ".bss"))
        .map(|(name, address)| (name[1..].to_string(), *address))
        .chain(short)
        .chain((named.into_iter()).filter_map(|(name, address)| Some((name.to_string(), address?))))
        .collect();
    sections.set_overrides(bald_script_decls::AddressOverrides {
        sections: bald_args_script_aliases::section_overrides(sections, starts),
        segments,
    });
}
pub fn expand_sysroot_inputs(inputs: &mut [Input<'_>], sysroot: Option<&Path>) {
    for input in inputs {
        if let InputKind::File(path) = &mut input.kind
            && (path.starts_with('=') || path.starts_with("$SYSROOT") || path.starts_with("${SYSROOT}"))
        {
            let value = bald_args_values::expand_sysroot_path(Path::new(path.as_ref()), sysroot);
            *path = value.to_string_lossy().into_owned().into();
        } else if let InputKind::Lib(name) = &mut input.kind
            && (name.starts_with('=') || name.starts_with("$SYSROOT"))
        {
            // GNU ld prefixes the sysroot to `-l=NAME` as to any input name.
            *name = bald_args_values::expand_sysroot_path(Path::new(name.as_str()), sysroot).to_string_lossy().into();
        }
    }
}
/// Class definitions may be referenced by a later explicit script.
pub fn validate_classes(sections: Option<&Sections>) -> Result<()> {
    if let Some(classes) = sections.and_then(|s| s.classes.as_deref())
        && let Some((name, _)) = classes.iter().find(|(_, class)| !class.used)
    {
        return Err(message(format!("section class '{name}' is unreferenced")));
    }
    Ok(())
}

pub struct SectionOrderingFile {
    pub lines: Vec<Vec<u8>>,
    pub script: Option<Box<Sections>>,
}
/// GNU 2.44 accepts output-section script fragments; gold and LLD use line lists.
pub fn read_section_ordering(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    aux_hash: &mut u64,
    lld: bool,
) -> Result<SectionOrderingFile> {
    let lines = read_symbol_list(aux_files, root, path, aux_hash, false)?;
    if lld {
        return Ok(SectionOrderingFile { lines, script: None });
    }
    let text = std::fs::read(chroot(root, path))?;
    // Retain gold's longstanding line-list extension when no script body occurs.
    if !text.contains(&b'{') {
        return Ok(SectionOrderingFile { lines, script: None });
    }
    let mut wrapped = b"SECTIONS { ".to_vec();
    wrapped.extend_from_slice(&text);
    wrapped.extend_from_slice(b" }");
    let script = bald_script_parse::parse_linking_bytes_for(&wrapped, None, false, false)?;
    Ok(SectionOrderingFile { lines: Vec::new(), script: script.sections.map(Box::new) })
}
