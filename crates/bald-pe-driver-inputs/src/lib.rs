//! How a PE link's command-line inputs are deduplicated, expanded and ordered.
use anyhow::{Context, Result};
use bald_coff_archive as coff_archive;
use bstr::BString;
use std::path::PathBuf;

/// How a command-line input takes part in the link.
#[derive(Clone, Copy, Default)]
pub struct InputMode {
    pub binary: bool,
    pub group: u32,
    /// `/WHOLEARCHIVE`: every member of the library is linked.
    pub whole: bool,
    /// `/START-LIB`: extract this object lazily.
    pub lazy: bool,
}

/// Deduplicate objects; an eager occurrence promotes an earlier lazy one.
pub fn deduplicate_objects(
    par: &bald_par::Par,
    paths: &mut Vec<PathBuf>,
    data: &mut Vec<&[u8]>,
    modes: &mut Vec<InputMode>,
    duplicates: &[(usize, usize)],
) -> rustc_hash::FxHashMap<usize, usize> {
    let aliases = bald_pe_input_policy::identity_aliases(par, paths, data);
    let extra = aliases.duplicates;
    if duplicates.is_empty() && extra.is_empty() {
        return aliases.contents;
    }
    let mut keep = vec![true; paths.len()];
    for &(first, again) in duplicates.iter().chain(&extra) {
        {
            modes[first].whole |= modes[again].whole;
            keep[again] = false;
            modes[first].lazy &= modes[again].lazy;
        }
    }
    let mut at = 0;
    paths.retain(|_| {
        let yes = keep[at];
        at += 1;
        yes
    });
    at = 0;
    data.retain(|_| {
        let yes = keep[at];
        at += 1;
        yes
    });
    at = 0;
    modes.retain(|_| {
        let yes = keep[at];
        at += 1;
        yes
    });
    aliases.contents
}

/// A whole-archive member is eager even inside /start-lib.
struct WholeMember<'a> {
    path: PathBuf,
    bytes: &'a [u8],
}

impl<'a> WholeMember<'a> {
    #[inline]
    fn insert(self, paths: &mut Vec<PathBuf>, datas: &mut Vec<&'a [u8]>, lazy: &mut Vec<bool>) {
        paths.push(self.path);
        datas.push(self.bytes);
        lazy.push(false);
    }
}

/// Expand whole archives into eager inputs, imports and resources.
pub fn expand_whole_archives<'a>(
    par: &bald_par::Par,
    paths: &mut Vec<PathBuf>,
    datas: &mut Vec<&'a [u8]>,
    modes: Vec<InputMode>,
    (origins, groups, bitcode): (
        &mut rustc_hash::FxHashMap<PathBuf, u32>,
        &mut rustc_hash::FxHashMap<usize, u32>,
        &mut coff_archive::BitcodeMembers,
    ),
    resources: &mut Vec<(PathBuf, &'a [u8])>,
    mut load_thin: impl FnMut(&std::path::Path) -> Result<&'a [u8]>,
) -> Result<(Vec<bool>, Vec<coff_archive::ShortImport>)> {
    let mut out_paths = Vec::with_capacity(paths.len());
    let mut out_datas = Vec::with_capacity(datas.len());
    let mut lazy = Vec::with_capacity(paths.len());
    let mut whole_imports = Vec::new();
    let mut loaded = rustc_hash::FxHashMap::default();
    for ((path, data), mode) in paths.drain(..).zip(datas.drain(..)).zip(modes) {
        if mode.whole && coff_archive::is_archive(data) {
            let archive = coff_archive::Archive::parse(par, data)
                .with_context(|| format!("cannot read archive {}", path.display()))?;
            let imports = archive.members.iter().any(|(_, member)| matches!(member, coff_archive::Member::Import(_)));
            for ((offset, member), name) in archive.members.iter().zip(&archive.names) {
                let bytes = match member {
                    // The link writes its own import directory.
                    coff_archive::Member::Coff(bytes) if imports && import_helper(bytes) => {
                        continue;
                    }
                    coff_archive::Member::Coff(bytes) => *bytes,
                    coff_archive::Member::Thin(name) => {
                        let bytes = load_thin(&path.parent().unwrap_or_else(|| std::path::Path::new(".")).join(name))?;
                        if !coff_archive::is_short_import(bytes) {
                            bytes
                        } else {
                            // A short import file, which loads as the same
                            // member stored inline would.
                            let mut import = coff_archive::parse_short_import(bytes)?;
                            import.library = bald_input_file_name::of_path(&path).into_owned();
                            import.member = (out_paths.len(), *offset);
                            whole_imports.push(import);
                            continue;
                        }
                    }
                    coff_archive::Member::Import(import) => {
                        let mut import = coff_archive::parse_short_import(import)?;
                        import.library = bald_input_file_name::of_path(&path).into_owned();
                        import.member = (out_paths.len(), *offset);
                        whole_imports.push(import);
                        continue;
                    }
                    coff_archive::Member::Meta => continue,
                };
                let mut member_path = path.as_os_str().to_owned();
                member_path.push("(");
                member_path.push(bald_input_file_name::path(name).as_os_str());
                member_path.push(")");
                let member_path = PathBuf::from(member_path);
                if bald_coff::is_resource(bytes) {
                    resources.push((member_path, bytes));
                    continue;
                }
                if mode.group != 0 {
                    groups.insert(out_paths.len(), mode.group);
                }
                if bald_llvm_lto::is_bitcode(bytes) {
                    let member = coff_archive::BitcodeMember::from_archive(&path, data, *offset)?;
                    bitcode.insert((bytes.as_ptr() as usize, bytes.len()), member);
                }
                origins.insert(member_path.clone(), u32::try_from(bald_input_file_name::of_path(&path).len())?);
                WholeMember { path: member_path, bytes }.insert(&mut out_paths, &mut out_datas, &mut lazy);
            }
            // The archive itself, under no name: all it has is loaded.
            origins.insert(path.clone(), 0);
            loaded.insert(path.clone(), data.as_ptr());
        }
        if mode.group != 0 {
            groups.insert(out_paths.len(), mode.group);
        }
        out_paths.push(path);
        out_datas.push(data);
        lazy.push(mode.lazy);
    }
    // `/LTCG` splits a library that has `/GL` members in two of the same name:
    // the members C2 chose, loaded whole, and the other native ones to search.
    if !loaded.is_empty() {
        for (path, data) in out_paths.iter().zip(&out_datas) {
            if loaded.get(path).is_some_and(|&whole| whole != data.as_ptr()) {
                origins.remove(path);
            }
        }
    }
    *paths = out_paths;
    *datas = out_datas;
    Ok((lazy, whole_imports))
}

/// Diagnose duplicate eagerly loaded short-import definitions. /FORCE keeps
/// the first and reports the duplicates even if their chunks are collected.
pub fn unique_whole_imports(
    imports: &mut Vec<coff_archive::ShortImport>,
    (allow, warn): (bool, bool),
    warnings: &mut Vec<bald_pe_warning::Warning>,
) -> Result<()> {
    let mut names = rustc_hash::FxHashSet::default();
    let mut duplicate = None;
    imports.retain(|import| {
        let slot = BString::from(bstr::concat([b"__imp_".as_slice(), import.name.as_slice()]));
        let public = import.import_type != coff_archive::IMPORT_TYPE_DATA;
        let fresh = (!public || !names.contains(&import.name)) && !names.contains(&slot);
        if fresh {
            if public {
                names.insert(import.name.clone());
            }
            names.insert(slot);
        }
        if !fresh {
            let message = format!("duplicate import symbol `{}` in {}", import.name, import.library);
            if warn {
                warnings.push(message.into());
            } else if !allow {
                duplicate.get_or_insert(message);
            }
        }
        fresh
    });
    if let Some(message) = duplicate {
        anyhow::bail!(message);
    }
    Ok(())
}

/// Whether a member defines only an import library's helper names: its
/// `__IMPORT_DESCRIPTOR_<dll>`, `__NULL_IMPORT_DESCRIPTOR` or
/// `<dll>_NULL_THUNK_DATA`. The descriptor refers to the `.idata$4` and
/// `.idata$5` tables by section symbols nothing defines.
fn import_helper(bytes: &[u8]) -> bool {
    let Ok(object) = bald_coff::CoffObject::parse("", bytes) else {
        return false;
    };
    let mut defined = object
        .symbols
        .iter()
        .filter(|s| s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0)
        .map(|s| object.symbol_name(&s))
        .peekable();
    defined.peek().is_some()
        && defined.all(|name| {
            name.starts_with(b"__IMPORT_DESCRIPTOR_")
                || name == b"__NULL_IMPORT_DESCRIPTOR"
                || name.ends_with(b"_NULL_THUNK_DATA")
        })
}

/// GNU ld roots every `-u` definition for --gc-sections. LLD's MinGW
/// driver passes `-u` as /includeoptional, which roots library members only.
/// A name is paired with `true` when a plain object defines it: lld-link's
/// /INCLUDEGLOB roots such a definition as /INCLUDE does.
/// With `auto_import`, a library's `__imp_x` also provides GNU ld's `-u x`.
#[inline(always)]
pub fn driver_optional_includes<'a>(
    par: &bald_par::Par,
    (lld, auto_import): (bool, bool),
    requested: &'a [String],
    undefined: impl Iterator<Item = &'a [u8]>,
    globs: &[String],
    datas: &[&[u8]],
) -> Result<Vec<(Vec<u8>, bool)>> {
    let optional: Vec<&[u8]> = requested.iter().map(String::as_bytes).chain(undefined).collect();
    let object_roots = if lld { &[][..] } else { &optional[requested.len()..] };
    optional_roots(par, (&optional, object_roots, auto_import && !lld), globs, datas)
}

/// Names defined by a library or matched by `/INCLUDEGLOB`, and the
/// `object_roots` (GNU ld's `-u`) that a plain object defines.
pub fn optional_includes(
    par: &bald_par::Par,
    (optional, object_roots): (&[&[u8]], &[&[u8]]),
    globs: &[String],
    datas: &[&[u8]],
) -> Result<Vec<Vec<u8>>> {
    Ok(optional_roots(par, (optional, object_roots, false), globs, datas)?.into_iter().map(|(name, _)| name).collect())
}

fn optional_roots(
    par: &bald_par::Par,
    (optional, object_roots, slots): (&[&[u8]], &[&[u8]], bool),
    globs: &[String],
    datas: &[&[u8]],
) -> Result<Vec<(Vec<u8>, bool)>> {
    if optional.is_empty() && globs.is_empty() {
        return Ok(Vec::new());
    }
    let patterns: Vec<_> = globs.iter().map(|glob| bald_symbol_pattern::Pattern::parse(glob)).collect();
    let patterns = bald_version_wildcards::rules::Rules::last(&patterns);
    // A default library can have hundreds of thousands of names. Only
    // track the exact requests, in addition to actual pattern matches.
    let mut library: rustc_hash::FxHashMap<_, _> = optional.iter().map(|&name| (name, false)).collect();
    let mut matched = Vec::new();
    let mut seen = rustc_hash::FxHashMap::<Vec<u8>, usize>::default();
    // Many `-u` names are looked up rather than compared one by one.
    let many_roots: Option<rustc_hash::FxHashSet<&[u8]>> =
        (object_roots.len() > 16).then(|| object_roots.iter().copied().collect());
    let is_root = |name: &[u8]| match &many_roots {
        Some(roots) => roots.contains(name),
        None => object_roots.contains(&name),
    };
    // An object's definition wins over a library's, wherever the library is.
    let mut consider = |name: &[u8], root: bool, object: bool, matched: &mut Vec<(Vec<u8>, bool)>| {
        if root || patterns.matches(name) {
            match seen.entry(name.to_vec()) {
                std::collections::hash_map::Entry::Occupied(at) => matched[*at.get()].1 |= object,
                std::collections::hash_map::Entry::Vacant(at) => {
                    at.insert(matched.len());
                    matched.push((name.to_vec(), object));
                }
            }
        }
    };
    for data in datas {
        if coff_archive::is_archive(data) {
            for (name, _) in coff_archive::Archive::parse(par, data)?.index {
                if let Some(found) = library.get_mut(name) {
                    *found = true;
                }
                if slots && let Some(found) = name.strip_prefix(b"__imp_").and_then(|name| library.get_mut(name)) {
                    *found = true;
                }
                consider(name, false, false, &mut matched);
            }
        } else if (!globs.is_empty() || !object_roots.is_empty())
            && bald_coff::is_coff(data)
            && let Ok(object) = bald_coff::CoffObject::parse("", data)
        {
            for symbol in object.symbols.iter() {
                if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0 {
                    let name = object.symbol_name(&symbol);
                    consider(name, is_root(name), true, &mut matched);
                }
            }
        }
    }
    let mut includes: Vec<(Vec<u8>, bool)> =
        optional.iter().copied().filter(|name| library[*name]).map(|name| (name.to_vec(), false)).collect();
    includes.extend(matched);
    Ok(includes)
}

/// Search default archives added by the eager pass or by a member's
/// directives. A request can be the only reason to select a /GL member.
/// Only the newly appended library slots need to be inspected.
pub struct DefaultIncludes<'a> {
    names: &'a [String],
    globs: &'a [String],
    scanned: usize,
}

impl<'a> DefaultIncludes<'a> {
    pub fn new(names: &'a [String], globs: &'a [String]) -> Self {
        Self { names, globs, scanned: 0 }
    }

    #[inline]
    pub fn extend(
        &mut self,
        par: &bald_par::Par,
        data: &[&[u8]],
        requests: &[(usize, String)],
        roots: &mut Vec<Vec<u8>>,
    ) -> Result<()> {
        if requests.len() <= self.scanned || (self.names.is_empty() && self.globs.is_empty()) {
            return Ok(());
        }
        let mut libraries = Vec::new();
        for &(slot, _) in &requests[self.scanned..] {
            let &bytes = data.get(slot).context("missing default library input")?;
            if coff_archive::is_archive(bytes) {
                libraries.push(bytes);
            }
        }
        self.scanned = requests.len();
        for (name, _) in
            driver_optional_includes(par, (true, false), self.names, std::iter::empty(), self.globs, &libraries)?
        {
            roots.push(name);
        }
        Ok(())
    }
}

/// Optional requests that selected a definition become strong GC roots.
/// Requests already satisfied before optional extraction remain optional.
/// Missing requests must never become unresolved strong references.
pub fn retain_optional_definitions<'a, 'root>(
    context: &bald_input_load::InputContext<'a>,
    objects: &mut Vec<bald_coff::CoffObject<'a>>,
    imports: &[coff_archive::ShortImport],
    optional: impl IntoIterator<Item = &'root Vec<u8>> + Copy,
) -> Result<()> {
    if optional.into_iter().next().is_none() {
        return Ok(());
    }
    let Some(machine) =
        objects.first().map(|object| object.header.machine).or_else(|| imports.first().map(|i| i.machine))
    else {
        return Ok(());
    };
    let imported: rustc_hash::FxHashSet<Vec<u8>> = imports
        .iter()
        .flat_map(|import| {
            [
                Some([b"__imp_".as_slice(), import.name.as_slice()].concat()),
                (import.import_type == coff_archive::IMPORT_TYPE_CODE).then(|| import.name.to_vec()),
            ]
            .into_iter()
            .flatten()
        })
        .collect();
    // Imports already provide their GC roots without visiting native symbols.
    let requested: rustc_hash::FxHashSet<&[u8]> =
        optional.into_iter().map(Vec::as_slice).filter(|name| !imported.contains(*name)).collect();
    let native: rustc_hash::FxHashSet<&[u8]> = if requested.is_empty() {
        Default::default()
    } else {
        objects
            .iter()
            .flat_map(|object| {
                let requested = &requested;
                object.symbols.iter().filter_map(move |symbol| {
                    (symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                        && (symbol.section_number != 0 || symbol.value != 0))
                        .then(|| object.symbol_name(&symbol))
                        .filter(|name| requested.contains(*name))
                })
            })
            .collect()
    };
    let directives: Vec<_> = optional
        .into_iter()
        .filter(|name| imported.contains(name.as_slice()) || native.contains(name.as_slice()))
        .map(|name| bald_coff_directive_option::DirectiveOption::Include.spell(name))
        .collect();
    if !directives.is_empty() {
        let bytes = bald_pe_driver_directives::object_bytes(machine, directives.iter().map(Vec::as_slice))?;
        let bytes = context.storage().retain(bytes).as_slice();
        // A leading command-line object remains outside PDB compilands.
        objects.insert(0, bald_coff::CoffObject::parse(bald_coff_types::SyntheticObject::CommandLine.name(), bytes)?);
    }
    Ok(())
}

/// Probe named inputs in parallel before searching library paths.
pub fn file_probe<'i, 'arg, 'c, 'link>(
    par: &bald_par::Par,
    inputs: &'i [bald_args_common::Input<'arg>],
    prefetch: bool,
    context: &'c bald_input_load::InputContext<'link>,
) -> impl Fn(&std::path::Path) -> bool + use<'i, 'arg, 'c, 'link> {
    use bald_args_common::InputKind;
    use bald_input_probe::HashedPath;
    use rayon::iter::ParallelIterator as _;
    let present: rustc_hash::FxHashSet<HashedPath<'_>> = par
        .iter(inputs)
        .filter(|_| prefetch)
        .filter_map(|input| match &input.kind {
            InputKind::File(path) => Some(std::path::Path::new(path.as_ref())),
            InputKind::ScriptFile(file) => Some(file.path.as_path()),
            InputKind::NativeFile(path) => Some(path.as_path()),
            InputKind::Lib(_) | InputKind::Framework(_) => None,
        })
        .filter(|path| bald_input_probe::plain_is_file(&context.resolve(path)))
        .map(HashedPath::new)
        .collect();
    move |path| {
        if present.contains(&HashedPath::new(path)) || bald_input_probe::plain_is_file(&context.resolve(path)) {
            return true;
        }
        // The cache checks this logical path under the same root.
        bald_input_cache_state::note_miss(context.cache_recorder(), path);
        false
    }
}

/// The error for an input that cannot be opened. Like lld-link, name every
/// other one that cannot be either.
#[cold]
pub fn unopened(
    error: anyhow::Error,
    paths: &[std::path::PathBuf],
    context: &bald_input_load::InputContext<'_>,
    error_limit: (usize, bool),
) -> anyhow::Error {
    let mut seen = rustc_hash::FxHashSet::default();
    let missing: Vec<String> = paths
        .iter()
        .filter(|path| seen.insert(*path))
        .filter_map(|path| {
            let cause = context.resolve(path).metadata().err()?;
            Some(format!("cannot open {}: {cause}", path.display()))
        })
        .collect();
    if missing.len() < 2 {
        return error;
    }
    let kind = bald_error::category_in(&error).unwrap_or(bald_error_core::ErrorKind::Environment);
    bald_error::message(kind, bald_pe_locations::limited(missing, error_limit)).into()
}

pub fn mode(input: &bald_args_common::Input<'_>, whole_all: bool) -> InputMode {
    InputMode { binary: input.binary, group: input.group, whole: input.whole_archive || whole_all, lazy: input.lazy }
}

/// Native inputs selected before codegen, its output, then members generated references loaded.
pub fn order_lto_objects<T: Clone>(objects: &mut Vec<T>, kind: impl Fn(&T) -> u8) {
    let mut generated = Vec::new();
    let mut after = Vec::new();
    objects.retain(|object| match kind(object) {
        1 => {
            generated.push(object.clone());
            false
        }
        2 => {
            after.push(object.clone());
            false
        }
        _ => true,
    });
    objects.extend(generated);
    objects.extend(after);
}
