use bald_args_common::InputKind;
use bald_args_types::Args;
use bald_input_load::InputContext;
use bald_output_io::OutputTransaction;
use std::path::{Path, PathBuf};

/// Enable the dependency ledger for side-file writers, including the implicit
/// PE files. Ordinary links leave recording disabled.
#[inline]
pub fn needed(args: &Args<'_>) -> bool {
    let common = &args.common;
    let diagnostics = &args.elf.diagnostics;
    let pe = &args.pe;
    common.map_file.is_some()
        || common.dependency_file.is_some()
        || common.time_trace.is_some()
        || common.reproduce.is_some()
        || diagnostics.why_extract.is_some()
        || diagnostics.print_archive_stats.is_some()
        || diagnostics.print_symbol_counts.is_some()
        || diagnostics.print_symbol_order.is_some()
        || diagnostics.separate_debug_file.is_some()
        || args.elf.linking.gc_report.path().is_some()
        || args.elf.linking.out_implib.is_some()
        || args.macho.dependency_info.is_some()
        || args.macho.object_path_lto.is_some()
        || pe.debug
        || pe.pdb.is_some()
        || pe.map.is_some()
        || pe.lld_map.is_some()
        || pe.base_file.is_some()
        || pe.output_def.is_some()
        || pe.out_implib.is_some()
        || pe.manifest_side_by_side
        || pe.manifest_file.is_some()
        || pe.print_symbol_order.is_some()
        || pe.full_path_rsp.is_some()
        || pe.lld_link && implicit_pe_output_exists(args)
}

#[cold]
fn implicit_pe_output_exists(args: &Args<'_>) -> bool {
    let pe = &args.pe;
    if !pe.no_implib && args.common.output.with_extension("lib").exists() {
        return true;
    }
    if pe.manifest_explicit {
        return false;
    }
    let mut manifest = args.common.output_name.as_os_str().to_owned();
    manifest.push(".manifest");
    Path::new(&manifest).exists()
}

#[inline]
pub fn transaction<const HAS_IMAGE: bool>(
    args: &Args<'_>,
    context: &InputContext<'_>,
    protect: bool,
) -> OutputTransaction {
    if protect { guarded_transaction(args, context, HAS_IMAGE) } else { OutputTransaction::default() }
}

#[cold]
fn guarded_transaction(args: &Args<'_>, context: &InputContext<'_>, has_image: bool) -> OutputTransaction {
    let mut declared = args.common.aux_files.clone();
    for (position, input) in args.common.inputs.iter().enumerate() {
        let path = match &input.kind {
            InputKind::File(name) => Path::new(name.as_ref()),
            InputKind::NativeFile(path) => path,
            InputKind::ScriptFile(script) => &script.path,
            InputKind::Framework(_) | InputKind::Lib(_) => continue,
        };
        declared.push(context.resolve(&context.remap_path_at(path, position)).into_owned());
    }
    declared.extend(args.pe.definitions.iter().chain(&args.pe.natvis).chain(&args.pe.manifest_inputs).cloned());
    declared.extend(args.pe.pdb_streams.iter().map(|(_, path)| path.clone()));
    declared.extend(args.macho.ast_paths.iter().map(PathBuf::from));
    declared.extend(args.pe.stub.iter().chain(args.macho.bundle_loader.iter()).cloned());
    let root = args.common.chroot.clone();
    let output = args.common.output.clone();
    let ledger = context.dependency_ledger();
    // Each input's directory entry, read once for all of the link's outputs:
    // on Windows ahead, while the link runs (255 of them took CPython's
    // 72 ms link 1.7 ms at the end).
    let entries = std::sync::Arc::new(Entries::default());
    #[cfg(windows)]
    if declared.len() >= 32 && !bald_execution::embedded() {
        let (entries, declared) = (entries.clone(), declared.clone());
        std::thread::spawn(move || {
            for input in declared {
                let plain = entry_unknown(&input);
                entries.with(|entries| {
                    entries.entry(input).or_insert(plain);
                });
            }
        });
    }
    // The cache's last link may be another one sharing it, whose inputs this
    // link's outputs may replace: only this command's record counts.
    let cache = context.cache_read();
    let arguments = bald_input_cache_state::args_identity(cache);
    let ours = |args: u64, rename: u64| {
        arguments.is_some_and(|ours| {
            args == ours.args_hash() || (ours.rename_args_hash() != 0 && rename == ours.rename_args_hash())
        })
    };
    let loaded = cache.loaded().filter(|loaded| ours(loaded.args_hash, loaded.rename_args_hash));
    let cached = loaded.map_or_else(Vec::new, |loaded| {
        let cached = bald_input_cache_notes::dependencies::Ledger::new(true);
        cached.restore(loaded.notes, loaded.notes_off);
        cached.snapshot().into_iter().map(|path| bald_chroot::resolve(root.as_deref(), &path).into_owned()).collect()
    });
    // As with link.exe, a link's PDB can take the place of the compiler PDB
    // that its objects name: read by then, and no input of its own.
    let pdb = args.pe.pdb.clone().filter(|_| args.pe.lld_link);
    let named = declared.clone();
    // The fixed inputs and the ledger's, kept up to date across outputs:
    // the ledger only grows between them, by fewer paths than it holds
    // (Chromium's 24k, for each of three outputs).
    let fixed: Vec<PathBuf> = declared.into_iter().chain(cached).collect();
    let known = bald_par::Mutex::new((None, Vec::new()));
    OutputTransaction::default().with_artifact_check(Box::new(move |par, path, publishing| {
        if publishing && has_image && path == output {
            // Native personality rules govern the image's own input aliasing.
            return Ok(());
        }
        let stdout = path.as_os_str() == "-";
        let destination = if stdout { Path::new("/dev/stdout") } else { path };
        let Ok(identity) = bald_output_stage::followed_identity(destination) else { return Ok(()) };
        // Taken out of the lock while the inputs are checked in parallel: a
        // check that overlaps this one finds none and reads them all again.
        let (mut cursor, mut inputs) = known.with(std::mem::take);
        let (restart, recorded) = ledger.paths_since(&mut cursor);
        if restart {
            inputs.clear();
        }
        if root.is_none() && inputs.is_empty() {
            inputs = recorded;
        } else {
            inputs.extend(recorded.iter().map(|input| bald_chroot::resolve(root.as_deref(), input).into_owned()));
        }
        let every: Vec<&Path> = fixed.iter().chain(&inputs).map(PathBuf::as_path).collect();
        let compiler_pdb = || {
            pdb.as_deref() == Some(path)
                && is_pdb(destination)
                && !named.iter().any(|input| bald_output_stage::followed_identity(input).ok() == Some(identity))
        };
        let checked = match conflicting_input(par, destination, identity, &every, &entries) {
            Some(_) if compiler_pdb() => Ok(()),
            Some(input) => Err(bald_special_output::artifact_overwrites_input(path, input)),
            None => Ok(()),
        };
        known.with(move |known| *known = (cursor, inputs));
        checked
    }))
}

fn is_pdb(path: &Path) -> bool {
    let mut start = [0; 24];
    std::fs::File::open(path).and_then(|mut file| std::io::Read::read_exact(&mut file, &mut start)).is_ok()
        && start == *b"Microsoft C/C++ MSF 7.00"
}

fn conflicting_input<'a>(
    par: &bald_par::Par,
    destination: &Path,
    identity: bald_output_stage::FileIdentity,
    inputs: &[&'a Path],
    entries: &Entries,
) -> Option<&'a Path> {
    let aliases = |input: &&Path| bald_output_stage::followed_identity(input).ok() == Some(identity);
    // A singly linked destination can only alias another spelling of its own
    // name or a symlink. Amortize that check across object directories.
    if inputs.len() >= 32
        && let Some(name) = single_link_name(destination)
    {
        return find_in_directories(par, inputs, name.as_encoded_bytes(), aliases, entries);
    }
    inputs.iter().copied().find(aliases)
}

/// The on-disk name of `destination` when it is a regular file with one link.
#[cfg(unix)]
fn single_link_name(destination: &Path) -> Option<std::ffi::OsString> {
    use std::os::unix::fs::MetadataExt as _;
    let metadata = std::fs::metadata(destination).ok()?;
    (metadata.is_file() && metadata.nlink() == 1).then_some(())?;
    ascii_name(&std::fs::canonicalize(destination).ok()?)
}

/// The on-disk name of `destination` when it is a regular file with one link.
/// Case-folded, short (8.3) and stream spellings of inputs never match a
/// listed long name exactly, so `find_in_directories` checks them in full.
#[cfg(windows)]
fn single_link_name(destination: &Path) -> Option<std::ffi::OsString> {
    let file = std::fs::File::open(destination).ok()?;
    (file.metadata().ok()?.is_file() && bald_input_name::windows_file_identity(&file)?.links == 1).then_some(())?;
    ascii_name(&std::fs::canonicalize(destination).ok()?)
}

#[cfg(not(any(unix, windows)))]
fn single_link_name(_: &Path) -> Option<std::ffi::OsString> {
    None
}

/// Whether `input` may be another spelling of a singly linked destination
/// named `target_name`: only its file identity can tell unless its name is
/// plainly another (ASCII, no 8.3 `~` or stream `:`, still different once
/// Windows drops trailing dots and spaces) and it is no link. Without this,
/// inputs one to a directory (a captured CPython link's 255) were each
/// opened again for every output.
/// Whether each input path read was a link, directory or unknown entry.
type Entries = bald_par::Mutex<rustc_hash::FxHashMap<PathBuf, bool>>;

#[cfg(windows)]
fn may_alias(input: &Path, target_name: &[u8], entries: &Entries) -> bool {
    let Some(name) = input.file_name().map(std::ffi::OsStr::as_encoded_bytes) else {
        return true;
    };
    let end = name.iter().rposition(|&byte| byte != b'.' && byte != b' ').map_or(0, |at| at + 1);
    if !name.is_ascii() || name[..end].eq_ignore_ascii_case(target_name) || name.contains(&b'~') || name.contains(&b':')
    {
        return true;
    }
    if let Some(unknown) = entries.with(|entries| entries.get(input).copied()) {
        return unknown;
    }
    let unknown = entry_unknown(input);
    entries.with(|entries| entries.insert(input.to_path_buf(), unknown));
    unknown
}

/// Whether `input`'s directory entry is a link, a directory or unreadable.
#[cfg(windows)]
fn entry_unknown(input: &Path) -> bool {
    match bald_input_name::windows_entry(input) {
        Ok(entry) => !entry.is_plain_file(),
        Err(error) => error.kind() != std::io::ErrorKind::NotFound,
    }
}

#[cfg(not(windows))]
fn may_alias(_: &Path, _: &[u8], _: &Entries) -> bool {
    true
}

fn ascii_name(path: &Path) -> Option<std::ffi::OsString> {
    path.file_name().filter(|name| name.as_encoded_bytes().is_ascii()).map(ToOwned::to_owned)
}

type Directory<'a> = (&'a Path, Vec<&'a Path>);

/// `inputs`, with their directories, by directory and each once. They count as the same if spelled the same: equal paths
/// of another spelling are checked again.
fn grouped<'a>(inputs: impl Iterator<Item = (&'a Path, &'a Path)>) -> impl Iterator<Item = Directory<'a>> {
    let mut directories = rustc_hash::FxHashMap::<&[u8], Directory<'a>>::default();
    let mut seen = rustc_hash::FxHashSet::default();
    for (parent, input) in inputs {
        if seen.insert(input.as_os_str().as_encoded_bytes()) {
            let key = parent.as_os_str().as_encoded_bytes();
            directories.entry(key).or_insert_with(|| (parent, Vec::new())).1.push(input);
        }
    }
    directories.into_values()
}

/// `inputs` by the directory they are in, each once: many of them in parallel.
fn by_directory<'a>(par: &bald_par::Par, inputs: &[&'a Path]) -> Vec<Directory<'a>> {
    use rayon::prelude::*;
    const SHARDS: usize = 16;
    // The image is published outside the link's pool, where anything parallel starts Rayon's global one: a thread for
    // each CPU, which costs far more than so few inputs.
    const FEW: usize = 4096;
    let parent = |input: &'a Path| input.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    if inputs.len() <= FEW {
        return grouped(inputs.iter().map(|&input| (parent(input), input))).collect();
    }
    let hash = |path: &Path| {
        use std::hash::Hasher as _;
        let mut hasher = rustc_hash::FxHasher::default();
        hasher.write(path.as_os_str().as_encoded_bytes());
        hasher.finish()
    };
    let chunks: Vec<[Vec<(&'a Path, &'a Path)>; SHARDS]> = (par.chunks(inputs, 1024))
        .map(|inputs| {
            let mut shards: [Vec<_>; SHARDS] = std::array::from_fn(|_| Vec::new());
            for &input in inputs {
                let parent = parent(input);
                shards[(hash(parent) >> 60) as usize % SHARDS].push((parent, input));
            }
            shards
        })
        .collect();
    par.into_iter(0..SHARDS)
        .flat_map_iter(|shard| grouped(chunks.iter().flat_map(move |shards| shards[shard].iter().copied())))
        .collect()
}

fn find_in_directories<'a>(
    par: &bald_par::Par,
    inputs: &[&'a Path],
    target_name: &[u8],
    aliases: impl Fn(&&Path) -> bool + Sync,
    entries: &Entries,
) -> Option<&'a Path> {
    use rayon::prelude::*;
    let directories = by_directory(par, inputs);
    // Many directories are checked in parallel: each is listed, or its few
    // inputs' entries read (serially, most of 100 ms for Chromium's first
    // output). Any conflict fails the link.
    let check = |(parent, inputs): (&Path, Vec<&'a Path>)| {
        if inputs.len() < 16 {
            return inputs.into_iter().filter(|input| may_alias(input, target_name, entries)).find(&aliases);
        }
        let mut ordinary_files = rustc_hash::FxHashSet::default();
        if let Ok(entries) = std::fs::read_dir(parent) {
            for entry in entries.flatten() {
                let name = entry.file_name();
                let bytes = name.as_encoded_bytes();
                if bytes.is_ascii()
                    && !bytes.eq_ignore_ascii_case(target_name)
                    && entry.file_type().is_ok_and(|kind| kind.is_file())
                {
                    ordinary_files.insert(name);
                }
            }
        }
        inputs
            .into_iter()
            .filter(|path| path.file_name().is_none_or(|name| !ordinary_files.contains(name)))
            .find(&aliases)
    };
    if directories.len() < 64 {
        return directories.into_iter().find_map(check);
    }
    par.into_iter(directories).find_map_first(check)
}

#[cfg(test)]
mod tests {
    #[expect(clippy::disallowed_methods, reason = "test entry point for grouping the inputs")]
    #[test]
    fn few_and_many_inputs_group_alike() {
        let paths: Vec<String> =
            (0..5000).map(|i| format!("d{}/{}.o", i % 90, i % 2500)).chain(["x.o".into()]).collect();
        let group = |inputs: &[&str]| {
            let inputs: Vec<_> = inputs.iter().map(std::path::Path::new).collect();
            let mut groups = bald_par::Par::enter(|par| super::by_directory(par, &inputs));
            groups.iter_mut().for_each(|(_, inputs)| inputs.sort());
            groups.sort();
            groups.into_iter().map(|(dir, inputs)| (dir.to_owned(), inputs.len())).collect::<Vec<_>>()
        };
        let all: Vec<&str> = paths.iter().map(String::as_str).collect();
        let distinct = std::collections::BTreeSet::from_iter(all.iter().copied());
        let many = group(&all);
        assert_eq!(many.iter().map(|(_, count)| count).sum::<usize>(), distinct.len());
        let once: Vec<&str> = all.iter().copied().take(4000).collect();
        let twice: Vec<&str> = once.iter().chain(&once).copied().collect();
        assert_eq!(group(&once), group(&twice));
        assert_eq!(many[0], (".".into(), 1));
    }
}

#[cfg(all(test, windows))]
mod alias_tests {
    use super::may_alias;

    #[test]
    fn only_other_spellings_or_links_may_alias_a_singly_linked_output() {
        let dir = tempfile::tempdir().unwrap();
        let plain = dir.path().join("plain.obj");
        std::fs::write(&plain, b"object").unwrap();
        let target = b"out.dll";
        let entries = super::Entries::default();
        assert!(!may_alias(&plain, target, &entries));
        assert!(!may_alias(&dir.path().join("missing.obj"), target, &entries));
        for spelling in ["OUT.DLL", "out.dll.", "out.dll .", "OUT~1.DLL", "plain.obj:stream", "\u{e9}.obj"] {
            assert!(may_alias(&dir.path().join(spelling), target, &entries), "{spelling}");
        }
        // A directory, like a link, is no ordinary file of another name.
        assert!(may_alias(dir.path(), target, &entries));
    }
}
