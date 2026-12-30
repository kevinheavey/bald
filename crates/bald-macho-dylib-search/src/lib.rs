use std::path::{Path, PathBuf};

/// Search result for a library inlined in a stub. Only a hit through
/// an explicit library or framework directory overrides that document.
#[derive(Debug, PartialEq, Eq)]
pub enum ExternalStub {
    Missing,
    UserDirectory(PathBuf),
    Fallback(PathBuf),
}

impl ExternalStub {
    #[inline]
    pub fn path(&self) -> Option<&Path> {
        match self {
            Self::Missing => None,
            Self::UserDirectory(path) | Self::Fallback(path) => Some(path),
        }
    }

    #[inline]
    pub fn overrides_inline(&self) -> bool {
        matches!(self, Self::UserDirectory(_))
    }
}

/// Where ld64 keeps public libraries, which a client links directly when a
/// library it links re-exports one: `/usr/lib/<name>`, or the top level of
/// a framework in `/System/Library/Frameworks`.
pub fn is_public_location(path: &str) -> bool {
    if let Some(rest) = path.strip_prefix("/usr/lib/") {
        return !rest.contains('/');
    }
    let Some(rest) = path.strip_prefix("/System/Library/Frameworks/") else {
        return false;
    };
    rest.split_once('.')
        .is_some_and(|(framework, _)| (path.strip_suffix(framework)).is_some_and(|head| head.ends_with('/')))
}

/// The stub file for a library's install name, under the SDK.
///
/// An SDK ships `.tbd` stubs, not the binaries — the real library is in the
/// dyld shared cache — and the stub sits at the framework's top level rather
/// than under `Versions/A`, so the install name needs rewriting rather than
/// just rooting.
pub fn tbd_for_install_name(
    syslibroot: &[PathBuf],
    install: &str,
    mut exists: impl FnMut(&Path) -> bool,
) -> Option<PathBuf> {
    if !install.starts_with(['/', '@']) {
        let path = PathBuf::from(install);
        if let Some(found) = [path.with_extension("tbd"), path].into_iter().find(|p| exists(p)) {
            return Some(found);
        }
    }
    let roots = if syslibroot.is_empty() { &[PathBuf::from("/")][..] } else { syslibroot };
    let rel = install.trim_start_matches('/');
    for root in roots {
        let joined = root.join(rel);
        if let Some(found) = [joined.with_extension("tbd"), joined].into_iter().find(|p| exists(p)) {
            return Some(found);
        }
        // Framework stubs also live at the unversioned top level.
        if let Some(name) = Path::new(rel).file_name() {
            let mut path = PathBuf::from(rel);
            path.pop();
            if path.file_name().is_some_and(|v| v != "Versions") {
                path.pop();
            }
            if path.file_name().is_some_and(|v| v == "Versions") {
                path.pop();
                let base = root.join(path).join(name);
                if let Some(found) = [base.with_extension("tbd"), base].into_iter().find(|p| exists(p)) {
                    return Some(found);
                }
            }
        }
    }
    None
}

/// Resolve the basename before considering the original install location.
pub fn find_reexport_search(
    install: &str,
    libraries: &[PathBuf],
    frameworks: &[PathBuf],
    search: &bald_macho_driver_paths::Search<'_>,
    mut exists: impl FnMut(&Path) -> bool,
) -> Option<PathBuf> {
    let stem = Path::new(install).file_stem()?.to_str()?;
    let marker = format!("/{stem}.framework/");
    if let Some(at) = install.rfind(&marker) {
        let relative = &install[at + 1..];
        // Its versioned path, then the framework's top level, which is
        // where ld64's findFramework looks (an SDK lists only that).
        let top = format!("{stem}.framework/{stem}");
        for dir in search.dirs(frameworks, ["Library/Frameworks", "System/Library/Frameworks"]) {
            for candidate in [dir.join(relative), dir.join(&top)] {
                for path in [candidate.with_extension("tbd"), candidate] {
                    if exists(&path) {
                        return Some(path);
                    }
                }
            }
        }
    } else if !(install.ends_with(".dylib") && install.contains(".framework/")) {
        // A library inside a framework (OpenGL's libGL) is never searched
        // for in -L, as ld64 skips it there: another one of that name
        // (X11's libGL) is not it.
        for dir in search.dirs(libraries, ["usr/lib", "usr/local/lib"]) {
            for extension in ["tbd", "dylib", "so"] {
                let path = dir.join(format!("{stem}.{extension}"));
                if exists(&path) {
                    return Some(path);
                }
            }
        }
    }
    None
}

/// Where a library a stub inlines is found outside the stub, by `-L`/`-F`
/// or in the SDK, and whether by `-L`/`-F`: only that outranks the stub's
/// own document. The probes run in search order: the `-L`/`-F`
/// directories, the default ones, then the install name.
pub fn find_outside_stub(
    install: &str,
    (libraries, frameworks): (&[PathBuf], &[PathBuf]),
    search: &bald_macho_driver_paths::Search<'_>,
    syslibroot: &[PathBuf],
    mut exists: impl FnMut(&Path) -> bool,
) -> ExternalStub {
    let user = bald_macho_driver_paths::Search { no_defaults: true, ..*search };
    if let Some(found) = find_reexport_search(install, libraries, frameworks, &user, &mut exists) {
        return ExternalStub::UserDirectory(found);
    }
    let found = find_reexport_search(install, &[], &[], search, &mut exists)
        .or_else(|| tbd_for_install_name(syslibroot, install, &mut exists));
    found.map_or(ExternalStub::Missing, ExternalStub::Fallback)
}

/// Where ld64 looks for a re-exported library that is not under the SDK:
/// at its install name itself, or with an `@executable_path`,
/// `@loader_path` or `@rpath` prefix expanded, the last two relative to the
/// library re-exporting it (`from`, whose bytes give its `LC_RPATH`s).
pub fn find_reexport_fallback(
    syslibroot: &[PathBuf],
    install: &str,
    (from, from_data, cputype, subtype): (&Path, &[u8], i32, Option<i32>),
    executable: Option<&Path>,
    runtime_paths: &[Vec<u8>],
    arch: Option<&str>,
    mut exists: impl FnMut(&Path) -> bool,
) -> Option<PathBuf> {
    if !install.starts_with('@') {
        return (!syslibroot.is_empty()).then(|| tbd_for_install_name(&[], install, exists)).flatten();
    }
    let real_from = std::fs::canonicalize(from).unwrap_or_else(|_| from.to_owned());
    let parent = |path: &Path| path.parent().map(Path::to_path_buf).unwrap_or_default();
    // `@loader_path` or `@executable_path`, alone or followed by a path.
    let expand = |path: &[u8]| {
        let (base, rest) = if let Some(rest) = path.strip_prefix(b"@loader_path") {
            (parent(&real_from), rest)
        } else {
            (parent(executable?), path.strip_prefix(b"@executable_path")?)
        };
        match rest.strip_prefix(b"/") {
            Some(rest) => Some(base.join(host_path(rest)?)),
            None => rest.is_empty().then_some(base),
        }
    };
    let candidates: Vec<PathBuf> = match install.strip_prefix("@rpath/") {
        Some(rest) => rpaths(from_data, cputype, subtype, arch)
            .iter()
            .chain(runtime_paths)
            .filter_map(|rpath| match rpath.starts_with(b"@") {
                true => expand(rpath),
                false => Some(host_path(rpath)?.to_owned()),
            })
            .map(|dir| dir.join(rest))
            .collect(),
        None => expand(install.as_bytes()).into_iter().collect(),
    };
    candidates.into_iter().flat_map(|path| [path.with_extension("tbd"), path]).find(|candidate| exists(candidate))
}

/// A re-export [`find_reexport_fallback`] resolves beside its source depends
/// on where that source is, which the source's recorded content does not
/// show: not on a renamed source, nor, through a symlink canonicalization
/// followed, on a retargeted link to an identical copy.
pub fn note_relative_lookup(cache: bald_input_cache_state::CacheRecorder<'_>, install: &str, from: &Path) {
    if !install.starts_with('@') || !cache.is_enabled() {
        return;
    }
    bald_input_cache_state::veto_rename(cache);
    let lexical = match from.is_absolute() {
        true => Some(from.to_owned()),
        false => std::env::current_dir().and_then(std::fs::canonicalize).ok().map(|dir| dir.join(from)),
    };
    let real = std::fs::canonicalize(from).ok();
    if !matches!((real, lexical), (Some(real), Some(lexical)) if real.components().eq(lexical.components())) {
        bald_input_cache_state::veto_null(cache);
    }
}

fn host_path(bytes: &[u8]) -> Option<&Path> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        Some(Path::new(std::ffi::OsStr::from_bytes(bytes)))
    }
    #[cfg(not(unix))]
    {
        std::str::from_utf8(bytes).ok().map(Path::new)
    }
}

/// A binary dylib's dependencies that act as re-exports beyond its
/// `LC_REEXPORT_DYLIB`s, the dependencies it re-exports if each names it as
/// its umbrella, and the matching platform's deployment minimum, gathered
/// during validation.
///
/// Linking flat, every `LC_LOAD_DYLIB` counts. Linking two-level, a dylib
/// with classic (uncompressed) link-edit data re-exports, as ld64 reads it,
/// the dependencies its `LC_SUB_UMBRELLA` and `LC_SUB_LIBRARY` name; with
/// no `LC_REEXPORT_DYLIB`, also each other dependency whose
/// `LC_SUB_FRAMEWORK` is this dylib's file leaf, which the caller checks.
pub fn binary_dependencies_with_minimum(
    data: &[u8],
    name: &str,
    cpu: i32,
    subtype: Option<i32>,
    platform: u32,
    flat: bool,
) -> anyhow::Result<(Vec<String>, Vec<String>, u32)> {
    dependencies_with_minimum(data, name, cpu, subtype, platform, flat)
        .map_err(|error| bald_macho_read::error_in(name, error))
}

fn dependencies_with_minimum(
    data: &[u8],
    name: &str,
    cpu: i32,
    subtype: Option<i32>,
    platform: u32,
    flat: bool,
) -> anyhow::Result<(Vec<String>, Vec<String>, u32)> {
    use bald_macho_read::{command_iter, read_at};
    use bald_macho_types::{LC_BUILD_VERSION, LC_LOAD_DYLIB, MachHeader64};
    let data =
        if bald_macho_fat::is_fat(data) { bald_macho_fat::fat_slice_for(name, data, cpu, subtype)? } else { data };
    let header: MachHeader64 = read_at(data, 0, "Mach-O dylib header")?;
    let family = |p| match p {
        7 => 2,
        8 => 3,
        9 => 4,
        12 => 11,
        p => p,
    };
    let string = |bytes: &[u8], min: usize| -> anyhow::Result<String> {
        let offset = read_at::<u32>(bytes, 8, "dependency name")? as usize;
        let rest = bytes
            .get(offset..)
            .filter(|_| offset >= min)
            .ok_or_else(|| anyhow::anyhow!("bad dependency name offset"))?;
        let end = rest.iter().position(|&b| b == 0).ok_or_else(|| anyhow::anyhow!("unterminated dependency name"))?;
        Ok(std::str::from_utf8(&rest[..end])?.to_owned())
    };
    let mut has_platform = false;
    let mut compatible = false;
    let mut minimum = 0;
    let mut dependencies = Vec::new();
    let (mut loads, mut sub_umbrellas, mut sub_libraries) = (Vec::new(), Vec::new(), Vec::new());
    let (mut compressed, mut reexports) = (false, false);
    for (_, command, bytes) in command_iter(data, &header)? {
        let found = match command.cmd {
            LC_BUILD_VERSION => Some(read_at::<u32>(bytes, 8, "dylib platform")?),
            0x24 => Some(1),
            0x25 => Some(2),
            0x2f => Some(3),
            0x30 => Some(4),
            _ => None,
        };
        if let Some(found) = found {
            has_platform = true;
            compatible |= family(found) == family(platform);
            if family(found) == family(platform) {
                let at = if command.cmd == LC_BUILD_VERSION { 12 } else { 8 };
                minimum = minimum.max(read_at::<u32>(bytes, at, "dylib minimum OS")?);
            }
        }
        match command.cmd {
            LC_LOAD_DYLIB if flat => dependencies.push(string(bytes, 24)?),
            // LC_LOAD_DYLIB and LC_LOAD_WEAK_DYLIB.
            LC_LOAD_DYLIB | 0x8000_0018 => loads.push(string(bytes, 24)?),
            // LC_REEXPORT_DYLIB.
            0x8000_001f => reexports = true,
            // LC_DYLD_INFO, LC_DYLD_INFO_ONLY and LC_DYLD_EXPORTS_TRIE.
            0x22 | 0x8000_0022 | 0x8000_0033 => compressed = true,
            // LC_SUB_UMBRELLA and LC_SUB_LIBRARY.
            0x13 => sub_umbrellas.push(string(bytes, 12)?),
            0x15 => sub_libraries.push(string(bytes, 12)?),
            _ => {}
        }
    }
    anyhow::ensure!(
        !has_platform || compatible || platform == 0,
        "{name} is not built for target platform {}",
        bald_macho_read::platform_name(platform)
    );
    let mut children = Vec::new();
    if !flat && !compressed && header.flags & bald_macho_types::MH_NO_REEXPORTED_DYLIBS == 0 {
        for load in loads {
            let leaf = load.rsplit('/').next().unwrap_or(&load);
            // ld64 compares a sub-library up to the leaf's first dot only.
            let base = &leaf[..leaf.find('.').unwrap_or(leaf.len())];
            let library = |name: &String| name.as_bytes().get(..base.len()) == Some(base.as_bytes());
            if (load.contains('/') && sub_umbrellas.iter().any(|name| name == leaf))
                || sub_libraries.iter().any(library)
            {
                dependencies.push(load);
            } else if !reexports {
                children.push(load);
            }
        }
    }
    Ok((dependencies, children, minimum))
}

/// Binary LC_RPATH or target-filtered v5 stub paths, unexpanded.
fn rpaths(whole: &[u8], cputype: i32, subtype: Option<i32>, arch: Option<&str>) -> Vec<Vec<u8>> {
    if bald_macho_tbd_json_schema::values::is_json_tbd(whole) {
        return bald_macho_tbd_json_schema::rpaths(whole, arch).into_iter().map(String::into_bytes).collect();
    }
    let data = if bald_macho_fat::is_fat(whole) {
        bald_macho_fat::fat_slice_for("", whole, cputype, subtype).unwrap_or(&[])
    } else {
        whole
    };
    if bald_macho_read::is_macho(data) { bald_macho_dylib::run_paths(data).unwrap_or_default() } else { Vec::new() }
}
