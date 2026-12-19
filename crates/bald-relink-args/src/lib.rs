/// FNV-1a over one byte.
#[inline]
pub fn hash_byte(h: &mut u64, b: u8) {
    *h = (*h ^ b as u64).wrapping_mul(0x0000_0100_0000_01B3);
}

/// The same FNV byte stream, with amortized loop control and no changed ordering.
#[inline]
pub fn hash_bytes(hash: &mut u64, bytes: &[u8]) {
    let (chunks, remainder) = bytes.as_chunks::<8>();
    for chunk in chunks {
        hash_byte(hash, chunk[0]);
        hash_byte(hash, chunk[1]);
        hash_byte(hash, chunk[2]);
        hash_byte(hash, chunk[3]);
        hash_byte(hash, chunk[4]);
        hash_byte(hash, chunk[5]);
        hash_byte(hash, chunk[6]);
        hash_byte(hash, chunk[7]);
    }
    for &byte in remainder {
        hash_byte(hash, byte);
    }
}

#[inline]
fn hash_pair(first: &mut u64, second: &mut u64, bytes: &[u8]) {
    let (chunks, remainder) = bytes.as_chunks::<8>();
    for chunk in chunks {
        hash_byte(first, chunk[0]);
        hash_byte(second, chunk[0]);
        hash_byte(first, chunk[1]);
        hash_byte(second, chunk[1]);
        hash_byte(first, chunk[2]);
        hash_byte(second, chunk[2]);
        hash_byte(first, chunk[3]);
        hash_byte(second, chunk[3]);
        hash_byte(first, chunk[4]);
        hash_byte(second, chunk[4]);
        hash_byte(first, chunk[5]);
        hash_byte(second, chunk[5]);
        hash_byte(first, chunk[6]);
        hash_byte(second, chunk[6]);
        hash_byte(first, chunk[7]);
        hash_byte(second, chunk[7]);
    }
    for &byte in remainder {
        hash_byte(first, byte);
        hash_byte(second, byte);
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ArgumentHashes {
    /// Every argument as given.
    pub strict: u64,
    /// Direct input paths replaced by a marker: Rust gives every codegen
    /// object a fresh hash-bearing path after an edit. The cache still proves
    /// every renamed file's bytes; this identity only proves that non-file
    /// arguments and input positions stayed fixed.
    pub rename: u64,
    /// Direct inputs by their stable names: renames only rustc's per-link
    /// temporary directory, which a PE link names stably. Zero unless asked.
    pub stable: u64,
    /// The stable names without rustc's codegen-unit objects, whose set
    /// changes as it repartitions a crate: a PE patch adds and removes those
    /// objects itself. Zero unless asked.
    pub churn: u64,
}

/// The running linker executable's build ID, or else its file's size and
/// times, for `argument_hashes`.
/// [`exe_identity`] with the invoked program's file name: the name selects
/// the option grammar (ld64.lld, ld.lld, bald), so the same arguments under
/// another name may mean another link. Names that select no grammar of
/// their own (a copy or hard link of bald) count as bald.
pub fn named_exe_identity(program: Option<&std::ffi::OsStr>) -> Option<[u64; 3]> {
    let mut identity = exe_identity()?;
    let program = bald_args_spelling::program::grammar_name(program);
    let name = program.and_then(|path| std::path::Path::new(path).file_name()).unwrap_or_default();
    for &byte in name.as_encoded_bytes() {
        identity[2] = (identity[2] ^ u64::from(byte)).wrapping_mul(0x0100_0000_01B3);
    }
    Some(identity)
}

pub fn exe_identity() -> Option<[u64; 3]> {
    if let Some(built) = bald_running_build_id::hash() {
        return Some([built, 0, 0]);
    }
    let metadata = std::fs::metadata(std::env::current_exe().ok()?).ok()?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Some([metadata.size(), metadata.mtime() as u64, metadata.mtime_nsec() as u64])
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        Some([metadata.file_size(), metadata.last_write_time() * 100, metadata.creation_time()])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StrictHash(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RenameHash(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChurnHash(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelinkHashes {
    pub strict: StrictHash,
    pub rename: RenameHash,
    pub churn: ChurnHash,
}
impl RelinkHashes {
    /// These keys, distinct for a link that takes the incremental layout.
    /// The layout is often decided by no argument at all (`BALD_INCREMENTAL`,
    /// a GCC driver's `-O` in `COLLECT_GCC_OPTIONS`, Cargo's target variables,
    /// the debug probe), and a reused output keeps the layout of the link that
    /// wrote it, so a link that decides differently must miss. Absent (zero)
    /// keys stay absent, and keys that were equal stay equal.
    pub fn with_layout(mut self, incremental: bool) -> Self {
        if incremental {
            for key in [&mut self.strict.0, &mut self.rename.0, &mut self.churn.0] {
                if *key != 0 {
                    hash_bytes(key, b"\xffincremental");
                }
            }
        }
        self
    }
}

impl ArgumentHashes {
    pub fn elf(self, names_matter: bool, incremental: bool) -> RelinkHashes {
        RelinkHashes {
            strict: StrictHash(self.strict),
            rename: RenameHash(if names_matter { self.strict } else { self.rename }),
            churn: ChurnHash(if incremental && !names_matter { self.churn } else { 0 }),
        }
    }
}

/// A PE (`coff`) or Mach-O link's `(strict, rename, churn)` identities:
/// native worker discovery depends on the search environment even with an
/// explicit libLTO (file probes cover installation and replacement), so it
/// is mixed in. PE PDB module names include input paths, so the only renames
/// a PE relink accepts are those its stable input names hide. `timestamp` is
/// the PE TimeDateStamp the link writes: GNU `--insert-timestamp` takes it
/// from `SOURCE_DATE_EPOCH` or the clock, not the command line, and a relink
/// keeps the old stamp, so a new one must miss (a clock stamp moves every
/// second, so those links are in effect always full).
pub fn native_relink_hashes(hashes: ArgumentHashes, coff: bool, lib_env: bool, timestamp: u32) -> RelinkHashes {
    let mut result = RelinkHashes {
        strict: StrictHash(hashes.strict),
        rename: RenameHash(if coff { hashes.stable } else { hashes.rename }),
        churn: ChurnHash(hashes.churn),
    };
    let mut keys = [&mut result.strict.0, &mut result.rename.0, &mut result.churn.0];
    let format = if coff { "PE-relink" } else { "MachO-relink" };
    for value in [
        Some(std::ffi::OsString::from(format)),
        bald_env::get(bald_env::Var::Path),
        bald_env::lto_adapter().map(std::path::PathBuf::into_os_string),
        (!coff).then(|| bald_env::get(bald_env::Var::ZeroArDate)).flatten(),
        std::env::current_exe().ok().map(|p| p.into_os_string()),
        (coff && lib_env).then(|| bald_env::get(bald_env::Var::Lib)).flatten(),
    ] {
        for &b in value.as_ref().map_or(&[][..], |value| value.as_encoded_bytes()) {
            keys.iter_mut().for_each(|key| hash_byte(key, b));
        }
        keys.iter_mut().for_each(|key| hash_byte(key, 0));
    }
    for b in timestamp.to_le_bytes() {
        keys.iter_mut().for_each(|key| hash_byte(key, b));
    }
    result
}

/// A search directory inside rustc's per-link temporary directory, named
/// stably, when it is empty. rustc passes `-L <tmp>/rustcXXXXXX/raw-dylibs`
/// on every link, so the literal path changed every time and no Rust relink
/// could patch. An empty directory satisfies no search, so its name cannot
/// change what the link reads; one holding raw-dylib stubs keeps its path.
fn empty_rustc_search_dir(path: &str) -> Option<String> {
    let stable = bald_input_name::stable_input_name(path);
    if matches!(stable, std::borrow::Cow::Borrowed(_)) {
        return None;
    }
    std::fs::read_dir(path).ok()?.next().is_none().then(|| stable.into_owned())
}

/// Only arguments actually hashed by content may omit the file note.
pub fn noted<'a>(
    natvis: &'a [std::path::PathBuf],
    hashed: &'a [std::path::PathBuf],
) -> impl Iterator<Item = &'a std::path::PathBuf> {
    // By components: a Windows path may spell its separators either way.
    natvis.iter().filter(|path| !hashed.iter().any(|p| p == *path))
}

enum Natvis<'a> {
    Path,
    Unreadable,
    Content { path: &'a str, key: String },
}

fn rustc_natvis(arg: &str) -> Option<Natvis<'_>> {
    let (prefix, path) = arg.split_at_checked(8).filter(|(prefix, _)| {
        prefix.len() == 8 && matches!(prefix.as_bytes()[0], b'/' | b'-') && prefix[1..].eq_ignore_ascii_case("natvis:")
    })?;
    let stable = bald_input_name::stable_input_name(path);
    if matches!(stable, std::borrow::Cow::Borrowed(_)) {
        return Some(Natvis::Path);
    }
    let mut digest = 0xCBF2_9CE4_8422_2325u64;
    let Ok(bytes) = std::fs::read(path) else {
        return Some(Natvis::Unreadable);
    };
    hash_bytes(&mut digest, &bytes);
    Some(Natvis::Content { path, key: format!("{prefix}{stable}#{digest:016x}") })
}

#[inline(always)]
fn normalize_natvis(a: &str, is_direct: bool, hashed: &mut Vec<std::path::PathBuf>) -> Option<String> {
    if is_direct {
        return None;
    }
    match rustc_natvis(a)? {
        Natvis::Content { path, key } => {
            hashed.push(path.into());
            Some(key)
        }
        Natvis::Path | Natvis::Unreadable => None,
    }
}

/// rustc's export list for a `cdylib`, which it writes to its per-link
/// temporary directory: `--version-script=` (ELF), `/DEF:` (PE), or the
/// operand of `-exported_symbols_list` or `--version-script` (`after_flag`).
/// The path changed on every link, so no edit of a Rust `cdylib` relinked
/// incrementally; the list is keyed by its stable name and contents, as a
/// Natvis file is. An ordinary or unreadable path keeps its spelling.
fn rustc_export_list(
    arg: &str,
    is_direct: bool,
    after_flag: bool,
    hashed: &mut Vec<std::path::PathBuf>,
) -> Option<String> {
    if is_direct {
        return None;
    }
    let joined =
        |prefix: &str| arg.get(..prefix.len()).filter(|head| head.eq_ignore_ascii_case(prefix)).map(|_| prefix.len());
    let at = if after_flag {
        0
    } else {
        ["--version-script=", "-version-script=", "/DEF:", "-DEF:"].into_iter().find_map(joined)?
    };
    let (prefix, path) = arg.split_at(at);
    let stable = bald_input_name::stable_input_name(path);
    if matches!(stable, std::borrow::Cow::Borrowed(_)) {
        return None;
    }
    let bytes = std::fs::read(path).ok()?;
    let mut digest = 0xCBF2_9CE4_8422_2325u64;
    hash_bytes(&mut digest, &bytes);
    hashed.push(path.into());
    Some(format!("{prefix}{stable}#{digest:016x}"))
}

/// End a run of rlibs in the churn identity: their names' sum, as one item.
fn fold_rlibs(churn: &mut u64, rlibs: &mut Option<u64>) {
    if let Some(sum) = rlibs.take() {
        hash_byte(churn, 0xfe);
        hash_bytes(churn, &sum.to_le_bytes());
        hash_byte(churn, 0);
    }
}

/// Hash `argv` for the relink cache. `ignored_args` are original tokens the
/// parser consumed as statistics/fork switches or GCC resolution-file options.
/// `direct_inputs` are the direct input path arguments, in order, borrowed from
/// `argv` itself. `exe_identity`
/// (the linker executable's size and times) invalidates cached output on an
/// upgrade. Only PE and Mach-O links read the stable and churn identities,
/// and naming every input stably is most of their cost, so they are computed
/// only when `stable_names` is set.
pub fn argument_hashes<'a>(
    argv: &[&'a str],
    direct_inputs: impl Iterator<Item = &'a str>,
    ignored_args: impl Iterator<Item = &'a str>,
    exe_identity: Option<[u64; 3]>,
    aux_hash: u64,
    stable_names: bool,
) -> ArgumentHashes {
    hash_with_natvis(argv, direct_inputs, ignored_args, exe_identity, aux_hash, stable_names, &mut Vec::new())
}

pub fn hash_with_natvis<'a>(
    argv: &[&'a str],
    mut direct_inputs: impl Iterator<Item = &'a str>,
    ignored_args: impl Iterator<Item = &'a str>,
    exe_identity: Option<[u64; 3]>,
    aux_hash: u64,
    stable_names: bool,
    hashed: &mut Vec<std::path::PathBuf>,
) -> ArgumentHashes {
    hashed.clear();
    let mut strict = 0xCBF2_9CE4_8422_2325u64;
    let mut rename = strict;
    let mut stable = strict;
    let mut churn = strict;
    let mut distinct_names = false;
    let mut next_direct = direct_inputs.next();
    let mut ignored = ignored_args.peekable();
    let mut after_search_flag = false;
    let mut after_export_flag = false;
    let mut rlibs: Option<u64> = None;
    for a in argv {
        // The parser identifies actual output-independent option tokens.
        // An equal spelling used as an operand or after `--` stays hashed.
        if ignored.peek().is_some_and(|token| token.as_ptr() == a.as_ptr() && token.len() == a.len()) {
            ignored.next();
            continue;
        }
        let is_direct = next_direct.is_some_and(|input| input.as_ptr() == a.as_ptr() && input.len() == a.len());
        if is_direct {
            next_direct = direct_inputs.next();
        }
        let search = if after_search_flag { Some(*a) } else { a.strip_prefix("-L").filter(|path| !path.is_empty()) };
        after_search_flag = !is_direct && *a == "-L";
        let normalized = search
            .filter(|_| !is_direct)
            .and_then(empty_rustc_search_dir)
            .map(|dir| if a.starts_with("-L") { format!("-L{dir}") } else { dir });
        let normalized = normalized.or_else(|| normalize_natvis(a, is_direct, hashed));
        let normalized = normalized.or_else(|| rustc_export_list(a, is_direct, after_export_flag, hashed));
        after_export_flag =
            !is_direct && matches!(*a, "-exported_symbols_list" | "--version-script" | "-version-script");
        let a: &str = normalized.as_deref().unwrap_or(a);
        if is_direct {
            hash_bytes(&mut strict, a.as_bytes());
            // 0xff cannot occur in a UTF-8 command argument, so this is
            // unambiguous with a literal path. Input count and position
            // remain represented by one marker and terminator per token.
            hash_byte(&mut rename, 0xff);
        } else {
            // One walk feeds both: the two chains run side by side.
            hash_pair(&mut strict, &mut rename, a.as_bytes());
        }
        hash_byte(&mut strict, 0);
        hash_byte(&mut rename, 0);
        if stable_names {
            let named = if is_direct { bald_input_name::stable_input_name(a) } else { std::borrow::Cow::Borrowed(a) };
            let skip_churn = is_direct && named.ends_with(".rcgu.o");
            // rustc reorders its rlibs as a crate's uses of them change: the
            // churn identity takes a run of them as a set, and the churn
            // verdict proves the order cannot change what the link resolves.
            let unordered = is_direct && named.ends_with(".rlib");
            if !distinct_names && !skip_churn && !unordered && named.len() == a.len() && named.as_ptr() == a.as_ptr() {
                // Identical immutable slices and prefixes produce identical streams.
                stable = strict;
                churn = strict;
            } else {
                distinct_names = true;
                hash_bytes(&mut stable, named.as_bytes());
                hash_byte(&mut stable, 0);
                if unordered {
                    let mut one = 0xCBF2_9CE4_8422_2325u64;
                    hash_bytes(&mut one, named.as_bytes());
                    rlibs =
                        Some(rlibs.unwrap_or(0).wrapping_add(one.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29)));
                } else if !skip_churn {
                    fold_rlibs(&mut churn, &mut rlibs);
                    hash_bytes(&mut churn, named.as_bytes());
                    hash_byte(&mut churn, 0);
                }
            }
        }
    }
    fold_rlibs(&mut churn, &mut rlibs);
    // As with input files, identical size and mtime are indistinguishable
    // within the cache's stat-based trust boundary.
    for v in exe_identity.into_iter().flatten() {
        for b in v.to_le_bytes() {
            hash_byte(&mut strict, b);
            hash_byte(&mut rename, b);
            hash_byte(&mut stable, b);
            hash_byte(&mut churn, b);
        }
    }
    let mut hashes = ArgumentHashes {
        strict: strict ^ aux_hash,
        rename: rename ^ aux_hash,
        stable: stable ^ aux_hash,
        churn: churn ^ aux_hash,
    };
    // Relative inputs can open absolute dependencies, notably ELF DT_NEEDED
    // searches through $ORIGIN. Yesterday's manifest only proves those old
    // paths, even if every relative direct input has identical bytes here.
    let directory = std::env::current_dir().ok();
    for &byte in directory.as_ref().map_or(&[][..], |p| p.as_os_str().as_encoded_bytes()) {
        for key in [&mut hashes.strict, &mut hashes.rename, &mut hashes.stable, &mut hashes.churn] {
            hash_byte(key, byte);
        }
    }
    // A null link keeps the existing mode, whereas a full link creates it
    // under this process's mask. Startup already read and cached the mask.
    #[cfg(unix)]
    for byte in bald_output_stage::umask().to_le_bytes() {
        for key in [&mut hashes.strict, &mut hashes.rename, &mut hashes.stable, &mut hashes.churn] {
            hash_byte(key, byte);
        }
    }
    if !stable_names {
        (hashes.stable, hashes.churn) = (0, 0);
    }
    hashes
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renamed_inputs_keep_the_rename_identity() {
        let a = ["-o", "out", "/t/deps/x.abc.rcgu.o", "--stats"];
        let b = ["-o", "out", "/t/deps/x.def.rcgu.o"];
        let hash = |argv: &[&str], stable| {
            argument_hashes(argv, std::iter::once(argv[2]), argv[3..].iter().copied(), Some([1, 2, 3]), 7, stable)
        };
        let (ha, hb) = (hash(&a, true), hash(&b, true));
        assert_ne!(ha.strict, hb.strict);
        assert_eq!(ha.rename, hb.rename);
        // Without stable names, the PE-only identities stay off.
        let plain = hash(&a, false);
        assert_eq!((plain.strict, plain.rename), (ha.strict, ha.rename));
        assert_eq!((plain.stable, plain.churn), (0, 0));
    }

    #[test]
    fn empty_rustc_search_dirs_keep_the_identity() {
        let root = std::env::temp_dir().join(format!("bald-relink-args-{}", std::process::id()));
        let dir = |name: &str, file: bool| {
            let path = root.join(name).join("raw-dylibs");
            std::fs::create_dir_all(&path).unwrap();
            if file {
                std::fs::write(path.join("libstub.so"), b"").unwrap();
            }
            path.to_str().unwrap().to_owned()
        };
        let hash = |argv: &[&str]| argument_hashes(argv, std::iter::empty(), std::iter::empty(), None, 0, false);
        let (one, two) = (dir("rustcAbC123", false), dir("rustcXyZ789", false));
        let joined = |path: &str| hash(&["-o", "out", &format!("-L{path}")]);
        assert_eq!(joined(&one), joined(&two));
        assert_eq!(hash(&["-L", &one]), hash(&["-L", &two]));
        // A directory with stubs in it can change what a search finds.
        let (full, other) = (dir("rustcStub01", true), dir("rustcStub02", true));
        assert_ne!(joined(&full), joined(&other));
        // Ordinary directories keep their literal names.
        let (plain, renamed) = (dir("plain-one", false), dir("plain-two", false));
        assert_ne!(joined(&plain), joined(&renamed));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn rustc_natvis_files_keep_the_identity_by_contents() {
        let root = std::env::temp_dir().join(format!("bald-relink-natvis-{}", std::process::id()));
        let file = |dir: &str, text: &str| {
            let path = root.join(dir).join("app-0.natvis");
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, text).unwrap();
            format!("/NATVIS:{}", path.display())
        };
        let hash = |argv: &[&str]| argument_hashes(argv, std::iter::empty(), std::iter::empty(), None, 0, false).strict;
        let (one, two) = (file("rustcAbC123", "<a/>"), file("rustcXyZ789", "<a/>"));
        assert_eq!(hash(&["/OUT:app.exe", &one]), hash(&["/OUT:app.exe", &two]));
        let missing = root.join("rustcAbC123/missing.natvis");
        let paths = [root.join("rustcAbC123/app-0.natvis"), missing.clone(), root.join("plain.natvis")];
        let mut hashed = Vec::new();
        hash_with_natvis(
            &[&one, &format!("/NATVIS:{}", missing.display())],
            std::iter::empty(),
            std::iter::empty(),
            None,
            0,
            true,
            &mut hashed,
        );
        assert_eq!(noted(&paths, &hashed).collect::<Vec<_>>(), vec![&paths[1], &paths[2]]);
        // Changed contents, or an ordinary directory, still differ.
        let changed = file("rustcQrS456", "<b/>");
        assert_ne!(hash(&["/OUT:app.exe", &one]), hash(&["/OUT:app.exe", &changed]));
        let (plain, renamed) = (file("plain-one", "<a/>"), file("plain-two", "<a/>"));
        assert_ne!(hash(&["/OUT:app.exe", &plain]), hash(&["/OUT:app.exe", &renamed]));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn rustc_export_lists_keep_the_identity_by_contents() {
        let root = std::env::temp_dir().join(format!("bald-relink-exports-{}", std::process::id()));
        let file = |dir: &str, text: &str| {
            let path = root.join(dir).join("list");
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, text).unwrap();
            path.to_str().unwrap().to_owned()
        };
        let hash = |argv: &[&str]| argument_hashes(argv, std::iter::empty(), std::iter::empty(), None, 0, true);
        let (one, two, changed) = (file("rustcAbC123", "a"), file("rustcXyZ789", "a"), file("rustcQrS456", "b"));
        let (plain, renamed) = (file("plain-one", "a"), file("plain-two", "a"));
        let forms: [fn(&str) -> Vec<String>; 4] = [
            |path| vec![format!("--version-script={path}")],
            |path| vec!["--version-script".into(), path.into()],
            |path| vec!["-exported_symbols_list".into(), path.into()],
            |path| vec![format!("/DEF:{path}")],
        ];
        for form in forms {
            let key = |path: &str| {
                let argv = form(path);
                hash(&argv.iter().map(String::as_str).collect::<Vec<_>>())
            };
            assert_eq!(key(&one), key(&two), "{:?}", form(&one));
            assert_ne!(key(&one), key(&changed), "{:?}", form(&one));
            assert_ne!(key(&plain), key(&renamed), "{:?}", form(&plain));
        }
        // A direct input of the same path is no export list.
        let direct = |path: &str| argument_hashes(&[path], std::iter::once(path), std::iter::empty(), None, 0, true);
        assert_ne!(direct(&one).strict, direct(&two).strict);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn statistics_requests_leave_the_identity_alone() {
        let hash = |argv: &[&str]| argument_hashes(argv, std::iter::empty(), argv[2..].iter().copied(), None, 0, false);
        let plain = hash(&["-o", "out"]);
        for stats in ["--stats", "-stats", "-print_statistics"] {
            assert_eq!(hash(&["-o", "out", stats]), plain, "{stats}");
        }
    }

    #[test]
    fn native_identities_follow_the_written_timestamp() {
        let hashes = argument_hashes(&["-o", "out.exe"], std::iter::empty(), std::iter::empty(), None, 0, true);
        let [first, second] = [100, 300].map(|stamp| native_relink_hashes(hashes, true, false, stamp));
        assert_ne!(first.strict, second.strict);
        assert_ne!(first.rename, second.rename);
        assert_ne!(first.churn, second.churn);
        assert_eq!(first, native_relink_hashes(hashes, true, false, 100));
    }
}

#[cfg(all(kani, unix))]
mod proofs;
