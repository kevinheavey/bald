//! A module that LLVM's ThinLTO cache answers for is not compiled, and so
//! does not warn again: a link with `--fatal-warnings` would fail once and
//! then pass. The modules a link compiled with a warning leave the cache.
use std::collections::HashSet;
use std::ffi::OsString;
use std::path::PathBuf;

struct Watch {
    directory: PathBuf,
    /// The entries of earlier links.
    before: HashSet<OsString>,
    /// Compiles no cached module, but can warn about what every link reads.
    caller: std::thread::ThreadId,
    warnings: Vec<String>,
}
static WATCH: bald_par::Mutex<Option<Watch>> = bald_par::Mutex::new(None);

/// The cache directory that LLVM's plugin takes from `options`.
pub fn directory(options: &[String]) -> Option<PathBuf> {
    let named = options.iter().rev().find_map(|option| option.strip_prefix("cache-dir="))?;
    (!named.is_empty()).then(|| named.into())
}

/// While the plugin compiles, what it adds to its cache directory.
pub struct CacheEntries(());
impl CacheEntries {
    pub fn watch(directory: PathBuf) -> Self {
        let before = entries(&directory).collect();
        let caller = std::thread::current().id();
        WATCH.with(|slot| *slot = Some(Watch { directory, before, caller, warnings: Vec::new() }));
        Self(())
    }
}
impl Drop for CacheEntries {
    fn drop(&mut self) {
        forget();
    }
}

fn entries(directory: &std::path::Path) -> impl Iterator<Item = OsString> {
    let found = std::fs::read_dir(directory).into_iter().flatten().flatten();
    found.map(|entry| entry.file_name()).filter(|name| name.as_encoded_bytes().starts_with(b"llvmcache-"))
}

pub(super) fn note(text: &str) {
    WATCH.with(|slot| {
        if let Some(watch) = slot
            && watch.caller != std::thread::current().id()
        {
            watch.warnings.push(text.to_owned());
        }
    });
}

pub(super) fn forget() {
    let Some(watch) = WATCH.with(Option::take).filter(|watch| !watch.warnings.is_empty()) else { return };
    let added: Vec<_> = entries(&watch.directory)
        .filter(|name| !watch.before.contains(name))
        .map(|name| watch.directory.join(name))
        .map(|path| (std::fs::read(&path).unwrap_or_default(), path))
        .collect();
    // The plugin does not say which module it warns about, but the warning
    // can name a function, and the module's object has its symbol. Without
    // that, any module may be the one.
    let mut warned = vec![false; added.len()];
    for warning in &watch.warnings {
        let mut found = false;
        if let Some(name) = function(warning) {
            for ((object, _), warned) in added.iter().zip(&mut warned) {
                if memchr::memmem::find(object, name.as_bytes()).is_some() {
                    (*warned, found) = (true, true);
                }
            }
        }
        if !found {
            warned.fill(true);
            break;
        }
    }
    for ((_, path), _) in added.iter().zip(warned).filter(|(_, warned)| *warned) {
        let _ = std::fs::remove_file(path);
    }
}

/// The symbol a warning such as a large stack frame's ends with.
fn function(warning: &str) -> Option<&str> {
    let (_, name) = warning.trim_end().strip_suffix('\'')?.rsplit_once(" in function '")?;
    let symbol = |byte: u8| byte.is_ascii_alphanumeric() || b"_.$".contains(&byte);
    (!name.is_empty() && name.bytes().all(symbol)).then_some(name)
}

#[cfg(test)]
mod tests {
    use super::CacheEntries;

    fn left(warnings: &[&str]) -> Vec<String> {
        let directory = tempfile::tempdir().unwrap();
        let write = |name: &str, bytes: &str| std::fs::write(directory.path().join(name), bytes).unwrap();
        write("llvmcache-old", "main");
        let options = ["cache-dir=/other".to_owned(), format!("cache-dir={}", directory.path().display())];
        let watch = CacheEntries::watch(super::directory(&options).unwrap());
        write("llvmcache-main", "\0main\0");
        write("llvmcache-use", "\0use\0");
        write("other", "main");
        super::note("on the thread that reads the inputs");
        std::thread::scope(|scope| {
            scope.spawn(|| warnings.iter().for_each(|warning| super::note(warning)));
        });
        drop(watch);
        let mut left: Vec<_> = std::fs::read_dir(directory.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        left.sort();
        left
    }

    #[test]
    fn a_module_that_warned_leaves_the_cache() {
        let frame = "stack frame size (5000) exceeds limit (1000) in function 'main'";
        assert_eq!(left(&[]), ["llvmcache-main", "llvmcache-old", "llvmcache-use", "other"]);
        assert_eq!(left(&[frame]), ["llvmcache-old", "llvmcache-use", "other"]);
        for unknown in ["loop not vectorized", "frame in function 'gone'", "frame in function 'use(int)'"] {
            assert_eq!(left(&[frame, unknown]), ["llvmcache-old", "other"], "{unknown}");
        }
    }
}
