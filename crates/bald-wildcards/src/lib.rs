//! Names of input files with `*` and `?`, which `link.exe` expands itself:
//! no shell does it on Windows. LuaJIT's build links `lj_*.obj`.
#![forbid(unsafe_code)]

use std::path::Path;

/// The files that `word` of an lld-link command line names, or none if it
/// has no wildcard, is an option, or names one file as it stands.
pub fn expand(word: &str) -> Option<Vec<String>> {
    if !word.contains(['*', '?']) || word.starts_with(['/', '-', '@']) || Path::new(word).exists() {
        return None;
    }
    let (directory, pattern) = word.split_at(word.rfind(['/', '\\', ':']).map_or(0, |at| at + 1));
    let pattern: Vec<char> = pattern.chars().map(folded).collect();
    let place = if directory.is_empty() { Path::new(".") } else { Path::new(directory) };
    let mut found: Vec<(Vec<char>, String)> = (std::fs::read_dir(place).ok()?.flatten())
        .filter(|entry| entry.path().is_file())
        .filter_map(|entry| entry.file_name().into_string().ok())
        .map(|name| (name.chars().map(folded).collect::<Vec<char>>(), name))
        .filter(|(name, _)| matches(&pattern, name))
        .collect();
    // The order in which NTFS keeps a directory.
    found.sort();
    Some(found.into_iter().map(|(_, name)| format!("{directory}{name}")).collect())
}

fn folded(c: char) -> char {
    c.to_uppercase().next().unwrap_or(c)
}

/// Whether `pattern` covers all of `name`, as `FindFirstFile` has it: a `?`
/// before a dot or the end may cover nothing, and so may a dot before a
/// wildcard at the end, which makes `*.*` every file.
///
/// On a mismatch, only the last `*` can take one more character, so this
/// takes `pattern * name` steps at most.
fn matches(pattern: &[char], name: &[char]) -> bool {
    let (mut p, mut n, mut star) = (0, 0, None);
    while n < name.len() {
        match pattern.get(p) {
            Some('*') => {
                star = Some((p, n));
                p += 1;
            }
            Some('?') if name[n] == '.' => p += 1,
            Some(&c) if c == '?' || c == name[n] => {
                p += 1;
                n += 1;
            }
            _ => {
                let Some((at, taken)) = star else { return false };
                star = Some((at, taken + 1));
                p = at + 1;
                n = taken + 1;
            }
        }
    }
    let rest = &pattern[p..];
    let wild = |at: usize| matches!(rest.get(at), Some('*' | '?'));
    (0..rest.len()).all(|at| wild(at) || rest[at] == '.' && wild(at + 1))
}

#[cfg(test)]
mod tests {
    use super::{expand, matches};

    fn covers(pattern: &str, name: &str) -> bool {
        matches(&pattern.chars().collect::<Vec<_>>(), &name.chars().collect::<Vec<_>>())
    }

    #[test]
    fn patterns_cover_whole_names() {
        let cover =
            "*= *=A A*C=ABBC A*B*C=AXBYBC ?=A LJ_*.OBJ=LJ_.OBJ **=A A??.OBJ=A2.OBJ ?= A?=A *.*=A A.?=A *.O?J=A.B.OBJ";
        let not = "=A A*C=ABCD A?C=AC *.OBJ=A.OBJX *A=AB A?.OBJ=A10.OBJ A.OBJ=A *.=A.B";
        for (cases, expected) in [(cover, true), (not, false)] {
            for (pattern, name) in cases.split(' ').map(|case| case.split_once('=').unwrap()) {
                assert_eq!(covers(pattern, name), expected, "{pattern} {name}");
            }
        }
    }

    #[test]
    fn files_come_in_the_order_of_the_directory() {
        let directory = tempfile::tempdir().unwrap();
        for name in ["lj_b.obj", "LJ_a.obj", "lj_c.obj", "lj_a.asm", "lib_a.obj"] {
            std::fs::write(directory.path().join(name), "").unwrap();
        }
        std::fs::create_dir(directory.path().join("lj_d.obj")).unwrap();
        let at = |name: &str| format!("{}/{name}", directory.path().display());
        let word = at("lj_*.obj");
        // Unix paths begin as options do.
        let relative = from_here(&word);
        let found = expand(&relative).unwrap();
        let names: Vec<_> = found.iter().map(|file| file.rsplit('/').next().unwrap()).collect();
        assert_eq!(names, ["LJ_a.obj", "lj_b.obj", "lj_c.obj"]);
        assert!(found.iter().all(|file| std::path::Path::new(file).is_file()));
        assert_eq!(expand(&from_here(&at("lj_a.obj"))), None);
        assert_eq!(expand("/out:*.exe"), None);
        assert_eq!(expand(&from_here(&at("none*.obj"))), Some(vec![]));
    }

    /// `path` from the current directory, so that no `/` begins it.
    fn from_here(path: &str) -> String {
        if cfg!(windows) {
            return path.to_owned();
        }
        let up = std::env::current_dir().unwrap().components().count() - 1;
        format!("{}{}", "../".repeat(up), &path[1..])
    }
}
