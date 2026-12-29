//! Compile a crate and the crates it depends on as one.
//!
//! rustc gives the bodies of the crate that it compiles only. Each dependency
//! becomes a module with its name, and the paths in every file are changed to
//! match as the file is read. Lines stay where they are.
use rustc_hir::def::DefKind;
use rustc_lexer::{FrontmatterAllowed, TokenKind};
use rustc_middle::ty::TyCtxt;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

#[derive(Clone)]
pub struct Merged {
    /// The library that is translated, and its text with the other modules added.
    pub root: PathBuf,
    pub text: String,
    /// The name of that library.
    pub package: String,
    /// The crates that became modules.
    pub crates: Vec<Dependency>,
    /// The function bodies to leave out, as places in the changed text of a file.
    pub unclear: Vec<Unclear>,
}

/// A function of a dependency whose types rustc can't tell with all crates in one: a trait
/// has more implementations there than its own crate sees.
#[derive(Clone)]
pub struct Unclear {
    file: PathBuf,
    body: std::ops::Range<usize>,
}

/// What such a body calls instead, and what the build doesn't set.
pub const UNCLEAR: &str = "__unclear_types";

/// The functions of the merged crates whose bodies have an error.
pub fn unclear(tcx: TyCtxt<'_>, crates: &[Dependency]) -> Vec<Unclear> {
    let map = tcx.sess.source_map();
    let mut found = Vec::new();
    for id in tcx.hir_body_owners() {
        let span = tcx.hir_body_owned_by(id).value.span;
        let kind = matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn);
        if !kind || span.from_expansion() || tcx.typeck(id).tainted_by_errors.is_none() {
            continue;
        }
        let file = map.lookup_source_file(span.lo());
        let Some(path) = file.name.clone().into_local_path().and_then(|p| std::fs::canonicalize(p).ok()) else {
            continue;
        };
        if crates.iter().any(|c| c.holds(&path)) {
            let at = |pos: rustc_span::BytePos| (pos - file.start_pos).0 as usize;
            found.push(Unclear { file: path, body: at(span.lo())..at(span.hi()) });
        }
    }
    found
}

#[derive(Clone)]
pub struct Dependency {
    pub name: String,
    pub directory: PathBuf,
    /// The Cargo features that Bald's build turns on.
    pub features: Vec<String>,
    /// What the build sets for `env!`.
    pub env: Vec<(String, String)>,
}

impl Dependency {
    fn holds(&self, file: &Path) -> bool {
        file.starts_with(&self.directory) || self.env.iter().any(|(k, v)| k == "OUT_DIR" && file.starts_with(v))
    }
}

/// Where a file belongs.
struct Home<'a> {
    /// What `crate` means in it.
    path: String,
    /// Whether that is a way up from the file's own module, as several crates have it.
    up: bool,
    /// The dependency it is part of, which is built without its tests.
    dependency: Option<&'a Dependency>,
}

impl Merged {
    fn home(&self, file: &Path) -> Home<'_> {
        if let Some(found) = self.crates.iter().find(|c| c.holds(file)) {
            return Home { path: format!("crate::{}", found.name), up: false, dependency: Some(found) };
        }
        // Each integration test and benchmark is a crate of its own.
        let own = self.root.parent().unwrap().parent().unwrap();
        for (kind, directory) in [("it", "tests"), ("bench", "benches")] {
            if let Ok(rest) = file.strip_prefix(own.join(directory)) {
                let first = Path::new(rest.components().next().unwrap().as_os_str());
                let whole = rest.components().count() == 1 || own.join(directory).join(first).join("main.rs").exists();
                if whole {
                    let stem = first.file_stem().unwrap().to_str().unwrap().replace('-', "_");
                    return Home { path: format!("crate::{kind}_{stem}"), up: false, dependency: None };
                }
                let depth = rest.components().count() - usize::from(rest.ends_with("mod.rs"));
                return Home { path: vec!["super"; depth].join("::"), up: true, dependency: None };
            }
        }
        Home { path: "crate".into(), up: false, dependency: None }
    }

    fn rewrite(&self, file: &Path, text: &str) -> Result<String, String> {
        let home = self.home(file);
        let mut at = 0;
        let tokens: Vec<(TokenKind, &str)> = rustc_lexer::tokenize(text, FrontmatterAllowed::No)
            .map(|t| {
                let start = at;
                at += t.len as usize;
                (t.kind, &text[start..at])
            })
            .collect();
        let solid: Vec<usize> = (0..tokens.len())
            .filter(|&i| {
                !matches!(
                    tokens[i].0,
                    TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
                )
            })
            .collect();
        let word = |n: usize| solid.get(n).map_or("", |&i| tokens[i].1);
        let mut out: Vec<String> = tokens.iter().map(|(_, s)| (*s).to_owned()).collect();
        let macros = home.dependency.map(|from| (from, exported_macros(&from.directory.join("src"))));
        // For each open brace, whether it is that of a module.
        let mut braces = Vec::new();
        // How many parentheses of a `cfg` are open.
        let mut cfg = 0;
        for n in 0..solid.len() {
            let before = |k: usize| if n >= k { word(n - k) } else { "" };
            let line = || text[..tokens[..solid[n]].iter().map(|t| t.1.len()).sum()].matches('\n').count() + 1;
            let bad = |what: &str| Err(format!("{}:{}: unsupported: {what}", file.display(), line()));
            match word(n) {
                "(" if cfg > 0 || matches!(before(1), "cfg" | "cfg_attr") => cfg += 1,
                "(" if before(1) == "!" && before(2) == "cfg" => cfg += 1,
                ")" if cfg > 0 => cfg -= 1,
                "test" if cfg > 0 && home.dependency.is_some() => out[solid[n]] = "any()".into(),
                // Such a function needs no `cfg(test)` around it.
                "test" if before(1) == "[" && word(n + 1) == "]" && home.dependency.is_some() => {
                    out[solid[n]] = "cfg(any())".into();
                }
                "feature"
                    if cfg > 0
                        && word(n + 1) == "="
                        && let Some(from) = home.dependency =>
                {
                    let on = from.features.iter().any(|f| f == word(n + 2).trim_matches('"'));
                    out[solid[n]] = if on { "all()" } else { "any()" }.into();
                    out[solid[n + 1]].clear();
                    out[solid[n + 2]].clear();
                }
                "env"
                    if word(n + 1) == "!"
                        && let Some(from) = home.dependency =>
                {
                    let Some((_, value)) = from.env.iter().find(|(k, _)| k == word(n + 3).trim_matches('"')) else {
                        // This may be code for another system.
                        out[solid[n]] = "compile_error".into();
                        out[solid[n + 3]] =
                            "\"unsupported: reading this from the build's environment in a dependency\"".into();
                        continue;
                    };
                    out[solid[n]] = "concat".into();
                    out[solid[n + 3]] = format!("{value:?}");
                }
                // Each benchmark has its own, and here they are one crate.
                "global_allocator" if before(1) == "[" && home.path.starts_with("crate::bench_") => {
                    out[solid[n]] = "allow(dead_code)".into();
                }
                "option_env" if home.dependency.is_some() => {
                    return bad("reading the build's environment in a dependency");
                }
                "{" => braces.push(before(2) == "mod"),
                "}" => drop(braces.pop()),
                "crate" if home.up && before(1) != "extern" => {
                    if before(1) == "$" {
                        return bad("a macro in a file that several tests or benchmarks have");
                    }
                    let path = "super::".repeat(braces.iter().filter(|&&module| module).count()) + &home.path;
                    out[solid[n]] = if before(1) == "(" && word(n + 1) == ")" { format!("in {path}") } else { path };
                }
                "crate" if before(1) == "extern" || home.path == "crate" => {}
                "crate" if before(1) == "$" => {
                    out[solid[n - 1]].clear();
                    out[solid[n]].clone_from(&home.path);
                }
                "crate" if before(1) == "(" && word(n + 1) == ")" => out[solid[n]] = format!("in {}", home.path),
                "crate" => out[solid[n]].clone_from(&home.path),
                name if let Some((from, _)) = macros.as_ref().filter(|(_, all)| all.contains(name))
                    && (before(1) == "!" && before(2) == "macro_rules" || word(n + 1) == "!" && before(1) != ":") =>
                {
                    let root = if word(n + 1) == "!" { "crate::" } else { "" };
                    out[solid[n]] = format!("{root}{}", macro_name(from, name));
                }
                name => {
                    let own = name == self.package && home.dependency.is_some();
                    if !own && !self.crates.iter().any(|c| c.name == name) {
                        continue;
                    }
                    let path = word(n + 1) == ":" && word(n + 2) == ":" && word(n + 3) != ":";
                    let used = matches!(before(1), "use" | "{" | ",") && matches!(word(n + 1), "as" | ";" | "," | "}");
                    let used = used && (before(1) == "use" || word(n + 1) == "as");
                    let global = before(1) == ":" && before(2) == ":";
                    let inside = global && (matches!(before(3), ">") || is_word(before(3)) && !is_keyword(before(3)));
                    if (path || used) && !inside {
                        if global {
                            out[solid[n - 1]].clear();
                            out[solid[n - 2]].clear();
                        }
                        out[solid[n]] = if own { "crate".into() } else { format!("crate::{name}") };
                    }
                }
            }
        }
        let mut out = out.concat();
        let mut left: Vec<_> = self.unclear.iter().filter(|u| u.file == file).map(|u| u.body.clone()).collect();
        left.sort_by_key(|body| std::cmp::Reverse(body.start));
        for body in left {
            let lines = "\n".repeat(out[body.clone()].matches('\n').count());
            out.replace_range(body, &format!("{{ crate::{UNCLEAR}() {lines}}}"));
        }
        if let Some(from) = home.dependency
            && file == from.directory.join("src/lib.rs")
        {
            // An exported macro is at the root, whichever file it is in.
            for name in exported_macros(&from.directory.join("src")) {
                let at_root = macro_name(from, &name);
                out.push_str(&format!("\n#[allow(unused_imports)] pub use crate::{at_root} as {name};"));
            }
            out.push('\n');
        }
        Ok(out)
    }
}

/// The name at the root, where the crate that is translated may have the same one.
fn macro_name(from: &Dependency, name: &str) -> String {
    format!("{}_{name}", from.name)
}

fn exported_macros(directory: &Path) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for entry in std::fs::read_dir(directory).into_iter().flatten() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            names.extend(exported_macros(&path));
        } else if path.extension().is_some_and(|e| e == "rs") {
            let text = std::fs::read_to_string(&path).unwrap();
            for (at, _) in text.match_indices("#[macro_export]") {
                let name = text[at..].split_once("macro_rules!").expect("an exported macro").1.trim_start();
                names.insert(name.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect());
            }
        }
    }
    names
}

fn is_word(s: &str) -> bool {
    s.starts_with(|c: char| c.is_alphabetic() || c == '_')
}

fn is_keyword(s: &str) -> bool {
    matches!(
        s,
        "use"
            | "as"
            | "return"
            | "in"
            | "match"
            | "if"
            | "while"
            | "else"
            | "break"
            | "dyn"
            | "impl"
            | "mut"
            | "for"
            | "where"
    )
}

/// Reads the files of all merged crates.
pub struct Files {
    pub merged: Merged,
}

impl rustc_span::source_map::FileLoader for Files {
    fn file_exists(&self, path: &Path) -> bool {
        path.exists()
    }
    fn read_file(&self, path: &Path) -> std::io::Result<String> {
        if path.extension().is_none_or(|e| e != "rs") {
            return std::fs::read_to_string(path);
        }
        let read;
        let text = if path == self.merged.root {
            &self.merged.text
        } else {
            read = std::fs::read_to_string(path)?;
            &read
        };
        let full = std::fs::canonicalize(path)?;
        self.merged.rewrite(&full, text).map_err(|error| {
            eprintln!("{error}");
            std::io::Error::other(error)
        })
    }
    fn read_binary_file(&self, path: &Path) -> std::io::Result<std::sync::Arc<[u8]>> {
        std::fs::read(path).map(Into::into)
    }
    fn current_directory(&self) -> std::io::Result<PathBuf> {
        std::env::current_dir()
    }
}
