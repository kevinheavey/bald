//! Check a narrow LLVM save-temps bundle. The ordered bitcode files,
//! compiler and generated native objects are the trusted compiler boundary.
//! Verify symbol resolution and the native link, never code generation.
//! No plugins, compiler libraries or subprocesses execute here.
#![forbid(unsafe_code)]

mod bitcode;

use bald_validate::{
    Coverage as Native, Error,
    Error::{Contradiction, Unsupported},
    Options,
};
use bald_validate_elf::parse;
use bitcode::Binding;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Full,
    Thin,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Coverage {
    pub modules: usize,
    pub resolutions: usize,
    pub prevailing: usize,
    pub native_objects: usize,
    pub native: Native,
}

fn entry_refs(entry: &[u8]) -> Result<BTreeSet<&str>, Error> {
    let obj = parse(entry).map_err(|e| Unsupported(e.to_string()))?;
    let mut names = BTreeSet::new();
    for s in obj.symbols.iter().filter(|s| s.bind != 0) {
        if s.bind != 1 || s.vis != 0 || s.section != 0 && s.name != b"_start" {
            return Err(Unsupported("expected native entry with strong references only".into()));
        }
        if s.section == 0 {
            names.insert(std::str::from_utf8(s.name).map_err(|_| Unsupported("native symbol name".into()))?);
        }
    }
    if !obj.symbols.iter().any(|s| s.name == b"_start" && s.bind == 1 && s.section != 0) || names.is_empty() {
        return Err(Unsupported("native entry needs _start and external references".into()));
    }
    Ok(names)
}

fn winners<'a>(modules: &[bitcode::Module<'a>]) -> Result<BTreeMap<&'a str, usize>, Error> {
    let mut strong = BTreeSet::new();
    let mut winners = BTreeMap::new();
    for (i, module) in modules.iter().enumerate() {
        let mut names = BTreeSet::new();
        for &(name, binding) in &module.symbols {
            if !names.insert(name) || name == "_start" {
                return Err(Unsupported(format!("repeated or reserved symbol {name}")));
            }
            match binding {
                Binding::Undefined => {}
                Binding::Weak => {
                    winners.entry(name).or_insert(i);
                }
                Binding::Strong => {
                    if !strong.insert(name) {
                        return Err(Contradiction(format!("multiple strong definitions of {name}")));
                    }
                    winners.insert(name, i);
                }
            }
        }
    }
    Ok(winners)
}

// Exact module identities, order, symbol rows and LLVM resolution letters.
// Static links: prevailing (p), final definition in linkage unit (l),
// visible to regular native objects (x).
fn resolutions(
    files: &[(&str, &[u8])],
    modules: &[bitcode::Module<'_>],
    roots: &BTreeSet<&str>,
    winners: &BTreeMap<&str, usize>,
    recorded: &[u8],
) -> Result<usize, Error> {
    let mut lines = std::str::from_utf8(recorded)
        .map_err(|_| Contradiction("invalid resolution text".into()))?
        .split_terminator('\n');
    let mut count = 0;
    for (i, module) in modules.iter().enumerate() {
        let file = files[i].0;
        if lines.next() != Some(file) {
            return Err(Contradiction(format!("expected plugin module {file}")));
        }
        for &(name, _) in &module.symbols {
            let owner = *winners.get(name).ok_or_else(|| Unsupported(format!("external IR reference {name}")))?;
            let flags = match (i == owner, roots.contains(name)) {
                (true, true) => "plx",
                (true, false) => "pl",
                (false, false) => "l",
                (false, true) => return Err(Unsupported("nonprevailing externally referenced symbol".into())),
            };
            if lines.next() != Some(&format!("-r={file},{name},{flags}")) {
                return Err(Contradiction(format!("wrong plugin resolution for {file}:{name}")));
            }
            count += 1;
        }
    }
    if lines.next().is_some() {
        return Err(Contradiction("extra plugin resolution rows".into()));
    }
    Ok(count)
}

fn generated(
    mode: Mode,
    objects: &[&[u8]],
    winners: &BTreeMap<&str, usize>,
    roots: &BTreeSet<&str>,
) -> Result<(), Error> {
    let mut definitions = BTreeSet::new();
    for (i, bytes) in objects.iter().enumerate() {
        let object = parse(bytes).map_err(|e| Unsupported(format!("generated object {i}: {e}")))?;
        for s in object.symbols.iter().filter(|s| s.bind != 0) {
            let name = std::str::from_utf8(s.name).map_err(|_| Unsupported("generated symbol name".into()))?;
            let owner = *winners.get(name).ok_or_else(|| Unsupported(format!("new generated symbol {name}")))?;
            if s.section != 0
                && (mode == Mode::Thin && i != owner
                    || !definitions.insert(name)
                    || s.kind != 2
                    || object.sections.get(s.section).is_none_or(|sec| sec.flags & 4 == 0))
            {
                return Err(Contradiction(format!("wrong native definition for {name}")));
            }
        }
    }
    if let Some(name) = roots.difference(&definitions).next() {
        return Err(Contradiction(format!("missing externally visible {name}")));
    }
    Ok(())
}

/// Accept one native entry followed by ordered direct bitcode objects.
/// Supply one generated object for full LTO, or one per module in ThinLTO
/// input order. Capture these and the resolution file from the same
/// successful link in a fresh directory.
pub fn validate(
    mode: Mode,
    entry: &[u8],
    files: &[(&str, &[u8])],
    recorded: &[u8],
    objects: &[&[u8]],
    image: &[u8],
) -> Result<Coverage, Error> {
    if files.is_empty() || objects.len() != if mode == Mode::Full { 1 } else { files.len() } {
        return Err(Unsupported("wrong number of LTO modules or generated objects".into()));
    }
    let mut paths = BTreeSet::new();
    let mut modules = Vec::new();
    for &(file, bytes) in files {
        if file.is_empty() || file.contains([',', '\n', '\r', '\0']) || !paths.insert(file) {
            return Err(Unsupported("invalid or duplicate LTO input name".into()));
        }
        modules.push(bitcode::read(bytes, mode).map_err(|e| Unsupported(format!("{file}: {e}")))?);
    }
    if modules.iter().any(|m| m.producer != modules[0].producer) {
        return Err(Unsupported("mixed LLVM producers".into()));
    }
    let roots = entry_refs(entry)?;
    let winners = winners(&modules)?;
    let resolutions = resolutions(files, &modules, &roots, &winners, recorded)?;
    generated(mode, objects, &winners, &roots)?;
    let mut native = vec![entry];
    native.extend_from_slice(objects);
    let native = bald_validate::validate(&Options::default(), &native, image)?;
    Ok(Coverage {
        modules: modules.len(),
        resolutions,
        prevailing: winners.len(),
        native_objects: objects.len(),
        native,
    })
}
