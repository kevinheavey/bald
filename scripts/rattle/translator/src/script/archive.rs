//! Preserve a Cargo-built static library verbatim. Check the declarations
//! and symbol inventory, with no automatic FFI contracts or axioms.
use super::*;
mod dwarf;
mod lifecycle;
mod retention;
pub(super) mod source;
#[cfg(test)]
mod tests;
use crate::{reports::digest_bytes, resolve::Resolver};
use object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SymbolKind,
    read::{archive::ArchiveFile, elf::ElfFile64},
};

#[derive(Clone, Debug)]
pub(crate) struct Library {
    name: String,
    digest: String,
    exports: BTreeMap<String, String>,
    undefined: BTreeSet<String>,
    cargo: Option<Inventory>,
}

// A Cargo archive may include private implementation symbols that have no
// matching Rust import. Keep them separate from callable entry points. The
// translator's own small native bridges still require their exact exports.
#[derive(Clone, Debug, Default)]
struct Inventory {
    subdir: PathBuf,
    objects: BTreeMap<String, String>,
    labels: BTreeMap<String, String>,
    hidden: BTreeSet<String>,
    weak: BTreeSet<String>,
    debug: BTreeSet<String>,
    hooks: lifecycle::Hooks,
}

fn identifier(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn bytes(dir: &Path, name: &str) -> Result<Vec<u8>> {
    let path = dir.join(format!("lib{name}.a"));
    ensure!(
        dir.is_dir() && !dir.is_symlink() && path.is_file() && !path.is_symlink(),
        "expected a regular static archive in OUT_DIR"
    );
    Ok(fs::read(path)?)
}

fn archive_dir(root: &Path, subdir: &Path) -> Result<PathBuf> {
    let mut path = root.to_owned();
    ensure!(path.is_dir() && !path.is_symlink(), "invalid OUT_DIR for native archive");
    for part in subdir.components() {
        let std::path::Component::Normal(name) = part else { bail!("expected a subdirectory of OUT_DIR") };
        path.push(name);
        ensure!(path.is_dir() && !path.is_symlink(), "invalid native archive directory {}", path.display());
    }
    Ok(path)
}

impl Library {
    pub(crate) fn inspect(name: &str, data: &[u8]) -> Result<Self> {
        Self::scan(name, data, None)
    }

    fn scan(name: &str, data: &[u8], mut cargo: Option<Inventory>) -> Result<Self> {
        let archive = ArchiveFile::parse(data)?;
        ensure!(!archive.is_thin(), "thin archive depends on unstaged files");
        let mut exports = BTreeMap::new();
        let mut defined = BTreeMap::new();
        let mut internal = BTreeSet::new();
        let mut undefined = BTreeSet::new();
        let mut members = BTreeSet::new();
        for entry in archive.members() {
            let entry = entry?;
            let member = std::str::from_utf8(entry.name())?;
            ensure!(
                member.ends_with(".o") && !member.contains('/') && members.insert(member),
                "unexpected or duplicate archive member {member}"
            );
            let file = ElfFile64::<object::LittleEndian>::parse(entry.data(data)?)?;
            ensure!(
                file.architecture() == Architecture::X86_64 && file.kind() == ObjectKind::Relocatable,
                "expected x86-64 relocatable objects"
            );
            lifecycle::inspect(&file, member, cargo.as_mut())?;
            for symbol in file.symbols().filter(|s| s.is_global() || s.is_weak()) {
                let key = symbol.name()?;
                let object::SymbolFlags::Elf { st_info, st_other } = symbol.flags() else {
                    bail!("missing ELF symbol attributes for {key}")
                };
                ensure!(
                    identifier(key) && (st_other == 0 || (cargo.is_some() && st_other == 2)),
                    "unexpected native symbol {key}"
                );
                if symbol.is_weak() && symbol.is_undefined() {
                    ensure!(st_other == 0 && matches!(st_info, 0x20 | 0x22), "unexpected weak symbol {key}");
                    cargo.as_mut().context("weak reference in native bridge")?.weak.insert(key.to_owned());
                    continue;
                }
                if symbol.is_undefined() {
                    ensure!(matches!(st_info, 0x10..=0x12), "unsupported native reference {key}");
                    if st_other == 2 {
                        internal.insert(key.to_owned());
                    }
                    undefined.insert(key.to_string());
                    continue;
                }
                ensure!(
                    defined.insert(key.to_owned(), member.to_owned()).is_none(),
                    "duplicate native definition {key}"
                );
                if st_other == 2
                    && let Some(c) = &mut cargo
                {
                    c.hidden.insert(key.to_owned());
                }
                let section = file.section_by_index(symbol.section_index().context("expected ordinary section")?)?;
                use object::SectionKind;
                match (st_info, symbol.kind(), section.kind()) {
                    (0x22, SymbolKind::Text, SectionKind::Text)
                        if symbol.is_weak() && st_other == 0 && symbol.is_definition() && cargo.is_some() =>
                    {
                        ensure!(
                            symbol.size() > 0
                                && symbol.address().checked_add(symbol.size()).is_some_and(|n| n <= section.size()),
                            "invalid weak function {key}"
                        );
                        cargo.as_mut().unwrap().hooks.weak_functions.insert(key.into());
                    }
                    (0x16, SymbolKind::Tls, SectionKind::Tls | SectionKind::UninitializedTls)
                        if st_other == 2 && cargo.is_some() =>
                    {
                        ensure!(
                            symbol.size() > 0
                                && symbol.address().checked_add(symbol.size()).is_some_and(|n| n <= section.size())
                                && matches!(section.flags(),object::SectionFlags::Elf{sh_flags} if sh_flags==u64::from(object::elf::SHF_ALLOC|object::elf::SHF_WRITE|object::elf::SHF_TLS)),
                            "invalid thread-local definition {key}"
                        );
                        cargo.as_mut().unwrap().hooks.thread_locals.insert(key.into());
                    }
                    (0x12, SymbolKind::Text, SectionKind::Text) if symbol.is_definition() => {
                        exports.insert(key.to_owned(), member.to_owned());
                    }
                    (
                        0x11,
                        SymbolKind::Data,
                        SectionKind::Data | SectionKind::ReadOnlyData | SectionKind::UninitializedData,
                    ) if symbol.is_definition() && cargo.is_some() => {
                        cargo.as_mut().unwrap().objects.insert(key.to_owned(), member.to_owned());
                    }
                    // Named entry labels of internal assembly loops have no C
                    // type. They can never satisfy an import.
                    (0x10, _, SectionKind::Text) if st_other == 2 && cargo.is_some() => {
                        cargo.as_mut().unwrap().labels.insert(key.to_owned(), member.to_owned());
                    }
                    _ => bail!("expected an ordinary, strong C function or inventoried internal symbol for {key}"),
                }
            }
        }
        let mut index = BTreeMap::new();
        for item in archive.symbols()?.context("missing native archive symbol index")? {
            let item = item?;
            let key = std::str::from_utf8(item.name())?.to_owned();
            let member = std::str::from_utf8(archive.member(item.offset())?.name())?.to_owned();
            ensure!(index.insert(key, member).is_none(), "duplicate entry in native archive index");
        }
        ensure!(!exports.is_empty() && index == defined, "unindexed or missing archive symbols");
        ensure!(internal.iter().all(|key| defined.contains_key(key)), "unresolved hidden reference");
        if let Some(c) = &cargo {
            c.hooks.check(members.len())?;
            ensure!(
                c.hooks.weak_functions.is_disjoint(&internal) && c.hooks.weak_functions.is_disjoint(&undefined),
                "weak function cannot satisfy a strong reference"
            );
            ensure!(
                c.weak.iter().all(|k| !defined.contains_key(k) && !undefined.contains(k)),
                "weak and strong references to the same name"
            );
        }
        undefined.retain(|symbol| !defined.contains_key(symbol));
        Ok(Self { name: name.into(), digest: digest_bytes(data), exports, undefined, cargo })
    }

    pub(crate) fn report(&self) -> Value {
        let mut result = json!({"name":self.name,"sha256":self.digest,"definitions":self.exports,
            "undefined":self.undefined,"requires_review":true});
        if let Some(c) = &self.cargo {
            result["inventory"] = json!({"relative_search_path":c.subdir, "data_objects":c.objects,
                "internal_code_labels":c.labels,"hidden":c.hidden,"weak_undefined":c.weak,
                "members_with_debug_info":c.debug});
            if c.hooks.active() {
                result["inventory"]["startup"] = json!(c.hooks);
            }
        }
        result
    }
}

pub(super) fn read(dir: &Path, msg: &Value, log: &str) -> Result<Option<Library>> {
    if msg["linked_libs"] == json!([]) && msg["linked_paths"] == json!([]) {
        return Ok(None);
    }
    let names: Vec<String> = serde_json::from_value(msg["linked_libs"].clone())?;
    let [target] = names.as_slice() else { bail!("native link requirements: {names:?}") };
    let name = target.strip_prefix("static=").context("expected a static native library")?;
    let paths: Vec<String> = serde_json::from_value(msg["linked_paths"].clone())?;
    let [path] = paths.as_slice() else { bail!("expected one native search path") };
    let search = path.strip_prefix("native=").context("expected a native search path")?;
    let subdir = Path::new(search).strip_prefix(dir).context("expected static archive under OUT_DIR")?.to_owned();
    let actual = archive_dir(dir, &subdir)?;
    ensure!(identifier(name) && actual.as_os_str() == search, "expected only one static archive in OUT_DIR");
    let mut args = log
        .lines()
        .filter_map(|line| {
            let directive = line.trim().strip_prefix("cargo:")?.trim_start_matches(':');
            directive.starts_with("rustc-link-").then(|| directive.to_string())
        })
        .collect::<Vec<_>>();
    args.sort();
    ensure!(
        args == [format!("rustc-link-lib={target}"), format!("rustc-link-search={path}")],
        "unexpected Cargo link directives"
    );
    let cargo = Inventory { subdir, ..Default::default() };
    Ok(Some(Library::scan(name, &bytes(&actual, name)?, Some(cargo))?))
}

fn declarations(library: &Library, facts: &str) -> Result<BTreeMap<String, Value>> {
    let mut bindings = BTreeMap::new();
    for line in facts.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        let ["import", path, name, safety, signature, shape, _site] = fields.as_slice() else {
            bail!("unsupported C declaration or additional linkage: {line}")
        };
        ensure!(library.exports.contains_key(*name), "foreign import {path} is missing from the native archive");
        let abi: Value = serde_json::from_str(shape)?;
        let value = json!({"path":path,"safety":safety,"rust_declaration":signature,"abi":abi});
        ensure!(bindings.insert(name.to_string(), value).is_none(), "repeated native import {name}");
    }
    ensure!(!bindings.is_empty(), "archive has no matching foreign imports");
    let inventory = library.cargo.as_ref().context("missing Cargo archive inventory")?;
    let simple = bindings.keys().eq(library.exports.keys())
        && inventory.objects.is_empty()
        && inventory.labels.is_empty()
        && inventory.weak.is_empty()
        && inventory.hidden.is_empty()
        && !inventory.hooks.active()
        && bindings.values().all(|v| {
            let plain = |x: &Value| x.is_string() && x != "bool";
            v["abi"][3].is_null()
                && v["abi"][1].as_array().is_some_and(|args| args.iter().all(plain))
                && plain(&v["abi"][2])
        });
    ensure!(
        simple || bindings.keys().all(|k| inventory.debug.contains(&library.exports[k])),
        "extended native bindings need C type information for each imported function"
    );
    Ok(bindings)
}

pub(crate) fn stage(
    stage: &Path,
    p: &Package,
    id: &str,
    resolver: &Resolver<'_>,
    changes: &mut Vec<Value>,
) -> Result<String> {
    let Some(output) = &p.script else { return Ok(String::new()) };
    let Some(library) = &output.archive else { return Ok(String::new()) };
    let check = |root: &Path, test: bool, before: bool| {
        retention::bindings(library, &resolver.imports(id, p, root, test)?, before)
    };
    let original = check(&p.src, false, true)?;
    ensure!(original == check(&p.src, true, true)?, "native declarations or retention depend on cfg(test)");
    for test in [false, true] {
        ensure!(
            original == check(&stage.join("src"), test, false)?,
            "changed native declarations or retention in generated package"
        );
    }
    let (original, slot) = original;
    let inventory = library.cargo.as_ref().context("missing Cargo archive inventory")?;
    let data = bytes(&archive_dir(&output.dir, &inventory.subdir)?, &library.name)?;
    ensure!(digest_bytes(&data) == library.digest, "Cargo archive changed while translating");
    let mut record = library.report();
    record["unbound_functions"] =
        json!(library.exports.keys().filter(|k| !original.contains_key(*k)).collect::<Vec<_>>());
    record["type_checks"] = dwarf::check(&data, library, &original)?;
    record["bindings"] = json!(original);
    let extra = if let Some(slot) = slot {
        retention::stage(stage, &library.digest, &slot, &mut record)?
    } else {
        String::new()
    };
    fs::write(stage.join("native.a"), data)?;
    crate::save_json(&stage.join("native.json"), &record)?;
    changes.push(json!({"rule":"Cargo static archive","classification":"foreign","native":record}));
    Ok(rules(&library.digest, &crate::reports::digest(&stage.join("native.json"))?) + &extra)
}

pub(crate) fn rules(digest: &str, review: &str) -> String {
    format!(
        r#"genrule(
    name = "checked_native_{digest}",
    srcs = ["native.a", "native.json"],
    outs = ["libnative_{digest}.a"],
    cmd = "cp $(location native.a) $@ && printf '%s\\n' '{digest}  $@' '{review}  $(location native.json)' | sha256sum -c --quiet -",
)
cc_import(
    name = "native_{digest}",
    static_library = ":checked_native_{digest}",
)
"#
    )
}

pub(crate) fn retained(p: &Package) -> bool {
    p.script.as_ref().and_then(|s| s.archive.as_ref()).is_some_and(retention::active)
}

// Rattle's export archive carries ordinary cc_deps. An alwayslink
// object must also reach the final cc_binary link as a live dependency.
pub(crate) fn retained_target(p: &Package, label: &str) -> Option<String> {
    let archive = p.script.as_ref()?.archive.as_ref()?;
    retention::active(archive).then(|| format!("{label}:retained_{}", archive.digest))
}

pub(crate) fn dependencies(p: &Package) -> String {
    p.script
        .as_ref()
        .and_then(|s| s.archive.as_ref())
        .map(|a| {
            let target = if retention::active(a) { "retained" } else { "native" };
            format!("    cc_deps = [\":{target}_{}\"],\n", a.digest)
        })
        .unwrap_or_default()
}

#[cfg(test)]
pub(crate) fn reference_link(p: &Package, dir: &Path, cmd: &mut std::process::Command) -> Result<()> {
    let Some(output) = &p.script else { return Ok(()) };
    let Some(lib) = &output.archive else { return Ok(()) };
    let inventory = lib.cargo.as_ref().context("missing archive inventory")?;
    let data = bytes(&archive_dir(&output.dir, &inventory.subdir)?, &lib.name)?;
    ensure!(digest_bytes(&data) == lib.digest, "changed comparison archive");
    let dest = dir.join(format!("native-{}", lib.digest));
    fs::create_dir(&dest)?;
    fs::write(dest.join(format!("lib{}.a", lib.name)), data)?;
    cmd.arg(format!("-Lnative={}", dest.display())).arg(format!("-lstatic={}", lib.name));
    Ok(())
}
