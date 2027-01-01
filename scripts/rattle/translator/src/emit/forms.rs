//! Report staged Rattle inputs independently of the kind of rewrite.
//! The inventory includes disabled modules. Neither a file suffix nor an
//! explicit dialect declaration is evidence of compilation or a theorem.
use super::walk;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

fn header(text: &[u8]) -> &'static str {
    // Classify the translator's own canonical headers. Never mistake a
    // comment, a string literal or a noncanonical spelling for a directive.
    let start = text.trim_ascii_start();
    if start.starts_with(b"#![dialect(Rust)]") {
        "rust_rt"
    } else if start.starts_with(b"#![dialect(Rattle)]") || !text.windows(7).any(|w| w == b"dialect") {
        "native_rt"
    } else {
        "unclassified_rt"
    }
}

#[derive(Default)]
struct Files {
    rs: usize,
    root: Option<&'static str>,
    rt: BTreeMap<String, &'static str>,
}

impl Files {
    fn visit(&mut self, base: &Path, dir: &Path) -> Result<()> {
        for entry in walk(dir)? {
            let file = entry.path();
            if entry.file_type()?.is_dir() {
                self.visit(base, &file)?;
                continue;
            }
            let relative = file.strip_prefix(base)?;
            match file.extension().and_then(|s| s.to_str()) {
                Some("rs") => {
                    self.rs += 1;
                    if relative == Path::new("main.rs")
                        && !base.join("lib.rs").try_exists()?
                        && !base.join("lib.rt").try_exists()?
                    {
                        ensure!(self.root.replace("binary_rs").is_none(), "two staged roots");
                    } else if relative == Path::new("lib.rs") {
                        ensure!(self.root.replace("rust_rs").is_none(), "two staged library roots");
                    }
                }
                Some("rt") => {
                    let kind = header(&fs::read(&file)?);
                    self.rt.insert(relative.to_str().context("non-UTF-8 Rattle module")?.to_owned(), kind);
                    if relative == Path::new("lib.rt") {
                        ensure!(self.root.replace(kind).is_none(), "two staged library roots");
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}

#[derive(Default)]
struct Counts {
    roots: BTreeMap<&'static str, usize>,
    modules: BTreeMap<&'static str, usize>,
    with_native: BTreeSet<String>,
}

fn inspect(root: &Path, label: &str, key: &str, counts: &mut Counts) -> Result<Value> {
    let path = root.join(label.trim_start_matches("//"));
    let src = path.join("src");
    let mut files = Files::default();
    files.visit(&src, &src)?;
    let kind = files.root.context("no staged library root")?;
    *counts.roots.entry(kind).or_default() += 1;
    for (path, &form) in &files.rt {
        if path != "lib.rt" {
            *counts.modules.entry(form).or_default() += 1;
        }
        if form == "native_rt" {
            counts.with_native.insert(key.to_owned());
        }
    }
    Ok(json!({"root":kind,"rs_files":files.rs,"rt_files":files.rt}))
}

pub(crate) fn package(root: &Path, label: &str) -> Result<Value> {
    inspect(root, label, label, &mut Counts::default())
}

pub(crate) fn inventory(root: &Path, labels: &BTreeMap<String, String>) -> Result<Value> {
    let mut counts = Counts::default();
    let mut packages = BTreeMap::new();
    let mut dependencies = BTreeMap::<String, BTreeSet<&str>>::new();
    for (name, label) in labels {
        let data = inspect(root, label, name, &mut counts)?;
        packages.insert(name, data);
        let dir = root.join(label.trim_start_matches("//"));
        for dep in crate::support::libraries(root, &dir)? {
            dependencies.entry(dep.label).or_default().insert(name);
        }
    }
    let mut support = BTreeMap::new();
    let mut shared = Counts::default();
    let mut users_of_native = BTreeSet::new();
    for (label, users) in dependencies {
        let files = inspect(root, &label, &label, &mut shared)?;
        if shared.with_native.contains(&label) {
            users_of_native.extend(users.iter().copied());
        }
        support.insert(label, json!({"sources":files,"used_by":users}));
    }
    Ok(json!({
        "scope":"Files staged under src, including disabled and test modules. Support packages are separate. Excludes the Rust reference tree, foreign code and any separately generated export producer. See the probe and verdict results for build status.",
        "root_counts":counts.roots,"packages":packages,"support":support,
        "module_counts": counts.modules, "support_root_counts": shared.roots,
        "support_module_counts":shared.modules,
        "native_rt":{"packages":counts.with_native,"support":shared.with_native,"direct_support_users":users_of_native}
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_form_is_per_file_and_excludes_rust_reference() -> Result<()> {
        let root = tempfile::tempdir()?;
        let pkg = root.path().join("pkg");
        let src = pkg.join("src");
        fs::create_dir_all(src.join("nested"))?;
        fs::create_dir(pkg.join("rust-reference"))?;
        fs::write(pkg.join("rust-reference/lib.rs"), "")?;
        fs::write(src.join("lib.rs"), "mod nested;")?;
        fs::write(src.join("nested/mod.rs"), "")?;
        fs::write(src.join("nested/helper.rt"), "pub fn body(){}")?;
        fs::write(src.join("contract.rt"), "#![dialect(Rust)]\n")?;
        fs::write(src.join("explicit.rt"), "#![dialect(Rattle)]\n")?;
        fs::write(src.join("comment.rt"), "// #![dialect(Rust)]\n")?;
        let labels = BTreeMap::from([("name".into(), "//pkg".into())]);
        let data = inventory(root.path(), &labels)?;
        assert_eq!(data["root_counts"], json!({"rust_rs":1}));
        assert_eq!(data["module_counts"], json!({"native_rt":2,"rust_rt":1,"unclassified_rt":1}));
        assert_eq!(data["native_rt"], json!({"packages":["name"],"support":[],"direct_support_users":[]}));
        assert_eq!(
            data["packages"]["name"],
            json!({"root":"rust_rs","rs_files":2,"rt_files":{
                "nested/helper.rt":"native_rt","explicit.rt":"native_rt","contract.rt":"rust_rt","comment.rt":"unclassified_rt"
            }})
        );
        fs::write(src.join("lib.rt"), "#![dialect(Rust)]\n")?;
        assert!(inventory(root.path(), &labels).is_err());
        fs::remove_file(src.join("lib.rs"))?;
        let after = inventory(root.path(), &labels)?;
        assert_eq!(after["root_counts"], json!({"rust_rt":1}));
        assert_eq!(after["module_counts"], data["module_counts"]);
        Ok(())
    }
}
