//! A removed impl shifts rustc's anonymous sibling numbers. Match by the
//! exact compiler path below that impl, both source anchors, the unchanged
//! parent, and the number of removed earlier siblings. Never match by name.
use super::*;

#[derive(Default)]
pub(super) struct Renumber {
    forward: BTreeMap<String, String>,
    destinations: BTreeSet<String>,
    crates: BTreeSet<String>,
    targets: usize,
}

struct Entry {
    is_body: bool,
    scope: String,
    index: usize,
    block: String,
    body: String,
    owner: String,
    suffix: String,
}
fn entries(dir: &Path, unit: &str) -> Result<Vec<Entry>> {
    let file = dir.join(format!("{unit}.impls"));
    fs::read_to_string(&file)
        .with_context(|| format!("reading captured impls from {}", file.display()))?
        .lines()
        .map(|line| {
            let fields = line.split('\t').collect::<Vec<_>>();
            let [kind @ ("body" | "target"), scope, index, block, body, owner, suffix] = fields.as_slice() else {
                bail!("invalid impl record")
            };
            ensure!(owner.split_once(':').map(|(k, _)| k) == Some(unit), "incorrect impl crate");
            Ok(Entry {
                is_body: *kind == "body",
                scope: scope.to_string(),
                index: index.parse()?,
                block: block.to_string(),
                body: body.to_string(),
                owner: owner.to_string(),
                suffix: suffix.to_string(),
            })
        })
        .collect()
}
fn contains(c: &Cut, pos: &str) -> bool {
    matches!(location(pos), Some((path, b)) if c.path == Path::new(path) && c.range.contains(&b))
}
impl Renumber {
    pub(super) fn new(before: &Path, after: &Path, cuts: &[Cut]) -> Result<Self> {
        let mut result = Self::default();
        let mut units = BTreeSet::new();
        for c in cuts.iter().filter(|c| {
            (c.reason == super::markers::storage::STORAGE && !c.owners.is_empty())
                || matches!(
                    c.reason,
                    SLICE
                        | CONSTRUCTOR
                        | DEBUG
                        | "unsized trait argument"
                        | "unsized macro argument"
                        | super::markers::OMITTED
                        | super::markers::BOXED
                        | super::markers::views::IMPL
                        | super::unused_load::FORMAT
                )
        }) {
            let owner = c.owners.first().context("missing impl owner")?;
            units.insert(owner.split_once(':').context("invalid owner")?.0);
        }
        for unit in units {
            let original = entries(before, unit)?;
            let mut enclosing = BTreeSet::new();
            // A method-bearing projection can share its crate with an
            // omitted derive or a local impl inside an omitted function.
            // Supply the exact impl anchors of those deleted bodies. A
            // removed method in a retained impl never qualifies.
            let removed_headers = original
                .iter()
                .filter(|e| {
                    e.is_body
                        && cuts.iter().any(|c| {
                            matches!(
                                c.reason,
                                SLICE
                                    | DEBUG
                                    | UNWIND
                                    | CONSTRUCTOR
                                    | "private Unix extension implementations"
                                    | "unsized trait argument"
                                    | "unsized macro argument"
                            ) && contains(c, &e.block)
                                && contains(c, &e.body)
                                && c.owners.contains(&e.owner)
                        })
                })
                .map(|e| (e.scope.as_str(), e.index, e.block.as_str()))
                .collect::<BTreeSet<_>>();
            let unsupported = super::markers::verify(before, after, unit, cuts, &mut enclosing, &removed_headers)?;
            let mut omitted = unsupported.iter().map(|(s, n)| (s, *n)).collect::<BTreeSet<_>>();
            for e in original.iter().filter(|e| e.is_body) {
                if cuts.iter().any(|c| {
                    matches!(
                        c.reason,
                        SLICE | DEBUG | CONSTRUCTOR | "unsized trait argument" | "unsized macro argument"
                    ) && contains(c, &e.block)
                        && c.owners.contains(&e.owner)
                }) {
                    omitted.insert((&e.scope, e.index));
                }
            }
            ensure!(!omitted.is_empty(), "missing removed impl anchor in {unit}");
            let mut reduced = entries(after, unit)?.into_iter();
            for a in &original {
                if a.is_body && cuts.iter().any(|c| contains(c, &a.body) && c.owners.contains(&a.owner)) {
                    continue;
                }
                // Only an already justified deletion of the enclosing
                // impl can remove a constructor or const parameter.
                if !a.is_body && omitted.contains(&(&a.scope, a.index)) && cuts.iter().any(|c| contains(c, &a.block)) {
                    continue;
                }
                let b = reduced.next().context("missing impl body")?;
                let earlier = omitted.range((&a.scope, 0)..(&a.scope, a.index)).count();
                ensure!(
                    a.is_body == b.is_body
                        && a.scope == b.scope
                        && a.block == b.block
                        && a.body == b.body
                        && a.suffix == b.suffix
                        && a.index == b.index + earlier
                        && a.owner.splitn(3, ':').nth(2) == b.owner.splitn(3, ':').nth(2),
                    "impl identity changed in {}",
                    a.owner
                );
                if earlier == 0 {
                    ensure!(a.owner == b.owner, "unexplained impl identity change");
                } else {
                    let from = definition(&a.owner)?;
                    let to = definition(&b.owner)?;
                    ensure!(
                        from != to
                            && result.forward.insert(from.into(), to.into()).is_none()
                            && result.destinations.insert(to.into()),
                        "non-bijective impl mapping"
                    );
                    result.crates.insert(unit.to_owned());
                    result.targets += usize::from(!a.is_body);
                }
            }
            ensure!(reduced.next().is_none(), "unexpected impl body");
            for (from, to) in enclosing {
                ensure!(
                    result.forward.get(&from).unwrap_or(&from) == &to,
                    "unmatched enclosing method for a nested trait implementation in {unit}: {from} -> {to}"
                );
            }
        }
        Ok(result)
    }
    pub(super) fn count(&self) -> usize {
        self.forward.len() - self.targets
    }
    pub(super) fn target_count(&self) -> usize {
        self.targets
    }
    fn mapped<'a, 'b>(&'a self, name: &'b str) -> Option<(&'b str, &'a str)> {
        let (unit, tail) = name.split_once(':')?;
        if !self.crates.contains(unit) {
            return None;
        }
        let hash = tail.split_once(':')?.0;
        self.forward.get(hash).map(|to| (hash, to.as_str()))
    }
    // Only the typed identity columns may change, never the printed
    // paths, source anchors, inferred arguments or concrete instance.
    pub(super) fn translate(&self, line: &str) -> Option<String> {
        if self.forward.is_empty() {
            return None;
        }
        let mut parts = line.split('\t').collect::<Vec<_>>();
        let indices: &[usize] = match parts[0] {
            "M" => &[1],
            "D" => &[2],
            "R" => &[2, 4],
            _ => return None,
        };
        let mut changes = Vec::new();
        for &i in indices {
            let field = parts.get(i)?;
            if let Some((from, to)) = self.mapped(field) {
                changes.push((i, field.replacen(from, to, 1)));
            }
        }
        if changes.is_empty() {
            return None;
        }
        for (i, value) in &changes {
            parts[*i] = value;
        }
        Some(parts.join("\t"))
    }
    fn shifted_mono(&self, line: &str, new: bool) -> bool {
        if self.forward.is_empty() || !line.starts_with("M\t") {
            return false;
        }
        let Some(name) = line.split('\t').nth(1) else { return false };
        if new { definition(name).is_ok_and(|h| self.destinations.contains(h)) } else { self.mapped(name).is_some() }
    }
    // Rustc sorts instance records by identity. Only the relocated records
    // can move in that sequence. Compare them separately, with multiplicity.
    pub(super) fn records<'a>(
        &'a self,
        dir: &'a Path,
        file: &Path,
        new: bool,
        moved: &'a mut Vec<String>,
    ) -> Result<impl Iterator<Item = std::io::Result<String>> + 'a> {
        let input = streams::reader(&dir.join(file))?.lines();
        Ok(input.filter_map(move |row| {
            let Ok(line) = row else { return Some(row) };
            if self.shifted_mono(&line, new) {
                let item = if new { line } else { self.translate(&line).unwrap() };
                moved.push(item.replace(dir.join("build").to_str().unwrap(), "$BUILD"));
                None
            } else {
                Some(Ok(line))
            }
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn standalone_derive_still_shifts_sibling_implementations() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let repo = tmp.path();
        let src = repo.join("src");
        fs::create_dir(&src)?;
        fs::write(repo.join("Cargo.toml"), "[package]\nname='sample'\nversion='1.0.0'\nedition='2024'\n[workspace]\n")?;
        let file = src.join("main.rs");
        let input = "#[derive(Debug)]\nstruct Data(u8);\n#[derive(Debug,Eq,PartialEq)]\nstruct More;\nimpl More {fn out(&self)->u8{1}}\nimpl Data {fn out(&self)->u8{self.0}}\nfn main(){assert_eq!(Data(1).out(),1);}\n";
        fs::write(&file, input)?;
        ensure!(Command::new("cargo").current_dir(repo).args(["generate-lockfile", "--offline"]).status()?.success());
        let wrapper = repo.join("compiler");
        build_wrapper(&wrapper)?;
        let capture = |name: &str, cuts: &[Cut], change: bool| -> Result<PathBuf> {
            let dir = repo.join(name);
            overlay(&dir, cuts)?;
            if change {
                let target = dir.join("overlay").join(file.canonicalize()?.strip_prefix("/")?);
                let contents = fs::read_to_string(&target)?;
                fs::write(&target, contents.replace("Data(1).out()", "More   .out()"))?;
            }
            trace_for(repo, &wrapper, &dir, "sample", &[], &["sample".into()])?;
            Ok(dir)
        };
        let before = capture("before", &[], false)?;
        let cuts = plan(&src, &read(&before, &["sample".into()])?["sample"])?;
        assert!(matches!(cuts.as_slice(), [cut] if cut.reason==DEBUG), "{cuts:?}");
        let after = capture("after", &cuts, false)?;
        let comparison = compare(&before, &after, &cuts)?;
        assert!(comparison["renumbered_bodies"].as_u64().unwrap() >= 2, "{comparison}");
        let wrong = capture("wrong", &cuts, true)?;
        assert!(compare(&before, &wrong, &cuts).is_err());
        Ok(())
    }

    #[test]
    #[ignore = "requires the locked registry source and rustc-dev"]
    fn nested_guards_and_const_parameters_keep_their_exact_path() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let repo = tmp.path();
        fs::create_dir(repo.join("src"))?;
        fs::write(
            repo.join("Cargo.toml"),
            r#"
[package]
name="sample"
version="0.1.0"
edition="2024"
[dependencies]
allocator-api2="=0.2.21"
[workspace]
"#,
        )?;
        fs::write(
            repo.join("src/main.rs"),
            r#"
use allocator_api2::alloc::{Allocator,Global,Layout};
fn main() {
    let l=Layout::new::<u32>();
    let p=Global.allocate(l).unwrap();
    unsafe { Global.deallocate(p.cast(),l); }
}
"#,
        )?;
        ensure!(Command::new("cargo").current_dir(repo).args(["generate-lockfile", "--offline"]).status()?.success());
        let flags = ["--release".to_string()];
        let graph = crate::graph::load(repo, &["sample".into()], false, &flags)?;
        let unit = "allocator_api2".to_string();
        let package = &graph[&crate::graph::root_key(&graph, "allocator-api2@0.2.21")?];
        let wrapper = repo.join("compiler");
        build_wrapper(&wrapper)?;
        let capture = |name: &str, cuts: &[Cut]| -> Result<PathBuf> {
            let dir = repo.join(name);
            overlay(&dir, cuts)?;
            trace_for(repo, &wrapper, &dir, "sample", &flags, std::slice::from_ref(&unit))?;
            Ok(dir)
        };
        let before = capture("before", &[])?;
        let traces = read(&before, std::slice::from_ref(&unit))?;
        let cuts = plan(&package.src, &traces[&unit])?;
        assert_eq!(cuts.iter().filter(|c| c.reason == CONSTRUCTOR).count(), 2, "{cuts:#?}");
        let after = capture("after", &cuts)?;
        let stats = compare(&before, &after, &cuts)?;
        assert!(stats["renumbered_targets"].as_u64().unwrap() >= 3, "{stats}");
        let path = after.join("allocator_api2.impls");
        let text = fs::read_to_string(&path)?;
        for (old, new) in [
            ("data: Impl, disambiguator: 0", "data: Impl, disambiguator: 1"),
            ("ConstParam", "Changed"),
            ("Ctor(", "Other("),
        ] {
            let wrong = text.replacen(old, new, 1);
            assert_ne!(text, wrong, "missing {old}");
            fs::write(&path, wrong)?;
            assert!(compare(&before, &after, &cuts).is_err(), "{old}");
        }
        fs::write(&path, text)?;
        compare(&before, &after, &cuts)?;
        Ok(())
    }

    #[test]
    fn only_the_exact_impl_shift_is_accepted() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let repo = tmp.path();
        let src = repo.join("src");
        fs::create_dir(&src)?;
        fs::write(repo.join("Cargo.toml"), "[package]\nname='sample'\nversion='1.0.0'\nedition='2024'\n[workspace]\n")?;
        let code = r#"
use core::mem;
trait Storage {const ALIGN:usize; type Init; fn size()->usize;}
impl<T> Storage for T {const ALIGN:usize=mem::align_of::<T>();type Init=T;fn size()->usize{Self::ALIGN}}
impl<T> Storage for [T] {const ALIGN:usize=mem::align_of::<T>();type Init=usize;fn size()->usize{Self::ALIGN}}
pub struct First;
pub struct Other;
impl First {pub fn value()->u8{1}}
impl Other {pub fn value()->u8{1}}
fn main(){assert_eq!(First::value(),1);assert_eq!(u32::size(),4);}
"#;
        let path = src.join("main.rs");
        fs::write(&path, code)?;
        ensure!(Command::new("cargo").current_dir(repo).arg("generate-lockfile").status()?.success(), "lock failed");
        let wrapper = repo.join("driver");
        build_wrapper(&wrapper)?;
        let capture = |name: &str, cuts: &[Cut]| -> Result<PathBuf> {
            let dir = repo.join(name);
            fs::create_dir(&dir)?;
            fs::write(dir.join("sample.index"), "")?;
            overlay(&dir, cuts)?;
            trace(repo, &wrapper, &dir, "sample", &[])?;
            Ok(dir)
        };
        let before = capture("before", &[])?;
        let propose = |dir: &Path| plan(&src, &read(dir, &["sample".into()])?["sample"]);
        let cuts = propose(&before)?;
        assert_eq!(cuts.len(), 1, "{cuts:?}");
        let after = capture("after", &cuts)?;
        let stats = compare(&before, &after, &cuts)?;
        assert_eq!(stats["renumbered_bodies"], 2);
        let saved = fs::read_to_string(after.join("sample.impls"))?;
        fs::write(after.join("sample.impls"), saved.replace("ValueNs(\"value\")", "ValueNs(\"wrong\")"))?;
        assert!(compare(&before, &after, &cuts).is_err());
        fs::write(after.join("sample.impls"), saved)?;
        // Both calls have identical values and equal length. Only binding
        // and instance identity reveal the substitution.
        fs::write(&path, code.replace("First::value()", "Other::value()"))?;
        let changed = capture("changed", &cuts)?;
        assert!(compare(&before, &changed, &cuts).is_err());
        fs::write(&path, code.replace("u32::size()", "<[u32]>::size()"))?;
        let used = capture("used", &[])?;
        assert!(propose(&used)?.is_empty());
        fs::write(&path, code.replace("use core::mem;", "mod mem {pub const fn align_of<T>()->usize {4}}"))?;
        let shadow = capture("shadow", &[])?;
        assert!(propose(&shadow)?.is_empty());
        Ok(())
    }
}
