//! Carry the type witnesses requested by Rattle through actual Rust calls.
//! The generated dependency describes each relevant parameter by its
//! defining crate, full definition path, position and name.
use crate::{
    graph::{self, Package},
    projection::Executable,
    resolve::Resolver,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{ext::IdentExt, spanned::Spanned, visit::Visit};

const MANIFEST: &str = "identity.json";
const ALIAS: &str = "__bald_identity";
const CONTROL: &str = "\nmod __bald_identity { pub use ::core::marker::Sized as NotGeneric; }\n";
const TARGET: &str = "\nmod __bald_identity { pub use ::core::any::NotGeneric; }\n";

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Witness {
    Any,
    NotGeneric,
}
impl Witness {
    fn parse(name: &str) -> Result<Self> {
        match name {
            "Any" => Ok(Self::Any),
            "NotGeneric" => Ok(Self::NotGeneric),
            _ => bail!("unknown type identity requirement"),
        }
    }
    fn path(self) -> &'static str {
        match self {
            Self::Any => "::core::any::Any",
            Self::NotGeneric => "crate::__bald_identity::NotGeneric",
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
struct Need {
    name: String,
    endpoint: String,
    bounds: BTreeMap<Witness, String>,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Need>>;

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut plan = Plan::new();
    for row in records.lines().filter_map(|line| line.strip_prefix("identity\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [site, name, reason, kind, key] = fields.as_slice() else { bail!("invalid identity record") };
        let witness = Witness::parse(kind)?;
        match *reason {
            "existing" if witness == Witness::Any => continue,
            "direct" | "forwarded" => (),
            "ambiguous" => bail!("expanded or repeated TypeId parameter at {site}"),
            "projection" => bail!("unresolved type projection used for TypeId at {site}"),
            "compound" => bail!("Rattle error downcast requires a non-generic struct or enum at {site}"),
            _ => bail!("TypeId needs an existing sized, static parameter at {site}"),
        }
        let (file, at) = site.rsplit_once(':').context("missing identity location")?;
        let path = Path::new(file);
        ensure!(path.canonicalize()?.starts_with(src.canonicalize()?), "TypeId parameter outside staging");
        let need = plan.entry(path.strip_prefix(src)?.into()).or_default().entry(at.parse()?).or_insert_with(|| Need {
            name: name.to_string(),
            endpoint: key.to_string(),
            bounds: BTreeMap::new(),
        });
        ensure!(
            need.endpoint == *key && need.name == *name && need.bounds.insert(witness, reason.to_string()).is_none(),
            "repeated TypeId parameter at {site}"
        );
    }
    Ok(plan)
}

#[derive(Default)]
struct Declarations<'a> {
    named: BTreeMap<usize, &'a syn::TypeParam>,
    anonymous: BTreeMap<usize, &'a syn::TypeImplTrait>,
}
impl<'a> Visit<'a> for Declarations<'a> {
    fn visit_type_param(&mut self, p: &'a syn::TypeParam) {
        self.named.insert(p.ident.span().byte_range().start, p);
        syn::visit::visit_type_param(self, p);
    }
    fn visit_type_impl_trait(&mut self, p: &'a syn::TypeImplTrait) {
        self.anonymous.insert(p.span().byte_range().start, p);
        syn::visit::visit_type_impl_trait(self, p);
    }
}

fn insertion(decls: &Declarations<'_>, start: usize, name: &str) -> Result<(usize, &'static str)> {
    if name == "impl" {
        let decl = decls.anonymous.get(&start).context("expected an argument-position impl Trait")?;
        let end = decl.bounds.last().context("empty impl Trait")?.span().byte_range().end;
        return Ok((end, " + "));
    }
    let decl = decls.named.get(&start).context("expected an editable TypeId parameter")?;
    ensure!(decl.ident.unraw() == name && decl.attrs.is_empty(), "unexpected TypeId parameter at {start}");
    match decl.bounds.last() {
        Some(bound) => Ok((bound.span().byte_range().end, " + ")),
        None if decl.colon_token.is_none() => Ok((decl.ident.span().byte_range().end, ": ")),
        _ => bail!("empty bound list on TypeId parameter"),
    }
}

fn parameters(dir: &Path, unit: &str, provider: &Package) -> Result<BTreeSet<String>> {
    let mut all = BTreeSet::new();
    let spec: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;

    ensure!(
        spec["unit"] == unit
            && spec["package_id"] == provider.package_id
            && spec["features"] == json!(provider.features)
            && spec["source_sha256"] == crate::emit::hash(&provider.src)?,
        "different type identity provider {unit}"
    );
    let records: Vec<String> = serde_json::from_value(spec["parameters"].clone())?;
    ensure!(!records.is_empty(), "empty dependency identity inventory");
    for record in records {
        let (kind, key) = record.split_once('\t').context("missing dependency type identity")?;
        Witness::parse(kind)?;
        let fields = key.split('|').collect::<Vec<_>>();
        ensure!(
            fields.len() == 4
                && fields[0] == unit
                && fields[1].starts_with("::")
                && fields[2].parse::<u32>().is_ok()
                && !fields[3].is_empty()
                && !key.chars().any(char::is_control)
                && all.insert(record),
            "invalid dependency identity for {unit}"
        );
    }

    Ok(all)
}

// Reopen the exact Rust control used by apply(). The published source
// and its target-specific witness stay intact for Rattle and replay.
pub(crate) fn rust_control(
    src: &Path,
    unit: &str,
    provider: &Package,
    r: &Resolver<'_>,
) -> Result<Option<tempfile::TempDir>> {
    let dir = src.parent().context("missing identity package")?;
    let native = dir.join(crate::cpu::leaf::MANIFEST).try_exists()?;
    let witness = dir.join(MANIFEST).try_exists()?
        && parameters(dir, unit, provider)?.iter().any(|r| r.starts_with("NotGeneric\t"));
    let deref = dir.join(crate::dyn_views::CONTROL).try_exists()?;
    if !native && !witness && !deref {
        return Ok(None);
    }
    let temp = tempfile::tempdir()?;
    let copy = temp.path().join("src");
    let reference = dir.join("rust-reference/src");
    if deref {
        ensure!(!dir.join("rust-reference").is_symlink() && !reference.is_symlink(), "linked Rust dereference control");
    }
    crate::emit::copy(if deref { &reference } else { src }, &copy)?;
    // The observer selects the generated Rust metadata and helpers by
    // the neighbouring manifests. Resolving this copy against the
    // original dependencies would lose their forwarded methods.
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if entry.path().extension().is_some_and(|s| s == "json") {
            ensure!(entry.file_type()?.is_file(), "unexpected identity control manifest");
            fs::copy(entry.path(), temp.path().join(entry.file_name()))?;
        }
    }
    if deref {
        ensure!(!native, "native module needs a separate dereference control");
        crate::dyn_views::replay(dir, &copy, unit, provider, r, witness)?;
    } else if witness {
        let body = fs::read_to_string(copy.join("lib.rs"))?;
        ensure!(body.matches(TARGET).count() == 1 && !body.contains(CONTROL), "changed target error identity witness");
        fs::write(copy.join("lib.rs"), body.replace(TARGET, CONTROL))?;
    }
    if native {
        crate::cpu::leaf::restore(dir, &copy, provider)?;
    }

    Ok(Some(temp))
}

pub(crate) fn imports(root: &Path, p: &Package, labels: &BTreeMap<String, String>, r: &Resolver<'_>) -> Result<String> {
    let mut all = BTreeSet::new();
    for name in &p.deps {
        let Some(label) = labels.get(name) else { continue };
        if !label.starts_with("//bald_translated/") {
            continue;
        }
        let unit = graph::ident(name);
        let dir = crate::support::checked_package(root, label, &unit)?;
        if !dir.join(MANIFEST).try_exists()? {
            continue;
        }
        for record in parameters(&dir, &unit, r.identity_provider(name)?)? {
            ensure!(all.insert(record), "duplicate dependency identity for {unit}");
        }
    }
    Ok(all.into_iter().collect::<Vec<_>>().join("\n"))
}

pub(crate) fn publish_witness(src: &Path) -> Result<()> {
    let path = src.join("lib.rs");
    let body = fs::read_to_string(&path)?;
    ensure!(body.matches(CONTROL).count() == 1 && !body.contains(TARGET), "changed error identity control");
    fs::write(path, body.replace(CONTROL, TARGET))?;
    Ok(())
}

pub(crate) fn finalize(src: &Path, id: &str, p: &Package, changes: &[Value]) -> Result<()> {
    let mut parameters = BTreeSet::new();
    let mut restricted = false;
    for edit in changes.iter().filter(|e| e["rule"] == "type identity") {
        let key = edit["endpoint"].as_str().context("missing identity endpoint")?;
        let kind = edit["witness"].as_str().context("missing identity witness")?;
        restricted |= Witness::parse(kind)? == Witness::NotGeneric;
        ensure!(
            key.split('|').next() == Some(id) && parameters.insert(format!("{kind}\t{key}")),
            "ambiguous identity endpoint"
        );
    }
    if parameters.is_empty() {
        return Ok(());
    }
    // NotGeneric exists only in Rattle. Check the ordinary Rust program
    // with its existing Sized bound, then change just this alias.
    if restricted {
        publish_witness(src)?;
    }
    crate::save_json(
        &src.parent().context("missing identity package")?.join(MANIFEST),
        &json!({"unit":id,"package_id":p.package_id,"features":p.features,
            "source_sha256":crate::emit::hash(&p.src)?,"parameters":parameters}),
    )
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>, imports: &str) -> Result<Vec<Value>> {
    let inspect = |test| plan(src, &resolver.identities(id, p, src, test, imports)?);
    let sites = inspect(p.test)?;
    if sites.is_empty() {
        return Ok(vec![]);
    }
    ensure!(sites == inspect(!p.test)?, "TypeId parameters differ in test mode");
    if sites.values().flat_map(|f| f.values()).any(|n| n.bounds.contains_key(&Witness::NotGeneric)) {
        ensure!(p.edition != "2015", "a downcast witness needs Rust 2018 paths");
        let mut files = vec![];
        crate::specialize::files(src, &mut files)?;
        for file in files {
            ensure!(!fs::read_to_string(file)?.contains(ALIAS), "reserved identity module");
        }
    }
    let collect = |level| {
        Executable::collect(|test, remap| {
            resolver.body_fingerprints(id, p, src, test, remap, (level, "--bald-identity-mir"))
        })
    };
    for test in [false, true] {
        resolver.check_lints(id, p, src, test)?;
    }
    let before = [collect(0)?, collect(3)?];
    let mut changes = vec![];
    let mut restricted = BTreeSet::new();
    for (file, params) in sites {
        let path = src.join(&file);
        let mut source = fs::read_to_string(&path)?;
        let parsed = syn::parse_file(&source)?;
        let mut declarations = Declarations::default();
        declarations.visit_file(&parsed);
        let mut limit = source.len();
        for (start, need) in params.into_iter().rev() {
            let (end, mut prefix) = insertion(&declarations, start, &need.name)?;
            ensure!(start < end && end <= limit && source.is_char_boundary(end), "overlapping TypeId parameter edits");
            let mut text = String::new();
            for (witness, reason) in need.bounds {
                let addition = format!("{prefix}{}", witness.path());
                prefix = " + ";
                text.push_str(&addition);
                let (classification, verification, limit) = match witness {
                    Witness::Any => (
                        "compatibility",
                        "Resolved core Any and checked identical Rust MIR in both configurations.",
                        "Rattle also requires an identity witness at each instantiation.",
                    ),
                    Witness::NotGeneric => {
                        ensure!(restricted.insert(need.endpoint.clone()), "duplicate downcast parameter");
                        (
                            "experimental",
                            "Checked the Rust bodies with the existing Sized bound. Only the bound alias changes in Rattle.",
                            "Rattle permits an error downcast to a struct or enum without type parameters. Generic callers must carry this bound.",
                        )
                    }
                };
                changes.push(json!({"classification":classification,"rule":"type identity","file":file,"byte":start,
                    "parameter":need.name,"reason":reason,"addition":addition,"witness":format!("{witness:?}"),
                    "endpoint":need.endpoint,"verification":verification,"limit":limit}));
            }
            source.insert_str(end, &text);
            limit = start;
        }
        fs::write(path, source)?;
    }
    if !restricted.is_empty() {
        let root = src.join("lib.rs");
        fs::write(&root, fs::read_to_string(&root)? + CONTROL)?;
    }
    for test in [false, true] {
        resolver.check_lints(id, p, src, test)?;
        let after = inspect(test).context("checking additional Any bounds")?;
        let mut pending = restricted.clone();
        for need in after.values().flat_map(|f| f.values()) {
            ensure!(
                need.bounds.len() == 1
                    && need.bounds.contains_key(&Witness::NotGeneric)
                    && pending.remove(&need.endpoint),
                "unresolved TypeId bound"
            );
        }
        ensure!(pending.is_empty(), "missing downcast obligation");
    }
    let mut levels = vec![];
    for (level, old) in [0, 3].into_iter().zip(before) {
        levels.push(
            old.verify(&collect(level)?, src, p, "type identity", json!({"mir_opt_level":level}))
                .context("adding type identity bounds changed Rust MIR")?,
        );
    }
    changes[0]["levels"] = json!(levels);
    Ok(changes)
}

#[cfg(test)]
mod providers;
#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;

    const SAMPLE: &str = include_str!("../fixtures/reach/identity.rs");

    #[test]
    fn reaches_callbacks_and_trait_methods_only_from_type_id() -> Result<()> {
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let dir = tempfile::tempdir()?;
        let src = dir.path();
        let file = src.join("lib.rs");
        let pkg = Package { src: src.to_owned(), edition: "2024".into(), ..Default::default() };
        let run = |s: &str| -> Result<_> {
            fs::write(&file, s)?;
            let changes = apply(src, "ident", &pkg, &resolver, "")?;
            Ok((changes, fs::read_to_string(&file)?))
        };
        let (changes, output) = run(SAMPLE)?;
        assert_eq!(changes.len(), 5);
        assert_eq!(changes.iter().filter(|c| c["reason"] == "direct").count(), 1);
        for expected in ["A", "B", "C", "D", "E"] {
            assert!(changes.iter().any(|c| c["parameter"] == expected));
        }
        assert!(output.contains("Unrelated>(_: Unrelated)") && output.contains("<R: Kind,"));
        assert_eq!(run(&output)?, (vec![], output));

        let shadow = "struct TypeId; impl TypeId{fn of<T>()->Self{TypeId}} fn f<T:'static>(){TypeId::of::<T>();}";
        assert_eq!(run(shadow)?, (vec![], shadow.to_string()));
        let existing = "use core::any::{TypeId,Any as Known};fn f<T:Known>(){TypeId::of::<T>();}";
        assert_eq!(run(existing)?, (vec![], existing.to_string()));
        let cycle = "fn f<T:'static>(n:u8){if n==0 {let _ = core::any::TypeId::of::<T>();}else{g::<T>(n-1)}} fn g<U:'static>(n:u8){f::<U>(n)}";
        assert_eq!(run(cycle)?.0.len(), 2);
        let reject = |s: &str, why: &str| -> Result<()> {
            let err = run(s).unwrap_err();
            ensure!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
            Ok(())
        };
        let simple = "fn f<T:'static>(){let _ = core::any::TypeId::of::<T>();}";
        reject(&simple.replace("T:'static", "T:?Sized+'static"), "sized, static")?;
        let assoc = "trait Has { type Item: 'static; }";
        reject(
            &format!("{assoc} fn f<P: Has + 'static>(){{let _=core::any::TypeId::of::<P::Item>();}}"),
            "type projection",
        )?;
        reject(
            &format!("{assoc} {simple} fn g<P: Has + 'static>(){{let callback = f::<Option<P::Item>>; callback()}}"),
            "type projection",
        )?;
        let separate = format!("{assoc} {simple} fn noop<T>(){{}} fn g<P: Has>(){{noop::<P::Item>(); f::<u32>();}}");
        assert_eq!(run(&separate)?.0.len(), 1);
        assert_eq!(run("fn f<P:'static>() {let _=core::any::TypeId::of::<Option<P>>();}")?.0.len(), 1);
        reject(&format!("#[cfg(not(test))]{simple}"), "differ in test mode")?;
        reject(&format!("macro_rules! make{{()=>{{{simple}}}}} make!();"), "expanded or repeated")?;
        fs::write(src.join("shared.rs"), simple)?;
        reject("#[path=\"shared.rs\"] mod first; #[path=\"shared.rs\"] mod second;", "expanded or repeated")?;
        // A bound can change method lookup even if every type already
        // implements the trait. Both versions compile, so compare Rust MIR.
        reject(
            r#"
use core::any::TypeId;
trait Marker { fn type_id(&self) -> TypeId; }
impl<T> Marker for T {fn type_id(&self)->TypeId { TypeId::of::<u8>() }}
pub fn previous<T:'static>(x:&T)->(TypeId, TypeId){ (TypeId::of::<T>(),x.type_id()) }
"#,
            "changed Rust MIR",
        )?;
        Ok(())
    }
}
