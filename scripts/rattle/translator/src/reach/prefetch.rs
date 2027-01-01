//! A prefetch primitive can be present solely because several linkers
//! share a library. Remove a whole unused family, never a live call or
//! just its body. Inlining can hide live calls from a mono inventory.
//! Follow every original expression reference across the application.
use super::*;

pub(super) const REASON: &str = "unused inline prefetch family";

pub(super) fn watch(graph: &Graph, selected: &BTreeSet<String>) -> Result<Vec<String>> {
    let mut names = vec![];
    let mut intrinsic = false;
    for n in selected {
        let p = &graph[n];
        if p.external {
            continue;
        }
        let file = p.src.join("lib.rs");
        if file.is_file() {
            let text = fs::read_to_string(file)?;
            if text.contains("prefetch") {
                intrinsic |= text.contains("_mm_prefetch");
                names.push(n.clone());
            }
        }
    }
    Ok(if intrinsic { names } else { vec![] })
}

// Spelling only nominates ordinary inline unit-returning helpers at the
// crate root. The seed needs a resolved call to the actual T0 intrinsic.
pub(super) fn sites(file: &syn::File) -> Vec<(Range<usize>, String)> {
    let mut out = vec![];
    let mut inspect = |sig: &syn::Signature, attrs: &[syn::Attribute], range| {
        if sig.ident.to_string().contains("prefetch")
            && sig.abi.is_none()
            && sig.asyncness.is_none()
            && sig.unsafety.is_none()
            && sig.constness.is_none()
            && matches!(sig.output, syn::ReturnType::Default)
            && attrs.iter().any(|a| a.path().is_ident("inline"))
            && attrs.iter().all(|a| ["cfg", "doc", "inline"].iter().any(|k| a.path().is_ident(k)))
        {
            out.push((range, sig.ident.to_string()));
        }
    };
    for item in &file.items {
        match item {
            syn::Item::Fn(f) => inspect(&f.sig, &f.attrs, f.span().byte_range()),
            syn::Item::Impl(i) if i.trait_.is_none() && i.unsafety.is_none() => {
                for item in &i.items {
                    if let syn::ImplItem::Fn(f) = item {
                        inspect(&f.sig, &f.attrs, f.span().byte_range());
                    }
                }
            }
            _ => (),
        }
    }
    out
}

pub(super) fn valid_owners(name: &str, owners: &[String]) -> bool {
    let Some(first) = owners.first().and_then(|o| o.splitn(3, ':').nth(2)) else { return false };
    // The legacy intrinsic call also has an anonymous hint constant.
    first.rsplit("::").next() == Some(name)
        && (owners.len() == 1
            || owners.len() == 2 && owners[1].splitn(3, ':').nth(2) == Some(&format!("{first}::{{constant#0}}")))
}

pub(super) fn plan(
    graph: &Graph,
    names: &[String],
    evidence: &BTreeMap<String, Evidence>,
) -> Result<BTreeMap<String, Vec<Cut>>> {
    let mut candidates = BTreeMap::new();
    let mut pending = vec![];
    for n in names {
        let ev = &evidence[&ident(n)];
        let path = graph[n].src.join("lib.rs");
        let Some(defs) = ev.defs.get(path.to_str().context("invalid prefetch source")?) else { continue };
        let text = fs::read_to_string(&path)?;
        let Ok(file) = syn::parse_file(&text) else { continue };
        if text.starts_with('\u{feff}') {
            continue;
        }
        for (range, name) in sites(&file) {
            let mut bodies = defs.iter().filter(|(byte, _)| range.contains(byte)).collect::<Vec<_>>();
            bodies.sort_by_key(|(byte, _)| byte);
            let owners = bodies.iter().map(|(_, owner)| owner.clone()).collect::<Vec<_>>();
            if !valid_owners(&name, &owners) {
                continue;
            }
            let at = format!("{}:{}", path.display(), bodies[0].0);
            if ev.calls.get(&owners[0]).is_some_and(|calls| {
                calls.iter().any(|(target, hint)| {
                    target.starts_with("core:") && target.ends_with(":std::arch::x86_64::_mm_prefetch") && hint == "3"
                })
            }) {
                pending.push(at.clone());
            }
            if bodies.iter().any(|(byte, owner)| {
                ev.used.contains(&format!("{}:{byte}", path.display()))
                    || definition(owner).is_ok_and(|key| ev.instances.contains(key))
            }) {
                continue;
            }
            let cut = Cut { path: path.clone(), range, owners, reason: REASON };
            ensure!(candidates.insert(at, (n, cut)).is_none(), "ambiguous prefetch owner");
        }
    }
    let mut cuts = BTreeMap::<String, Vec<Cut>>::new();
    let mut seen = BTreeSet::new();
    while let Some(at) = pending.pop() {
        if !seen.insert(at.clone()) {
            continue;
        }
        // An emitted instance, an unselected caller, an indirect use, or
        // an ordinary consumer keeps the entire family in the original.
        let Some((n, cut)) = candidates.remove(&at) else { return Ok(BTreeMap::new()) };
        let ev = &evidence[&ident(n)];
        for owner in &cut.owners {
            if let Some(from) = ev.references.get(definition(owner)?) {
                pending.extend(from.iter().cloned());
            }
        }
        cuts.entry(n.clone()).or_default().push(cut);
    }
    for group in cuts.values_mut() {
        group.sort_by_key(|cut| cut.range.start);
    }
    Ok(cuts)
}

// Each local check sees the original dependencies. A retained test in
// the caller can still refer to a removed dependency function, or start
// resolving to a different function after removal. The release recheck
// cannot see that test. Recompile callers against the whole projection.
pub(super) fn check_together(graph: &Graph, local: &crate::resolve::Resolver<'_>, edits: &Graph) -> Result<()> {
    if edits.len() < 2 {
        return Ok(());
    }
    let mut joined = graph.clone();
    joined.extend(edits.clone());
    let resolver = crate::resolve::Resolver::new(&joined)?;
    for (name, p) in edits {
        let dependencies = graph::closure(graph, std::slice::from_ref(name))?;
        if !edits.keys().any(|other| other != name && dependencies.contains(other)) {
            continue;
        }
        let id = ident(name);
        if local.test_evidence(&graph[name])?.is_some() {
            ensure!(resolver.supply_tests(&id, p)?, "missing projected test inputs for {name}");
        }
        for test in [false, true] {
            let isolated = local.function_fingerprints(&id, &graph[name], &p.src, test)?;
            resolver.check_lints(&id, p, &p.src, test)?;
            let together = resolver.function_fingerprints(&id, p, &p.src, test)?;
            check_removed_functions(&isolated, &together, &[])
                .with_context(|| format!("checking retained prefetch caller {name} (test={test})"))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{plan as hints, *};

    #[test]
    fn require_an_unused_family_across_the_whole_build() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        for (name, deps) in [
            ("app", "[workspace]\nmembers=['base','bridge','helper']\n[dependencies]\nbridge={path='bridge'}"),
            ("base", "[dev-dependencies]\nhelper={path='../helper'}"),
            ("helper", ""),
            ("bridge", "[dependencies]\nbase={path='../base'}"),
        ] {
            let path = if name == "app" { root.to_owned() } else { root.join(name) };
            fs::create_dir_all(path.join("src"))?;
            fs::write(
                path.join("Cargo.toml"),
                format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n{deps}\n"),
            )?;
        }
        fs::write(root.join("helper/src/lib.rs"), "pub fn expected() -> usize { 37 }")?;
        fs::write(
            root.join("base/src/lib.rs"),
            r#"
#[inline(always)]
fn prefetch_t0(p: *const i8) {
    use core::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
    unsafe { _mm_prefetch(p, _MM_HINT_T0) };
}
#[inline(always)]
pub fn prefetch<T>(v: &T) { prefetch_t0((v as *const T).cast()); }
#[inline]
pub fn prefetch_other() {}
pub fn keep() -> usize { 37 }
#[test]
fn check_value() { assert_eq!(keep(), helper::expected()); }
"#,
        )?;
        fs::write(
            root.join("bridge/src/lib.rs"),
            r#"
pub struct Entry<'a>(pub &'a u8);
impl<'a> Entry<'a> {
    #[inline]
    pub fn prefetch_record(&self) { base::prefetch(self.0); }
    pub fn keep(&self) -> usize { base::keep() + *self.0 as usize }
}
"#,
        )?;
        let main = root.join("src/main.rs");
        fs::write(&main, "fn main() { assert_eq!(bridge::Entry(&5).keep(), 42); }")?;
        assert!(Command::new("cargo").current_dir(root).arg("generate-lockfile").status()?.success());
        let wrapper = root.join("compiler");
        build_wrapper(&wrapper)?;
        let flags = ["--release".into(), "--bin".into(), "app".into()];
        let graph = graph::reach(root, &["app".into()], &flags)?.0;
        let selected = graph::closure(&graph, &["bridge".into()])?;
        let names = watch(&graph, &selected)?;
        assert_eq!(names, ["base", "bridge"]);
        let capture = |dir: &Path| trace_for(root, &wrapper, dir, "app", &flags, &names);
        let before = root.join("before");
        capture(&before)?;
        let mut evidence = read(&before, &names)?;
        assert!(hints(&graph, &names[..1], &evidence)?.is_empty());
        let families = hints(&graph, &names, &evidence)?;
        assert_eq!(families.len(), 2);
        assert_eq!(families["base"].len(), 2);
        assert_eq!(families["base"][0].owners.len(), 2);
        assert_eq!(families["bridge"].len(), 1);
        let resolver = crate::resolve::Resolver::new(&graph)?;
        let mut edits = Graph::new();
        for (n, cuts) in &families {
            let (projected, _) = local_check(&graph, &resolver, n, cuts, &root.join("local"))?;
            let source = fs::read_to_string(projected.src.join("lib.rs"))?;
            assert!(source.contains("fn keep(") && !source.contains("prefetch_t0"));
            if n == "base" {
                assert!(source.contains("fn prefetch_other("));
                assert!(resolver.test_evidence(&graph[n])?.is_some());
            }
            edits.insert(n.clone(), projected);
        }
        check_together(&graph, &resolver, &edits)?;
        let cuts = families.values().flatten().cloned().collect::<Vec<_>>();
        let after = root.join("after");
        overlay(&after, &cuts)?;
        capture(&after)?;
        compare(&before, &after, &cuts)?;
        let owner = &families["base"][0].owners[0];
        let key = definition(owner)?;
        evidence.get_mut("base").unwrap().instances.insert(key.into());
        assert!(hints(&graph, &names, &evidence)?.is_empty());
        evidence.get_mut("base").unwrap().instances.remove(key);
        let mut calls = evidence.get_mut("base").unwrap().calls.remove(owner).unwrap();
        assert!(hints(&graph, &names, &evidence)?.is_empty());
        let intrinsic = calls.iter_mut().find(|(name, _)| name.ends_with("::_mm_prefetch")).unwrap();
        intrinsic.1 = "2".into();
        evidence.get_mut("base").unwrap().calls.insert(owner.clone(), calls);
        assert!(hints(&graph, &names, &evidence)?.is_empty());

        // A reference outside the family is sufficient even if the
        // optimizer inlines the whole chain or the caller never runs.
        fs::write(main, "fn main() { bridge::Entry(&5).prefetch_record(); }")?;
        let live = root.join("live");
        capture(&live)?;
        assert!(hints(&graph, &names, &read(&live, &names)?)?.is_empty());

        // A cfg(test) caller is absent from the application trace.
        // The local check must still reject a stranded reference.
        let base = root.join("base/src/lib.rs");
        let text = fs::read_to_string(&base)?;
        fs::write(&base, format!("{text}\n#[cfg(test)] pub fn test_only() {{ prefetch(&0); }}\n"))?;
        let resolver = crate::resolve::Resolver::new(&graph)?;
        let error = local_check(&graph, &resolver, "base", &families["base"], &root.join("changed")).unwrap_err();
        assert!(format!("{error:#}").contains("cannot find function `prefetch`"), "{error:#}");

        // Even when both isolated checks pass, a test in a downstream
        // crate can refer to a removed upstream function.
        fs::write(&base, text)?;
        let bridge = root.join("bridge/src/lib.rs");
        let text = fs::read_to_string(&bridge)?;
        fs::write(&bridge, format!("{text}\n#[cfg(test)] pub fn test_only() {{ base::prefetch(&0); }}\n"))?;
        let resolver = crate::resolve::Resolver::new(&graph)?;
        let (caller, _) = local_check(&graph, &resolver, "bridge", &families["bridge"], &root.join("downstream"))?;
        edits.insert("bridge".into(), caller);
        let error = check_together(&graph, &resolver, &edits).unwrap_err();
        assert!(format!("{error:#}").contains("cannot find function `prefetch`"), "{error:#}");

        // Both versions of this test still type-check, but the inner
        // glob import no longer shadows the outer one.
        fs::write(
            bridge,
            text + r#"
#[cfg(test)]
mod downstream {
    mod backup { pub fn prefetch<T>(_: &T) { panic!("fallback"); } }
    use backup::*;
    #[test]
    fn uses_original() { use base::*; prefetch(&0); }
}
"#,
        )?;
        let resolver = crate::resolve::Resolver::new(&graph)?;
        let (caller, _) = local_check(&graph, &resolver, "bridge", &families["bridge"], &root.join("silent"))?;
        edits.insert("bridge".into(), caller);
        let error = check_together(&graph, &resolver, &edits).unwrap_err();
        assert!(format!("{error:#}").contains("changed retained typed MIR"), "{error:#}");
        Ok(())
    }
}
