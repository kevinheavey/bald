//! A smaller closed application can have *no* concrete type for a
//! private generic volatile load. Never guess an atomic width. Propose
//! removing the whole reverse-call closure only when every member is an
//! uninstantiated body in the same file. The normal overlay replay still
//! has to justify all removals, including impl identities and clients.
use super::*;
use syn::{ImplItem, Item};

pub(super) const LOAD: &str = "unused volatile load and its entry points";
pub(super) const FORMAT: &str = "unused Debug implementation calling a volatile load";

fn ordinary(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
}

fn private_load(f: &syn::ItemFn) -> bool {
    let sig = &f.sig;
    let Some(param) = sig.generics.type_params().next() else { return false };
    matches!(f.vis, syn::Visibility::Inherited)
        && sig.unsafety.is_some()
        && sig.abi.is_none()
        && sig.constness.is_none()
        && sig.asyncness.is_none()
        && sig.generics.params.len() == 1
        && ordinary(&f.attrs)
        && matches!(sig.inputs.first(),Some(syn::FnArg::Typed(t)) if sig.inputs.len()==1 &&
            matches!(&*t.ty,Type::Ptr(p) if matches!(&*p.elem,Type::Path(s) if s.path.is_ident(&param.ident))))
        && matches!(&sig.output,syn::ReturnType::Type(_,t) if matches!(&**t,Type::Path(p) if p.path.is_ident(&param.ident)))
}

// Include attributes and docs in the masked range, but anchor the item
// at rustc's definition span. Do not follow macro, trait-default, or
// cross-file callers. A trait method requires removing its entire impl.
fn callers(parsed: &syn::File) -> BTreeMap<usize, (Range<usize>, bool)> {
    let mut result = BTreeMap::new();
    for item in &parsed.items {
        let Item::Impl(i) = item else { continue };
        if !ordinary(&i.attrs) || i.defaultness.is_some() || i.unsafety.is_some() {
            continue;
        }
        let trait_impl = i.trait_.is_some();
        if trait_impl && i.items.len() != 1 {
            continue;
        }
        for part in &i.items {
            let ImplItem::Fn(f) = part else { continue };
            if !ordinary(&f.attrs)
                || f.defaultness.is_some()
                || f.sig.abi.is_some()
                || f.sig.constness.is_some()
                || f.sig.asyncness.is_some()
                || f.sig.receiver().is_none()
            {
                continue;
            }
            let span = if trait_impl { i.span() } else { f.span() };
            let start = if matches!(f.vis, syn::Visibility::Inherited) { f.sig.span() } else { f.vis.span() };
            result.insert(start.byte_range().start, (span.byte_range(), trait_impl));
        }
    }
    result
}

pub(super) fn plan(src: &Path, ev: &Evidence) -> Result<Vec<Cut>> {
    if ev.volatile.len() != 1 {
        return Ok(vec![]);
    }
    let root = ev.volatile.first().unwrap();
    if ev.by_definition.contains_key(definition(root)?) {
        return Ok(vec![]);
    }
    let mut found = ev.defs.iter().flat_map(|(path, defs)| {
        defs.iter().filter_map(move |(offset, name)| (name == root).then_some((path, *offset)))
    });
    let Some((path, start)) = found.next() else { return Ok(vec![]) };
    if found.next().is_some() || !Path::new(path).starts_with(src) {
        return Ok(vec![]);
    }
    let text = fs::read_to_string(path)?;
    ensure!(
        !text.starts_with('\u{feff}') && Path::new(path).canonicalize()?.starts_with(src.canonicalize()?),
        "invalid unused load source"
    );
    let file = syn::parse_file(&text)?;
    let Some(entry) = file.items.iter().find_map(|item| match item {
        Item::Fn(f) if f.sig.span().byte_range().start == start && private_load(f) => Some(f.span().byte_range()),
        _ => None,
    }) else {
        return Ok(vec![]);
    };
    let mut sites = callers(&file);
    sites.insert(start, (entry, false));
    let mut pending = vec![start];
    let mut cuts = Vec::new();
    let mut seen = BTreeSet::new();
    while let Some(at) = pending.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some((range, trait_impl)) = sites.remove(&at) else { return Ok(vec![]) };
        let mut bodies = ev.defs[path].iter().filter(|(b, _)| range.contains(b));
        let Some((byte, owner)) = bodies.next() else { return Ok(vec![]) };
        if *byte != at || bodies.next().is_some() {
            return Ok(vec![]);
        }
        let owners = vec![owner.clone()];
        let hash = definition(owner)?;
        if ev.used.contains(&format!("{path}:{at}"))
            || ev.instances.contains(hash)
            || ev.by_definition.contains_key(hash)
            || (trait_impl && !debug_owner(&owners))
        {
            return Ok(vec![]);
        }
        for caller in ev.references.get(hash).into_iter().flatten() {
            let Some((source, point)) = location(caller) else { return Ok(vec![]) };
            if source != path {
                return Ok(vec![]);
            }
            pending.push(point);
        }
        cuts.push(Cut { path: PathBuf::from(path), range, owners, reason: if trait_impl { FORMAT } else { LOAD } });
    }
    Ok(cuts)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_unresolved_or_concrete_caller_in_a_volatile_family() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let repo = temp.path();
        let src = repo.join("src");
        fs::create_dir(&src)?;
        fs::write(repo.join("Cargo.toml"), "[package]\nname='sample'\nversion='1.0.0'\nedition='2024'\n[workspace]\n")?;
        let file = src.join("main.rs");
        let input = r#"#[derive(Debug)] struct Spare;
fn attempt<T>() {
    struct Guard;
    impl Drop for Guard {fn drop(&mut self){}}
    let _=std::panic::catch_unwind(||Guard);
}
struct Slot<T>(T);
unsafe fn peek<V:Copy>(p:*const V)->V{unsafe{core::ptr::read_volatile(p)}}
impl<T:Copy> Slot<T>{
    #[inline] pub fn read(&self)->T{unsafe{peek(&self.0)}}
    pub fn next(&self)->T{self.read()}
}
impl<T:Copy+core::fmt::Debug> core::fmt::Debug for Slot<T>{
   fn fmt(&self,f:&mut core::fmt::Formatter<'_>)->core::fmt::Result{
      f.debug_tuple("Slot").field(&self.read()).finish()
   }
}
impl<T:Copy> Slot<T>{fn keep(&self)->T{self.0}}
fn main(){assert_eq!(Slot(9u32).keep(),9);}
"#;
        fs::write(&file, input)?;
        ensure!(Command::new("cargo").current_dir(repo).args(["generate-lockfile", "--offline"]).status()?.success());
        let wrapper = repo.join("compiler");
        build_wrapper(&wrapper)?;
        let capture = |name: &str, cuts: &[Cut]| -> Result<PathBuf> {
            let dir = repo.join(name);
            overlay(&dir, cuts)?;
            trace_for(repo, &wrapper, &dir, "sample", &[], &["sample".into()])?;
            Ok(dir)
        };
        let original = capture("before", &[])?;
        let evidence = |dir: &Path| -> Result<Evidence> {
            read(dir, &["sample".into()])?.remove("sample").context("missing sample")
        };
        let mut ev = evidence(&original)?;
        let mut cuts = plan(&src, &ev)?;
        ensure!(cuts.len() == 4 && cuts.iter().filter(|c| c.reason == FORMAT).count() == 1, "{cuts:?}");
        let ordinary = super::super::plan(&src, &ev)?;
        ensure!(
            ordinary.iter().any(|c| c.reason == DEBUG) && ordinary.iter().any(|c| c.reason == UNWIND),
            "{ordinary:?}"
        );
        cuts.extend(ordinary);
        let after = capture("after", &cuts)?;
        compare(&original, &after, &cuts)?;
        let user = cuts.iter().find(|c| c.owners[0].ends_with("::next")).context("missing next")?;
        let hash = definition(&user.owners[0])?.to_string();
        ev.references.entry(hash.clone()).or_default().insert("unresolved".into());
        ensure!(plan(&src, &ev)?.is_empty());
        ev.references.remove(&hash);
        ev.instances.insert(hash);
        ensure!(plan(&src, &ev)?.is_empty());
        fs::write(&file, input.replace(".keep()", ".next()"))?;
        let live = capture("live", &[])?;
        ensure!(plan(&src, &evidence(&live)?)?.is_empty());
        Ok(())
    }
}
