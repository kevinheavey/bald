//! A Rattle-compatible view for the standard C string conversions. Keep
//! the generic parameter, return lifetime and method calls unchanged.
use super::*;

const HELPER: &str = include_str!("views.rs.in");
const BOUND: &str = "crate::__bald_c_str::AsCStr";

fn bound(text: &str) -> Result<()> {
    use syn::{GenericArgument, PathArguments, TraitBound, TraitBoundModifier};
    let item = syn::parse_str::<TraitBound>(text)?;
    let mut segments = item.path.segments.iter().rev();
    let last = segments.next().context("missing view trait")?;
    ensure!(
        matches!(item.modifier, TraitBoundModifier::None)
            && item.lifetimes.is_none()
            && item.paren_token.is_none()
            && segments.all(|s| s.arguments.is_empty()),
        "qualified C string view"
    );
    let PathArguments::AngleBracketed(g) = &last.arguments else { bail!("implicit C string view") };
    ensure!(
        g.args.len() == 1
            && matches!(g.args.first(),
       Some(GenericArgument::Type(Type::Path(p))) if p.qself.is_none()&&p.path.segments.iter().all(|s|s.arguments.is_empty())),
        "indirect C string view"
    );
    Ok(())
}

fn rewrite(src: &Path, before: &Inspection) -> Result<Vec<Value>> {
    let mut sites: BTreeMap<&Path, Vec<(&Site, &Range<usize>)>> = BTreeMap::new();
    for (site, loc) in &before.sites {
        ensure!(site.kind == "view", "unexpected C string declaration");
        sites.entry(&loc.file).or_default().push((site, &loc.span));
    }
    let mut changes = vec![];
    for (path, mut batch) in sites {
        let mut text = fs::read_to_string(path)?;
        batch.sort_by_key(|(_, r)| r.start);
        let mut limit = text.len();
        for (site, r) in batch.into_iter().rev() {
            ensure!(r.end <= limit, "overlapping C string views");
            let raw = text.get(r.clone()).context("missing C string bound")?;
            bound(raw).with_context(|| format!("inspecting C string bound on {}", site.owner))?;
            changes.push(json!({"file":path.strip_prefix(src)?,"byte":r.start,"end":r.end,"owner":site.owner,
                "parameter":site.details.parse::<u32>()?,"source_sha256":crate::reports::digest_bytes(raw.as_bytes())}));
            text.replace_range(r.clone(), BOUND);
            limit = r.start;
        }
        fs::write(path, text)?;
    }
    let root = src.join("lib.rs");
    let mut lib = fs::read_to_string(&root)?;
    lib.push('\n');
    lib.push_str(HELPER);
    fs::write(root, lib)?;
    Ok(changes)
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Option<Value>> {
    if !records.lines().any(|s| s == "c_string_view") {
        return Ok(None);
    }
    let check = |test, after| inspect(src, &r.c_string_views(id, p, src, test, after)?);
    let lib = check(false, false)?;
    let tests = check(true, false)?;
    ensure!(lib.sites == tests.sites, "different C string bounds in library and tests");
    let edits = rewrite(src, &lib)?;
    lib.compare(&check(false, true)?, false)?;
    tests.compare(&check(true, true)?, true)?;
    Ok(Some(json!({
        "rule":"C string views","classification":"experimental","edits":edits,
        "library":lib.summary(),"test":tests.summary(),"checked":["library","test"],
        "helper":{"source_sha256":crate::reports::digest_bytes(HELPER.as_bytes()),"bound":BOUND,
            "implementations":["&CStr","CString","Cow<'_, CStr>","&T","&mut T"]},
        "limit":"Generated AsCStr replaces the standard AsRef<CStr> bound. Other implementors require a separate check."
    })))
}
