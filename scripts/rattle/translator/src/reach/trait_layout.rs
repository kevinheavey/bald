//! Layout constants in traits cannot depend on generic type parameters in
//! Rattle. In a closed graph only, expose the same intrinsic as a statically
//! dispatched, always-inline function. Rechecking *every* client is mandatory.
use super::*;
use crate::resolve::Resolver;
use syn::{ImplItem, Item, TraitItem};

use super::anchors::{Change, Edit};

#[derive(Default)]
struct Paths(BTreeSet<(usize, usize)>);
impl<'a> Visit<'a> for Paths {
    fn visit_expr_path(&mut self, e: &'a syn::ExprPath) {
        if e.attrs.is_empty()
            && e.qself.is_none()
            && e.path.leading_colon.is_none()
            && e.path.segments.len() == 2
            && e.path.segments.iter().all(|s| s.arguments.is_none())
        {
            let r = e.span().byte_range();
            self.0.insert((r.start, r.end));
        }
        syn::visit::visit_expr_path(self, e);
    }
}

fn inspect(original: &Path, file: &Path, ev: &Evidence, facts: &str) -> Result<Option<Change>> {
    let text = fs::read_to_string(file)?;
    let parsed = syn::parse_file(&text)?;
    let key = |ident: &syn::Ident| format!("{}:{}", file.display(), ident.span().byte_range().start);
    let docs = |attrs: &[syn::Attribute]| attrs.iter().all(|a| a.path().is_ident("doc"));
    let usize_type = |t: &Type| matches!(t,Type::Path(p) if p.path.is_ident("usize"));
    let source = original.to_str().context("invalid layout source")?;
    let mut result = None;
    for item in &parsed.items {
        let Item::Impl(i) = item else { continue };
        let Some((None, trait_path, _)) = &i.trait_ else { continue };
        let Some(name) = trait_path.get_ident() else { continue };
        let Some(param) = i.generics.type_params().next() else { continue };
        if i.generics.params.len() != 1
            || !param.bounds.is_empty()
            || i.generics.where_clause.is_some()
            || !matches!(&*i.self_ty,Type::Path(t) if t.path.is_ident(&param.ident))
            || i.unsafety.is_some()
            || i.defaultness.is_some()
            || !docs(&i.attrs)
        {
            continue;
        }
        for item in &i.items {
            let ImplItem::Const(c) = item else { continue };
            let Some((op, Type::Path(ty))) = layout_call(&c.expr) else { continue };
            if !ty.path.is_ident(&param.ident) || !usize_type(&c.ty) || !docs(&c.attrs) || c.defaultness.is_some() {
                continue;
            }
            let at = c.const_token.span.byte_range().start;
            let Some((_, owner)) = ev.defs[source].iter().find(|(b, _)| *b == at) else { continue };
            ensure!(
                matches!(ev.calls.get(owner).map(Vec::as_slice),Some([(callee,arg)]) if
                callee.starts_with("core:") && ["core","std"].iter().any(|k|callee.ends_with(&format!(":{k}::mem::{op}"))) && param.ident == arg.as_str()),
                "unrecognized layout intrinsic in {owner}"
            );
            let mut declarations = parsed.items.iter().filter_map(|t| {
                let Item::Trait(t) = t else { return None };
                (t.ident == *name
                    && t.generics.params.is_empty()
                    && t.unsafety.is_none()
                    && t.auto_token.is_none()
                    && docs(&t.attrs))
                .then_some(t)
            });
            let t = declarations.next().context("layout trait must be declared in the same module")?;
            ensure!(declarations.next().is_none(), "ambiguous layout trait");
            let declaration = t
                .items
                .iter()
                .find_map(|item| {
                    let TraitItem::Const(d) = item else { return None };
                    (d.ident == c.ident && d.default.is_none() && docs(&d.attrs) && usize_type(&d.ty)).then_some(d)
                })
                .context("unsupported layout declaration")?;
            let scope = key(&t.ident);
            let member = key(&declaration.ident);
            let implementation = key(&c.ident);
            let impls = format!("implementation\t{scope}\t");
            let impl_span = format!("{}:{}", file.display(), i.impl_token.span.byte_range().start);
            let mappings = format!("implements\t{member}\t");
            ensure!(
                facts.lines().filter_map(|l| l.strip_prefix(&impls)).eq([impl_span.as_str()])
                    && facts.lines().filter_map(|l| l.strip_prefix(&mappings)).eq([implementation.as_str()]),
                "need one compiler-resolved blanket implementation"
            );
            ensure!(!facts.lines().any(|l| l == format!("pattern\t{member}")), "layout constant used in pattern");
            let mut keyword = Edit::token(&c.const_token, "#[inline(always)] fn");
            keyword.prefix = keyword.replacement.len() - 2;
            let mut edits = vec![
                Edit::token(&declaration.const_token, "fn"),
                Edit::token(&declaration.colon_token, "() ->"),
                keyword,
                Edit::token(&c.colon_token, "() ->"),
                Edit::token(&c.eq_token, "{"),
                Edit::token(&c.semi_token, " }"),
            ];
            let mut paths = Paths::default();
            paths.visit_file(&parsed);
            let prefix = format!("associated\tconstant\t{scope}\t{member}\t");
            let mut reads = 0;
            for read in facts.lines().filter_map(|l| l.strip_prefix(&prefix)) {
                let (lo, hi) = read.split_once('\t').context("unrecognized read")?;
                let (a, lo) = location(lo).context("expanded layout read")?;
                let (b, hi) = location(hi).context("expanded layout read")?;
                ensure!(
                    a == b && Path::new(a) == file && paths.0.contains(&(lo, hi)),
                    "layout read must be a direct path in the same file"
                );
                edits.push(Edit { range: hi..hi, replacement: "()".into(), prefix: 0 });
                reads += 1;
            }
            ensure!(reads > 0, "no direct layout reads");
            edits.sort_by_key(|e| e.range.start);
            for pair in edits.windows(2) {
                ensure!(
                    pair[0].range.end <= pair[1].range.start && pair[0].range.start != pair[1].range.start,
                    "overlapping layout changes"
                );
            }
            ensure!(result.is_none(), "ambiguous layout changes");
            result = Some(Change {
                file: PathBuf::new(),
                path: original.to_owned(),
                edits,
                report: json!({"trait":name.to_string(),"member":c.ident.to_string(),"intrinsic":op.to_string(),
                    "reads":reads,"rule":"inline blanket layout function","scope":"selected application only"}),
            })
        }
    }
    Ok(result)
}

pub(super) fn apply(
    ev: &Evidence,
    original: &Path,
    id: &str,
    p: &graph::Package,
    resolver: &Resolver<'_>,
) -> Result<Option<Change>> {
    ensure!(p.src.canonicalize()? != original.canonicalize()?, "layout needs a private copy");
    let mut result = None;
    let mut facts = None;
    for path in ev.defs.keys() {
        let Ok(relative) = Path::new(path).strip_prefix(original) else { continue };
        let file = p.src.join(relative);
        ensure!(file.canonicalize()?.starts_with(p.src.canonicalize()?), "layout source escapes staging");
        let text = fs::read_to_string(&file)?;
        if !text.contains("trait")
            || !text.contains("const")
            || !(text.contains("align_of") || text.contains("size_of"))
        {
            continue;
        }
        if facts.is_none() {
            facts = Some(resolver.inspect(id, p, &p.src)?)
        }
        if let Some(mut proposal) = inspect(Path::new(path), &file, ev, facts.as_deref().unwrap())? {
            ensure!(result.is_none(), "multiple layout files");
            proposal.file = relative.into();
            proposal.report["source"] = json!(relative);
            result = Some(proposal);
        }
    }
    if let Some(change) = &result {
        crate::script::check_locations(&p.src)?;
        let file = p.src.join(&change.file);
        let mut text = fs::read_to_string(&file)?;
        for edit in change.edits.iter().rev() {
            text.replace_range(edit.range.clone(), &edit.replacement);
        }
        fs::write(file, text)?;
        resolver.inspect(id, p, &p.src).context("checking layout function")?;
    }
    Ok(result)
}
