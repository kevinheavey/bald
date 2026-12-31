//! A local trait method guarded by a checked usize predecessor. Keep
//! the assertion. Move only the inline arithmetic to concrete associated
//! constants and require a witness on the implementation and its parents.
use super::*;
use crate::{reports::digest_bytes, test_scope::TestScope};
use anchors::{Change, Edit};
use syn::{Expr, GenericParam, ImplItem, ImplItemFn, Item, Stmt};

fn matches_param(expr: &Expr, name: &str) -> bool {
    matches!(expr,Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident(name))
}
fn one(expr: &Expr) -> bool {
    matches!(expr,Expr::Lit(l) if l.attrs.is_empty() && matches!(&l.lit,syn::Lit::Int(n) if n.to_string()=="1"))
}

fn expression(f: &ImplItemFn, guard: &Guard) -> Result<Range<usize>> {
    let param = &guard.function.param;
    let [Stmt::Macro(check), Stmt::Expr(Expr::MethodCall(call), None)] = f.block.stmts.as_slice() else {
        bail!("expected an assertion and a single tail call")
    };
    let condition = check.mac.parse_body::<syn::ExprBinary>()?;
    ensure!(
        check.attrs.is_empty()
            && check.mac.path.is_ident("assert")
            && check.semi_token.is_some()
            && condition.attrs.is_empty()
            && matches!(condition.op, syn::BinOp::Ge(_))
            && matches_param(&condition.left, param)
            && one(&condition.right),
        "expected a positive width assertion"
    );
    let Some(Expr::Const(block)) = call.args.first() else { bail!("missing inline predecessor") };
    let [Stmt::Expr(Expr::Binary(op), None)] = block.block.stmts.as_slice() else {
        bail!("expected a single subtraction")
    };
    let range = block.span().byte_range();
    ensure!(
        call.attrs.is_empty()
            && call.method == "saturating_sub"
            && call.args.len() == 1
            && call.turbofish.is_none()
            && range.start == guard.expression
            && block.attrs.is_empty()
            && op.attrs.is_empty()
            && matches!(op.op, syn::BinOp::Sub(_))
            && matches_param(&op.left, param)
            && one(&op.right),
        "unsupported inline predecessor"
    );
    Ok(range)
}

fn declarations(marker: &str, values: &BTreeSet<usize>) -> Result<String> {
    let mut code = format!("\nstruct {marker}<const N:usize>;\ntrait {marker}Bound {{ const VALUE:usize; }}\n");
    for n in values {
        ensure!(*n != 0, "zero would overflow the original inline constant");
        code.push_str(&format!("impl {marker}Bound for {marker}<{n}> {{ const VALUE:usize = {n} - 1; }}\n"));
    }
    Ok(code)
}

pub(super) fn write(
    p: &Package,
    copy: &Package,
    guard: &Guard,
    sites: &BTreeSet<Site>,
    regular: &BTreeSet<usize>,
    values: BTreeSet<usize>,
) -> Result<Applied> {
    let method = &guard.function;
    let path = method.file.strip_prefix(&p.src)?;
    ensure!(method.file.canonicalize()? == method.file && !path.as_os_str().is_empty(), "unverified predecessor path");
    let file = copy.src.join(path);
    let original = fs::read_to_string(&method.file)?;
    ensure!(fs::read_to_string(&file)? == original, "changed predecessor input");
    let marker = format!("__Width{}", &digest_bytes(method.key.as_bytes())[..10]);
    ensure!(!original.contains(&marker), "predecessor marker collision");
    let parsed = syn::parse_file(&original)?;
    let mut edits = vec![];
    let mut bounds = vec![];
    let mut found = None;
    for site in sites {
        ensure!(site.file == method.file, "local trait implementation in another file");
        let item = parsed
            .items
            .iter()
            .find_map(|item| match item {
                Item::Impl(i) if i.impl_token.span.byte_range().start == site.at => Some(i),
                _ => None,
            })
            .context("expected a top-level trait implementation")?;
        let param = &site.param;
        ensure!(
            item.defaultness.is_none()
                && item.unsafety.is_none()
                && item.trait_.as_ref().is_some_and(|v| v.0.is_none())
                && item.generics.where_clause.is_none()
                && item.generics.params.iter().any(|g| matches!(g,GenericParam::Const(c)
                if c.ident==param.as_str() && c.attrs.is_empty() && c.default.is_none()
                && matches!(&c.ty,Type::Path(t) if t.qself.is_none() && t.path.is_ident("usize")))),
            "unsupported predecessor implementation"
        );
        let at = item.brace_token.span.open().byte_range().start;
        ensure!(original[at + 1..].lines().next().unwrap_or("").trim().is_empty(), "predecessor bound moves code");
        edits.push(Edit { range: at..at, replacement: format!("where {marker}<{param}>: {marker}Bound "), prefix: 0 });
        bounds.push(json!({"parameter":param,"byte":site.at}));
        for child in &item.items {
            if let ImplItem::Fn(f) = child
                && f.sig.ident.span().byte_range().start == method.at
            {
                ensure!(method.param == *param && found.is_none(), "mismatched predecessor owner");
                found = Some(expression(f, guard)?);
            }
        }
    }
    let range = found.context("missing predecessor method")?;
    ensure!(!original[range.clone()].contains(['\n', '\r', '/']), "unsupported predecessor spelling");
    let param = method.param.clone();
    let replacement = format!("<{marker}<{param}> as {marker}Bound>::VALUE");
    edits.push(Edit { range: range.clone(), replacement, prefix: 0 });
    let code = declarations(&marker, &values)?;
    let report = json!({"source":path,"bounds":bounds,"marker":marker,"provider":method.unit(),
        "rule":"checked const predecessor","classification":"application subset","parameter":method.key,
        "checked":["library","test"],"selected_widths":regular,
        "additional_test_widths":values.difference(regular).collect::<Vec<_>>(),
        "limit":"Traits are available only for the recorded positive widths. An empty list supplies no implementation."});
    let patch = Change { file, path: method.file.clone(), edits, report };
    // DefPath strings in binding records include the defining module.
    let (_, local) = method.key.split_once("::").context("missing predecessor crate")?;
    let qualified = match local.rsplit_once("::") {
        Some((prefix, _)) => format!("{prefix}::{marker}"),
        None => marker,
    };
    let witness = Witness { param, values, kind: Kind::Predecessor };
    source::finish(patch, &original, Some(range), qualified, &code, Some(witness))
}

fn inspect(r: &Resolver<'_>, p: &Package, id: &str) -> Result<([Index; 2], Vec<String>)> {
    let lib = local(r, p, id, false)?;
    let (test, _) = TestScope::inspect(id, p, r, || r.widths(id, p, true))?;
    let mut tests = Index::default();
    tests.extend(&test.context("predecessor requires complete test observations")?)?;
    let mut forwards = vec![];
    for test in [false, true] {
        r.check_lints(id, p, &p.src, test)?;
        forwards.push(r.forward(id, p, &p.src, test)?);
    }
    Ok(([lib, tests], forwards))
}

pub(super) fn propose(
    graph: &Graph,
    order: &[String],
    index: &Index,
    guard: &Guard,
    sites: &BTreeSet<Site>,
    dir: &Path,
) -> Result<(String, Package, Applied)> {
    let key = &guard.function.key;
    let id = guard.function.unit();
    let name = order.iter().find(|n| ident(n) == id).context("predecessor outside the selected libraries")?;
    let p = &graph[name];
    ensure!(
        p.cargo_source.is_none() && !p.test && p.binaries.is_empty() && p.blockers.is_empty(),
        "predecessor needs an unmodified library"
    );
    let regular = index.instances.get(key).cloned().unwrap_or_default();
    let (modes, before) = inspect(&Resolver::new(graph)?, p, id)?;
    let mut values = regular.clone();
    for (mode, obs) in modes.iter().enumerate() {
        ensure!(obs.previous.get(guard) == Some(sites), "different predecessor bounds in mode {mode}");
        if let Some(ns) = obs.instances.get(key) {
            ensure!(mode == 1 || ns.is_subset(&regular), "uncaptured predecessor argument");
            values.extend(ns);
        }
    }
    let copy = crate::resources::snapshot(p, dir)?;
    let mut applied = write(p, &copy, guard, sites, &regular, values)?;
    let mut next = graph.clone();
    next.insert(name.clone(), copy.clone());
    let (changed, after) = inspect(&Resolver::new(&next)?, &copy, id)?;
    for (old, new) in modes.iter().zip(&changed) {
        ensure!(
            old.instances.get(key) == new.instances.get(key) && !new.previous.keys().any(|v| v.function.key == *key),
            "predecessor application changed concrete uses or retained a check"
        );
    }
    let n = crate::script::check_projected_locations(&p.src, &copy.src, &before, &after)?;
    applied.patch.report["tracked_references"] = json!(n);
    crate::resources::verify(&copy)?;
    Ok((name.clone(), copy, applied))
}
