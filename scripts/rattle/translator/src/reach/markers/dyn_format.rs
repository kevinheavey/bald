//! Rattle asks for traits on the pointer to a dyn object. Rust already
//! implements Display on that pointer by forwarding to the pointee. Only
//! move a single direct delegate, then check its method and every client.
use super::*;
use crate::{
    graph::Package,
    reach::anchors::{Change, Edit},
    resolve::Resolver,
};
use syn::{Expr, FnArg, ImplItem, Stmt, TypeParamBound};

pub(in crate::reach) struct Projection {
    pub patch: Change,
    original: String,
    replacement: String,
    header: Row,
    location: String,
    call: String,
}

fn plain(e: &Expr, name: &str) -> bool {
    matches!(e,Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident(name))
}

fn edits(text: &str, offset: usize) -> Result<(Vec<Edit>, usize, usize)> {
    let parsed = syn::parse_file(text)?;
    let Some(Item::Impl(i)) = parsed.items.iter().find(|i| i.span().byte_range().contains(&offset)) else {
        bail!("expected a top-level display implementation")
    };
    ensure!(
        i.impl_token.span.byte_range().start == offset
            && i.attrs.is_empty()
            && i.unsafety.is_none()
            && i.defaultness.is_none()
            && i.generics.params.is_empty()
            && i.generics.where_clause.is_none()
            && matches!(i.trait_, Some((None, _, _))),
        "unsupported display implementation"
    );
    let Type::TraitObject(ty) = &*i.self_ty else { bail!("expected direct dyn spelling") };
    let mut bounds = ty.bounds.iter();
    let Some(TypeParamBound::Trait(principal)) = bounds.next() else { bail!("missing object trait") };
    ensure!(
        ty.dyn_token.is_some()
            && principal.lifetimes.is_none()
            && principal.path.get_ident().is_some()
            && matches!(bounds.next(),Some(TypeParamBound::Lifetime(l)) if l.ident=="_")
            && bounds.next().is_none(),
        "unsupported object bounds"
    );
    let [ImplItem::Fn(f)] = i.items.as_slice() else { bail!("expected a formatter only") };
    let mut params = f.sig.inputs.iter();
    ensure!(
        f.attrs.is_empty()
            && f.sig.ident == "fmt"
            && f.defaultness.is_none()
            && matches!(params.next(),Some(FnArg::Receiver(r)) if r.reference.is_some() && r.attrs.is_empty()
            && r.mutability.is_none() && r.colon_token.is_none()),
        "unsupported formatter"
    );
    let Some(FnArg::Typed(output)) = params.next() else { bail!("missing formatter") };
    let syn::Pat::Ident(name) = &*output.pat else { bail!("invalid formatter name") };
    let [Stmt::Expr(Expr::Call(call), None)] = f.block.stmts.as_slice() else {
        bail!("expected single forwarding call")
    };
    let mut args = call.args.iter();
    let base = args.next().context("missing receiver")?;
    ensure!(
        params.next().is_none()
            && call.attrs.is_empty()
            && plain(base, "self")
            && args.next().is_some_and(|a| plain(a, &name.ident.to_string()))
            && args.next().is_none()
            && matches!(&*call.func,Expr::Path(p) if p.qself.is_none() && p.attrs.is_empty() && p.path.segments.len()==2
            && p.path.segments[0].ident==*principal.path.get_ident().unwrap() && p.path.segments[1].ident=="fmt"
            && p.path.segments.iter().all(|s|s.arguments.is_empty())),
        "unexpected display call"
    );
    let insert = |at, text: &str| Edit { range: at..at, replacement: text.into(), prefix: 0 };
    let object = ty.span().byte_range();
    Ok((
        vec![insert(object.start, "&("), insert(object.end, ")"), insert(base.span().byte_range().start, "*")],
        f.sig.fn_token.span.byte_range().start,
        call.func.span().byte_range().start,
    ))
}

fn borrowed(s: &str) -> Result<String> {
    let (start, end) = s.split_once(":<dyn ").context("missing dyn receiver")?;
    ensure!(end.contains(" as ") && !end.contains(":<dyn "), "ambiguous receiver");
    Ok(format!("{start}:<&dyn {end}"))
}

pub(in crate::reach) fn apply(
    before: &Path,
    root: &Path,
    unit: &str,
    p: &Package,
    r: &Resolver<'_>,
) -> Result<Option<Projection>> {
    if !p.external || !before.join(format!("{unit}.index")).is_file() {
        return Ok(None);
    }
    let mut rows = read(before, unit)?.into_iter().filter(|row| row.kind == "display_object");
    let Some(row) = rows.next() else { return Ok(None) };
    ensure!(rows.next().is_none() && row.invocation == row.lo, "multiple or generated dyn receivers");
    let (file, at) = location(&row.invocation).context("missing dyn location")?;
    let relative = Path::new(file).strip_prefix(root)?;
    let source = p.src.join(relative);
    ensure!(
        source.canonicalize()?.starts_with(p.src.canonicalize()?) && p.src.canonicalize()? != root.canonicalize()?,
        "display edit outside projection"
    );
    let mut text = fs::read_to_string(&source)?;
    // Materialize checked Cargo includes before looking for source
    // observations. The input file we edit must itself be identical.
    let gate = tempfile::tempdir()?;
    let staged = gate.path().join("src");
    crate::emit::prepare(&staged, unit, p, r)?;
    ensure!(fs::read_to_string(staged.join(relative))? == text, "staging changed formatter source");
    crate::script::check_staged_locations(&staged, unit, p, r)?;
    ensure!(!text.starts_with('\u{feff}'), "unexpected byte order mark");
    let (edits, method, offset) = edits(&text, at)?;
    let location = format!("{file}:{method}");
    let call = format!("{file}:{offset}");
    let mut original = None;
    for line in streams::reader(&before.join(format!("{unit}.reach")))?.lines() {
        let line = line?;
        let mut fields = line.split('\t');
        if fields.next() == Some("D") && fields.next() == Some(&location) {
            let owner = fields.next().context("missing definition")?;
            ensure!(owner.ends_with(">::fmt") && original.replace(owner.to_owned()).is_none(), "ambiguous definition");
        }
    }
    let original = original.context("no recorded formatter")?;
    let replacement = borrowed(&original)?;

    r.check_lints(unit, p, &p.src, false)?;
    r.check_lints(unit, p, &p.src, true)?;
    for edit in edits.iter().rev() {
        text.replace_range(edit.range.clone(), &edit.replacement);
    }
    fs::write(&source, text)?;
    r.check_lints(unit, p, &p.src, false)?;
    r.check_lints(unit, p, &p.src, true)?;
    let patch = Change {
        file: relative.into(),
        path: PathBuf::from(file),
        edits,
        report: json!({
            "rule":"forward Display on a shared trait object","source":relative,"scope":"selected application only",
            "original":original,"replacement":replacement,"target":row.identity,"call":offset,"method":method
        }),
    };
    let header = Row {
        kind: "display_borrow".into(),
        invocation: patch.relocate(&row.invocation)?,
        lo: patch.relocate(&row.lo)?,
        hi: patch.relocate(&row.hi)?,
        scope: row.scope,
        index: row.index,
        id: borrowed(&row.id)?,
        identity: borrowed(&row.identity)?,
    };
    Ok(Some(Projection { patch, original, replacement, header, location, call }))
}

impl Projection {
    pub(in crate::reach) fn validate(&self, before: &Path, after: &Path, unit: &str) -> Result<()> {
        let mut targets = read(after, unit)?.into_iter().filter(|r| r == &self.header);
        let target = targets.next().context("formatter no longer forwards the same two arguments")?;
        ensure!(targets.next().is_none() && target.lo == target.invocation, "ambiguous rewritten formatter");
        let old = before.join(format!("{unit}.reach"));
        let new = after.join(format!("{unit}.reach"));
        let mut records = streams::reader(&new)?.lines();
        let mut seen = Vec::new();
        for item in streams::reader(&old)?.lines() {
            let item = item?;
            if item.starts_with("M\t") {
                continue;
            }
            let next = records.next().context("missing body during display change")??;
            let mut expected = self.patch.expected(&item)?;
            let fields = item.split('\t').collect::<Vec<_>>();
            if fields.get(2) == Some(&self.original.as_str()) {
                ensure!(
                    fields[1] == self.location && (fields[0] == "D" || fields.get(3) == Some(&self.call.as_str())),
                    "unexpected extra call in formatter"
                );
                seen.push(fields[0].to_owned());
                expected = expected.replacen(&self.original, &self.replacement, 1);
            }
            ensure!(
                expected == next
                    || expected.replace(before.join("build").to_str().unwrap(), "$BUILD")
                        == next.replace(after.join("build").to_str().unwrap(), "$BUILD"),
                "display projection changed a binding near {}",
                fields[1]
            );
        }
        ensure!(seen == ["D", "R"] && records.next().is_none(), "incomplete formatter comparison");
        Ok(())
    }
}
