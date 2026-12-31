//! A private From<*mut T> or From<*const T> impl can erase the
//! pointee immediately. Supply a droppable pointer target in the caller.
//! No conversions through integer addresses, no new value or dereference.
use super::*;
use syn::{Expr, Pat, Stmt};

#[cfg(test)]
mod tests;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Conversion {
    end: usize,
    definition: (PathBuf, usize),
    qualifier: String,
    parameter: String,
    target: String,
    module: String,
    erased: String,
}

type Calls = BTreeMap<(PathBuf, usize), Conversion>;

pub(crate) fn candidate(rows: &str) -> bool {
    rows.lines().any(|line| line.starts_with("opaque_convert\toriginal\t"))
}

fn calls(src: &Path, rows: &str, wanted: &str) -> Result<Calls> {
    let mut result = Calls::new();
    for line in rows.lines().filter(|line| line.starts_with("opaque_convert\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [
            "opaque_convert",
            state,
            lo,
            hi,
            definition,
            qualifier @ ("mut" | "const"),
            parameter,
            target,
            module,
            erased,
        ] = fields.as_slice()
        else {
            anyhow::bail!("invalid pointer erasure record")
        };
        if *state != wanted {
            continue;
        }
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        let definition = at(src, definition)?;
        ensure!(file == other && start < end, "invalid receiver location");
        let call = Conversion {
            end,
            definition,
            qualifier: (*qualifier).into(),
            parameter: (*parameter).into(),
            target: (*target).into(),
            module: module.trim_start_matches("::").into(),
            erased: (*erased).into(),
        };
        ensure!(result.insert((file, start), call).is_none(), "argument expanded more than once");
    }
    Ok(result)
}

fn ident(p: &Pat) -> Option<&syn::Ident> {
    let Pat::Ident(i) = p else { return None };
    (i.by_ref.is_none() && i.mutability.is_none() && i.subpat.is_none()).then_some(&i.ident)
}
fn path(e: &Expr) -> Option<&syn::Ident> {
    let Expr::Path(p) = e else { return None };
    if p.qself.is_some() || !p.attrs.is_empty() {
        return None;
    }
    p.path.get_ident()
}

impl Conversion {
    // The only permitted extra statement changes const to mut at the
    // same T before the final cast. No code can observe that choice of T.
    fn erases(&self, imp: &syn::ItemImpl) -> Option<()> {
        let [syn::ImplItem::Fn(f)] = imp.items.as_slice() else { return None };
        let syn::FnArg::Typed(arg) = f.sig.inputs.first()? else { return None };
        let input = ident(&arg.pat)?;
        let syn::Type::Ptr(ty) = &*arg.ty else { return None };
        let matches =
            |t: &syn::Type| matches!(t,syn::Type::Path(p) if p.qself.is_none() && p.path.is_ident(&*self.parameter));
        if !matches(&ty.elem)
            || ty.mutability.is_some() != (self.qualifier == "mut")
            || f.sig.ident != "from"
            || f.sig.inputs.len() != 1
            || !imp.attrs.is_empty()
            || f.attrs.iter().any(|a| !a.path().is_ident("inline"))
        {
            return None;
        }
        let (last, others) = f.block.stmts.split_last()?;
        let receiver = match others {
            [] if self.qualifier == "mut" => input,
            [Stmt::Local(local)] if self.qualifier == "const" => {
                let init = local.init.as_ref()?;
                let Expr::Cast(cast) = &*init.expr else { return None };
                let syn::Type::Ptr(to) = &*cast.ty else { return None };
                if !local.attrs.is_empty()
                    || init.diverge.is_some()
                    || path(&cast.expr)? != input
                    || to.mutability.is_none()
                    || !matches(&to.elem)
                {
                    return None;
                }
                ident(&local.pat)?
            }
            _ => return None,
        };
        let Stmt::Expr(Expr::Call(call), None) = last else { return None };
        let Expr::MethodCall(cast) = call.args.first()? else { return None };
        (call.args.len() == 1
            && path(&call.func).is_some()
            && path(&cast.receiver)? == receiver
            && cast.method == "cast"
            && cast.turbofish.is_none()
            && cast.args.is_empty()
            && cast.attrs.is_empty()
            && call.attrs.is_empty())
        .then_some(())
    }

    fn validate(&self) -> Result<()> {
        let (file, start) = &self.definition;
        let syntax = syn::parse_file(&fs::read_to_string(file)?)?;
        let matching = syntax.items.iter().any(|item| {
            matches!(item,syn::Item::Impl(i) if
            i.impl_token.span.byte_range().start==*start && self.erases(i).is_some())
        });
        ensure!(matching, "expected an immediate pointer erasure in the selected From impl");
        Ok(())
    }

    fn scopes(&self) -> [String; 3] {
        let module = if self.module.is_empty() { String::new() } else { format!("{}::", self.module) };
        let pointer = format!("*{} core::ffi::c_void", self.qualifier);
        [
            format!("#[track_caller] <{pointer} as core::convert::Into<{}>>::into", self.target),
            format!("{module}<impl core::convert::From<{pointer}> for {}>::from", self.target),
            format!("core::ptr::mut_ptr::<impl *mut core::ffi::c_void>::cast::<{}>", self.erased),
        ]
    }
}

fn rewrite(src: &Path, before: &Calls) -> Result<(Calls, Vec<Value>)> {
    let mut validated = BTreeMap::new();
    for call in before.values() {
        if let Some(prior) = validated.insert(&call.definition, (&call.qualifier, &call.parameter)) {
            ensure!(prior == (&call.qualifier, &call.parameter), "conflicting erasure implementation");
        } else {
            call.validate()?;
        }
    }
    let mut changes = vec![];
    let mut after = Calls::new();
    let mut shifts = BTreeMap::<PathBuf, Vec<(usize, usize)>>::new();
    let mut grouped = BTreeMap::<_, Vec<_>>::new();
    for ((file, start), call) in before {
        grouped.entry(file).or_default().push((*start, call));
    }
    for (file, group) in grouped {
        let old = fs::read_to_string(file)?;
        let mut text = String::new();
        let mut pos = 0;
        for (start, call) in group {
            text.push_str(old.get(pos..start).context("overlapping pointer conversions")?);
            let original = old.get(start..call.end).context("invalid pointer conversion")?;
            ensure!(
                matches!(syn::parse_str::<Expr>(original)?, Expr::Path(_) | Expr::Call(_)),
                "expected a local or a null pointer constructor"
            );
            let replacement =
                format!("({original} as *{} ::core::mem::MaybeUninit<::core::ffi::c_void>)", call.qualifier);
            let lo = text.len();
            text.push_str(&replacement);
            pos = call.end;
            shifts.entry(file.clone()).or_default().push((pos, text.len() - pos));
            after.insert((file.clone(), lo), Conversion { end: text.len(), ..call.clone() });
            changes.push(
                json!({"file":file.strip_prefix(src)?,"byte":start,"source":original,"replacement":replacement,
                "implementation":call.definition.0.strip_prefix(src)?,"at":call.definition.1,
                "target":call.target,"erased":call.erased}),
            );
        }
        text.push_str(&old[pos..]);
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    for c in after.values_mut() {
        if let Some(deltas) = shifts.get(&c.definition.0)
            && let Some((_, delta)) = deltas.iter().rev().find(|(end, _)| *end <= c.definition.1)
        {
            c.definition.1 += delta;
        }
    }
    Ok((after, changes))
}

fn compare(old: &str, new: &str, calls: &Calls) -> Result<()> {
    let mut permitted = BTreeMap::new();
    for c in calls.values() {
        for name in c.scopes() {
            *permitted.entry(name).or_insert(0usize) += 1;
        }
    }
    let mut current = new.split_inclusive('\n');
    for (index, prior) in old.split_inclusive('\n').enumerate() {
        let line = current.next().context("truncated inlined MIR")?;
        if prior == line {
            continue;
        }
        let (head, tail) =
            prior.split_once(" (inlined ").with_context(|| format!("changed MIR instruction at {}", index + 1))?;
        let name = tail.strip_suffix(") {\n").context("invalid inlined scope")?;
        ensure!(
            head.trim_start().strip_prefix("scope ").is_some_and(|i| i.parse::<usize>().is_ok()),
            "invalid MIR scope"
        );
        let left = permitted.get_mut(name).with_context(|| format!("unexpected inlined change in {name}"))?;
        ensure!(
            *left > 0
                && name.matches("core::ffi::c_void").count() == 1
                && prior.replace("core::ffi::c_void", "core::mem::maybe_uninit::MaybeUninit<core::ffi::c_void>")
                    == line,
            "unexpected pointer cast or scope change"
        );
        *left -= 1;
    }
    ensure!(
        current.next().is_none() && permitted.values().all(|&left| left == 0),
        "expected one inlined Into, From and pointer cast per conversion"
    );
    Ok(())
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let before = calls(src, facts, "original")?;
    ensure!(
        !before.is_empty() && before == calls(src, &r.discover_mode(id, p, src, !p.test)?, "original")?,
        "pointer conversions differ under cfg(test)"
    );
    let mir = [r.inlined_mir(id, p, src, false)?, r.inlined_mir(id, p, src, true)?];
    let (expected, changes) = rewrite(src, &before)?;
    for (test, old) in [false, true].into_iter().zip(mir) {
        r.check_lints(id, p, src, test)?;
        let evidence = r.discover_mode(id, p, src, test)?;
        let found = calls(src, &evidence, "storage")?;
        ensure!(
            !candidate(&evidence) && expected.iter().all(|(key, v)| found.get(key) == Some(v)),
            "changed pointer erasure method or receiver"
        );
        compare(&old, &r.inlined_mir(id, p, src, test)?, &before)?;
    }
    Ok(json!({"rule":"C void pointer conversions","classification":"experimental","sites":changes,
        "verification":"Selected the same private Rust From implementation for both pointee types. Compared all inlined MIR instructions in both configurations. Only the authorized Into, From and pointer cast scope names differ.",
        "limit":"Direct locals and null pointers passed to an immediately erasing conversion. No pointer read, integer conversion or ABI change."}))
}
