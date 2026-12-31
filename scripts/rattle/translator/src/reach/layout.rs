//! Closed-client specialization of a single ordered layout dispatch.
//! No fallback is emitted for other types. They must fail trait selection.
use super::anchors::{Change, Edit};
use super::*;
use crate::resolve::Resolver;
use syn::{Expr, Item, Stmt, Token, parse::Parser, punctuated::Punctuated};

const MARKER: &str = "__rattle_layout";
pub(super) struct Dispatch {
    pub patch: Change,
    load_body: Range<usize>,
    checks: Vec<usize>,
}

// The first arm may be a local zero-sized helper. Only accept a *selected*
// arm when rustc resolved the predicate's word, the load and the copied
// result to exactly the same core integer atomic.
fn selected_atomic(calls: &[(String, String)], param: &syn::Ident) -> Result<()> {
    let [(_, args), (_, copied), (load, load_args), (_, order_args)] = calls else { bail!("unexpected selected arm") };
    let (word, dest) = copied.split_once(',').context("missing copied word type")?;
    ensure!(
        matches!(word, "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize")
            && param == dest
            && *args == format!("{param},core::sync::atomic::Atomic<{word}>")
            && load.starts_with("core:")
            && load.ends_with(&format!(":core::sync::atomic::Atomic::<{word}>::load"))
            && load_args.is_empty()
            && order_args.is_empty(),
        "selected arm is not a matching core atomic load"
    );
    Ok(())
}
fn spelling<'a>(source: &'a str, node: &impl Spanned) -> &'a str {
    &source[node.span().byte_range()]
}
fn tokens(source: &str) -> Result<String> {
    Ok(source.parse::<proc_macro2::TokenStream>().map_err(|_| anyhow::anyhow!("invalid dispatch tokens"))?.to_string())
}
fn scalar(t: &Type) -> bool {
    matches!(t,Type::Path(p) if p.qself.is_none() && p.path.get_ident().is_some_and(|i|
        matches!(i.to_string().as_str(),"u8"|"u16"|"u32"|"u64"|"usize"|"i8"|"i16"|"i32"|"i64"|"isize"|"bool")))
}
// Do not treat arbitrary pretty-printed names as source code.
fn concrete(display: &str, name: &syn::Ident) -> Result<String> {
    let (prefix, arg) = display.split_once("::<").context("non-generic instance")?;
    ensure!(prefix.starts_with("fn ") && prefix.ends_with(&format!("::{name}")), "unexpected instance");
    let arg = arg.strip_suffix('>').context("unexpected instance suffix")?;
    let ty = syn::parse_str::<Type>(arg)?;
    let Type::BareFn(f) = &ty else {
        ensure!(scalar(&ty), "unsupported concrete layout");
        return Ok(arg.into());
    };
    ensure!(
        f.abi.is_none()
            && f.variadic.is_none()
            && f.inputs.len() == 1
            && matches!(&f.output,syn::ReturnType::Type(_,t) if scalar(t)),
        "unsupported function pointer"
    );
    let Type::Reference(r) = &f.inputs[0].ty else { bail!("expected a borrowed slice") };
    ensure!(
        matches!(&*r.elem,Type::Slice(s) if scalar(&s.elem))
            && r.mutability.is_none()
            && f.lifetimes.as_ref().is_some_and(|ls| ls.lifetimes.len() == 1
                && matches!(ls.lifetimes.first(), Some(syn::GenericParam::Lifetime(l)) if Some(&l.lifetime)==r.lifetime.as_ref())),
        "unsupported borrow"
    );
    Ok(arg.into())
}

struct Functions(Vec<syn::ItemFn>);
impl<'a> Visit<'a> for Functions {
    fn visit_item_fn(&mut self, item: &'a syn::ItemFn) {
        self.0.push(item.clone());
    }
}
struct Branch {
    condition: String,
    binding: String,
}
// Validate the actual expansion. The arms must differ only in their type
// and every successful arm must execute the original caller's expression.
fn branches(
    expanded: &str,
    f: &syn::ItemFn,
    source: &str,
    param: &syn::Ident,
    ty: &str,
) -> Result<(Vec<Branch>, String)> {
    let m = match f.block.stmts.as_slice() {
        [Stmt::Expr(Expr::Macro(m), None)] => &m.mac,
        [Stmt::Macro(m)] if m.semi_token.is_none() => &m.mac,
        _ => bail!("expected a dispatch macro"),
    };
    let args = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(m.tokens.clone())?;
    ensure!(
        args.len() == 4 && param == spelling(source, &args[0]) && matches!(&args[2], Expr::Block(_)),
        "unexpected dispatch inputs"
    );
    let var = syn::parse_str::<syn::Ident>(spelling(source, &args[1]))?;
    let operation = spelling(source, &args[2]);
    let Some(syn::FnArg::Typed(arg)) = f.sig.inputs.first() else { bail!("missing load argument") };
    let syn::Pat::Ident(src) = &*arg.pat else { bail!("complex load argument") };
    let ptr = &src.ident;
    ensure!(
        tokens(spelling(source, &arg.ty))? == tokens(&format!("*mut {param}"))?
            && tokens(spelling(source, &f.sig.output))? == tokens(&format!("-> {param}"))?,
        "non-pointer load"
    );
    let expected =
        format!("{{ {var} = &*({ptr} as *const _ as *const _); mem::transmute_copy(&{var}.load(Ordering::Acquire)) }}");
    ensure!(tokens(operation)? == tokens(&expected)?, "unsupported operation in layout dispatch");
    let mut functions = Functions(vec![]);
    functions.visit_file(&syn::parse_file(expanded)?);
    let mut matching = functions.0.iter().filter(|item| item.sig.ident == f.sig.ident);
    let function = matching.next().context("no expanded dispatch")?;
    ensure!(matching.next().is_none(), "ambiguous expanded dispatch");
    let [Stmt::Expr(Expr::Loop(l), None)] = function.block.stmts.as_slice() else {
        bail!("dispatch must expand to one loop")
    };
    let (last, checks) = l.body.stmts.split_last().context("empty layout dispatch")?;
    ensure!(
        l.label.is_none() && matches!(last, Stmt::Expr(Expr::Break(_), _)) && !checks.is_empty(),
        "invalid layout fallback"
    );
    let mut branches = vec![];
    for check in checks {
        let Stmt::Expr(Expr::If(i), _) = check else { bail!("unexpected layout statement") };
        let Expr::Call(test) = &*i.cond else { bail!("unexpected layout check") };
        let Expr::Path(path) = &*test.func else { bail!("unknown layout predicate") };
        ensure!(path.path.segments.len() == 1, "qualified layout predicate");
        let pred = &path.path.segments[0];
        let syn::PathArguments::AngleBracketed(g) = &pred.arguments else { bail!("expected type arguments") };
        ensure!(g.args.len() == 2, "unexpected layout predicate arity");
        let target = spelling(expanded, &g.args[1]);
        let pred = &pred.ident;
        let expected = format!("if {pred}::<{param}, {target}>() {{ let {var}: &{target}; break {operation}; }}");
        ensure!(tokens(spelling(expanded, i))? == tokens(&expected)?, "unexpected expanded branch");
        branches.push(Branch {
            condition: format!("{pred}::<{ty}, {target}>()"),
            binding: format!("let {var}: &{target};"),
        });
    }
    Ok((branches, operation.into()))
}

fn restrict(g: &syn::Generics, param: &syn::Ident, edits: &mut BTreeMap<usize, String>) -> Result<()> {
    let t = g.type_params().find(|t| t.ident == *param).context("caller does not forward the layout parameter")?;
    let sep = if t.bounds.is_empty() { ":" } else { "+" };
    edits.insert(t.span().byte_range().end, format!("{sep} {MARKER}::Admitted"));
    Ok(())
}

pub(super) fn apply(
    ev: &Evidence,
    original: &Path,
    id: &str,
    p: &graph::Package,
    resolver: &Resolver<'_>,
) -> Result<Dispatch> {
    ensure!(ev.volatile.len() == 1, "need one volatile load owner");
    let owner = ev.volatile.first().unwrap();
    let (path, at) = ev
        .defs
        .iter()
        .find_map(|(k, v)| v.iter().find(|(_, n)| n == owner).map(|(at, _)| (k, *at)))
        .context("missing load owner")?;
    ensure!(p.src.canonicalize()? != original.canonicalize()?, "layout needs a private source copy");
    let relative = Path::new(path).strip_prefix(original)?;
    let file = p.src.join(relative);
    let source = fs::read_to_string(&file)?;
    ensure!(!source.contains(MARKER), "marker collision");
    let parsed = syn::parse_file(&source)?;
    let f = parsed
        .items
        .iter()
        .find_map(|item| match item {
            Item::Fn(f) if f.sig.span().byte_range().start == at => Some(f),
            _ => None,
        })
        .context("load must be a free function")?;
    ensure!(
        matches!(f.vis, syn::Visibility::Inherited)
            && f.sig.unsafety.is_some()
            && f.sig.abi.is_none()
            && f.sig.generics.params.len() == 1
            && f.sig.inputs.len() == 1,
        "unsupported load signature"
    );
    let param = &f.sig.generics.type_params().next().context("missing load type")?.ident;
    let instances = ev.by_definition.get(definition(owner)?).context("no concrete load evidence")?;
    ensure!(instances.len() == 1, "multiple concrete load types");
    let ty = concrete(instances.first().unwrap(), &f.sig.ident)?;
    let expanded = resolver.expanded(id, p, &p.src)?;
    let (arms, op) = branches(&expanded, f, &source, param, &ty)?;
    verify_dispatch(ev, path, &source, &parsed, owner, &arms)?;
    crate::script::check_locations(&p.src)?;
    let mut edits = BTreeMap::new();
    restrict(&f.sig.generics, param, &mut edits)?;
    let mut pending = vec![owner.as_str()];
    let mut seen = BTreeSet::new();
    while let Some(n) = pending.pop() {
        if !seen.insert(n) {
            continue;
        }
        for caller in ev.references.get(definition(n)?).into_iter().flatten() {
            let Some((caller_file, offset)) = location(caller) else { bail!("unknown caller") };
            if caller_file != path {
                continue;
            }
            let mut found = false;
            for item in &parsed.items {
                let Item::Impl(i) = item else { continue };
                for item in &i.items {
                    let syn::ImplItem::Fn(method) = item else { continue };
                    if method.sig.span().byte_range().start != offset && method.vis.span().byte_range().start != offset
                    {
                        continue;
                    }
                    if i.trait_.is_some() {
                        ensure!(i.items.len() == 1, "trait has other methods");
                        restrict(&i.generics, param, &mut edits)?;
                    } else {
                        let prefix = match &method.sig.generics.where_clause {
                            None => " where ",
                            Some(w) if w.predicates.trailing_punct() => " ",
                            Some(_) => ", ",
                        };
                        edits.insert(
                            method.block.span().byte_range().start,
                            format!("{prefix}{param}: {MARKER}::Admitted "),
                        );
                    }
                    let next = ev.defs[path].iter().find(|(b, _)| *b == offset).context("unknown forwarding method")?;
                    pending.push(next.1.as_str());
                    found = true;
                }
            }
            ensure!(found, "unsupported load caller");
        }
    }
    // Ask rustc which *first* branch is selected. Retain the same checks
    // as anonymous constants for the destination compiler.
    let mut guards = String::new();
    for (index, arm) in arms.into_iter().enumerate() {
        let mut candidate = source.clone();
        let block = f.block.span().byte_range();
        let replacement = format!("{{ {} {op} }}", arm.binding);
        candidate.replace_range(block.clone(), &replacement);
        for (&offset, insert) in edits.iter().rev() {
            ensure!(offset < f.block.span().byte_range().start, "unexpected late caller");
            candidate.insert_str(offset, insert);
        }
        let test = format!("const _: () = ::core::assert!({});", arm.condition);
        let base = candidate.len();
        candidate.push_str(&format!(
            "\nmod {MARKER} {{pub trait Admitted {{}} impl Admitted for {ty} {{}}}}\n{guards}\n{test}\n"
        ));
        fs::write(&file, &candidate)?;
        let result = resolver.mir(id, p, &p.src);
        fs::write(&file, &source)?;
        match result {
            Ok(_) => {
                selected_atomic(&ev.calls[owner][index * 4..index * 4 + 4], param)?;
                let checks = candidate[base..]
                    .match_indices("const _: () = ::core::assert!(")
                    .map(|(at, _)| base + at)
                    .collect::<Vec<_>>();
                ensure!(checks.len() == index + 1, "wrong assertion count");
                let start = block.start + edits.values().map(String::len).sum::<usize>();
                let load_body = start..start + replacement.len();
                let mut spans = edits
                    .iter()
                    .map(|(&at, s)| Edit { range: at..at, replacement: s.clone(), prefix: 0 })
                    .collect::<Vec<_>>();
                spans.push(Edit { range: block, replacement, prefix: 0 });
                fs::write(&file, candidate)?;
                return Ok(Dispatch {
                    patch: Change {
                        path: path.into(),
                        file: relative.into(),
                        edits: spans,
                        report: json!({"rule":"closed layout dispatch","source":relative,"function":f.sig.ident.to_string(),
                            "branch":index,"admitted":ty,"predicate":arm.condition,"preceding":guards,
                            "binding":arm.binding,"bounds":edits.len(),"assertion_offsets":checks}),
                    },
                    load_body,
                    checks,
                });
            }
            Err(e) if e.to_string().contains("E0080") => {
                guards.push_str(&format!("const _: () = ::core::assert!(!{});\n", arm.condition))
            }
            Err(e) => return Err(e),
        }
    }
    bail!("no proven layout branch, retaining volatile fallback")
}

// Match the predicate and the expanded arms against rustc-resolved identities.
// A no-argument const function alone is not sufficient evidence of a pure layout check.
fn verify_dispatch(
    ev: &Evidence,
    path: &str,
    source: &str,
    parsed: &syn::File,
    owner: &str,
    arms: &[Branch],
) -> Result<()> {
    let refs = &ev.calls[owner];
    let (guard, _) = refs.first().context("no layout predicate")?;
    let (at, name) = ev.defs[path].iter().find(|(_, n)| n == guard).context("layout predicate must be local")?;
    let function = parsed
        .items
        .iter()
        .find_map(|i| match i {
            Item::Fn(f) if f.sig.span().byte_range().start == *at => Some(f),
            _ => None,
        })
        .context("unknown predicate definition")?;
    let sig = &function.sig;
    let parameters = sig.generics.type_params().map(|p| p.ident.to_string()).collect::<Vec<_>>();
    let [a, b] = parameters.as_slice() else { bail!("expected two layout parameters") };
    ensure!(
        sig.constness.is_some() && sig.inputs.is_empty() && sig.generics.params.len() == 2,
        "not a layout predicate"
    );
    let expected = format!(
        "{{ (mem::size_of::<{a}>() == mem::size_of::<{b}>()) & (mem::align_of::<{a}>() >= mem::align_of::<{b}>()) }}"
    );
    ensure!(tokens(spelling(source, &function.block))? == tokens(&expected)?, "unsupported layout predicate");
    let calls = ev.calls.get(name).context("unresolved layout check")?;
    ensure!(calls.len() == 4, "unexpected layout check");
    for ((callee, _), method) in calls.iter().zip(["size_of", "size_of", "align_of", "align_of"]) {
        ensure!(
            callee.starts_with("core:") && callee.ends_with(&format!(":core::mem::{method}")),
            "shadowed layout check"
        );
    }
    for (index, arm) in arms.iter().enumerate() {
        ensure!(arm.condition.starts_with(&format!("{}::<", sig.ident)), "layout predicate differs");
        let [cond, copy, load, order] = refs.get(index * 4..index * 4 + 4).context("incomplete arm")? else {
            unreachable!()
        };
        ensure!(
            cond.0 == *guard
                && copy.0.starts_with("core:")
                && copy.0.ends_with(":core::mem::transmute_copy")
                && load.0.ends_with("::load")
                && order.0.starts_with("core:")
                && order.0.ends_with(":core::sync::atomic::Ordering::Acquire"),
            "unrecognized load operation"
        );
    }
    Ok(())
}

pub(super) fn validate(
    before: &Path,
    after: &Path,
    data: &BTreeMap<String, Evidence>,
    changes: &BTreeMap<String, (&String, Layout)>,
) -> Result<()> {
    super::manifest::require_equal(before, after)?;
    let inputs = records(before)?;
    ensure!(inputs == records(after)?, "layout units changed");
    for file in inputs {
        let unit = file.file_stem().and_then(|n| n.to_str()).context("missing binding unit")?;
        let change = changes.get(unit).map(|(_, change)| change);
        if let Some(Layout::Display(proposal)) = change {
            proposal.validate(before, after, unit)?;
            continue;
        }
        if let Some(Layout::Owned(proposal)) = change {
            proposal.validate(before, after, unit)?;
            continue;
        }
        if let Some(Layout::Dispatch(proposal)) = change {
            check_dispatch(before, after, unit, &data[unit], proposal)?;
            continue;
        }
        if let Some(Layout::Width(proposal)) = change {
            widths::validate(before, after, unit, proposal)?;
            continue;
        }
        let mut new = streams::reader(&after.join(&file))?.lines();
        for row in streams::reader(&before.join(&file))?.lines() {
            let row = row?;
            if row.starts_with("M\t") {
                continue;
            }
            let next = new.next().context("missing consumer record")??;
            let row = if let Some(Layout::Trait(layout) | Layout::Volatile(layout)) = change {
                layout.expected(&row)?
            } else {
                row
            };
            ensure!(
                row == next
                    || row.replace(before.join("build").to_str().unwrap(), "$BUILD")
                        == next.replace(after.join("build").to_str().unwrap(), "$BUILD"),
                "layout changed consumer bindings in {} near {} vs {}",
                file.display(),
                row.chars().take(176).collect::<String>(),
                next.chars().take(176).collect::<String>()
            );
        }
        ensure!(new.next().is_none(), "additional consumer record");
    }
    Ok(())
}
// Dispatch changes precisely one reference list and adds one anonymous
// assertion per predicate. Check each generated body at its expected byte
// offset. Compare every other row, including definitions without references.
fn check_dispatch(before: &Path, after: &Path, unit: &str, ev: &Evidence, change: &Dispatch) -> Result<()> {
    let file = format!("{unit}.reach");
    let records = read_units(after, &[unit.into()], [file.clone().into()])?;
    let new = &records[unit];
    let owner = ev.volatile.first().context("missing original load")?;
    let source = change.patch.path.to_str().context("non-UTF8 dispatch path")?;
    let defs = new.defs.get(source).context("missing dispatch definitions")?;
    let admitted = change.patch.report["admitted"].as_str().context("missing admitted type")?;
    let mut added = BTreeMap::new();
    for (branch, &offset) in change.checks.iter().enumerate() {
        let mut here = defs.iter().filter(|(at, _)| *at == offset);
        let (_, name) = here.next().context("missing generated assertion")?;
        ensure!(
            here.next().is_none() && name.ends_with("::_") && added.insert(name.as_str(), offset).is_none(),
            "unexpected assertion identity"
        );
        let (guard, args) = &ev.calls[owner][branch * 4];
        let (_, target) = args.split_once(',').context("missing layout target")?;
        let expected = (guard.clone(), format!("{admitted},{target}"));
        let calls = new.calls.get(name).context("missing layout predicate")?;
        ensure!(
            matches!(calls.as_slice(), [predicate, (panic, args)]
                if *predicate == expected && panic.starts_with("core:") && panic.ends_with(":core::panicking::panic") && args.is_empty()),
            "layout predicate or assertion binding changed"
        );
    }
    let idx = change.checks.len().checked_sub(1).context("missing layout checks")?;
    let selected = &ev.calls[owner][idx * 4 + 1..idx * 4 + 4];
    ensure!(
        new.calls.get(owner).is_some_and(|calls| calls == selected),
        "specialized load changed operation or ordering"
    );

    let retained = |dir: &Path, generated: bool| -> Result<Vec<String>> {
        let mut rows = Vec::new();
        for line in streams::reader(&dir.join(&file))?.lines() {
            let line = line?;
            if line.starts_with("M\t") {
                ensure!(!generated, "unexpected instance in binding capture");
                continue;
            }
            let mut parts = line.split('\t');
            let kind = parts.next();
            let at = parts.next().and_then(location);
            let name = parts.next().unwrap_or_default();
            if generated && let Some(&offset) = added.get(name) {
                ensure!(at == Some((source, offset)), "displaced assertion");
                continue;
            }
            if kind == Some("R") && name == owner {
                if generated {
                    ensure!(
                        parts
                            .next()
                            .and_then(location)
                            .is_some_and(|(path, pos)| path == source && change.load_body.contains(&pos)),
                        "reference outside selected load"
                    );
                }
                continue;
            }
            rows.push(if generated { line } else { change.patch.expected(&line)? });
        }
        Ok(rows)
    };
    let old = retained(before, false)?;
    let current = retained(after, true)?;
    ensure!(old.len() == current.len(), "retained dispatch record count changed");
    for (line, next) in old.iter().zip(&current) {
        ensure!(line == next, "changed retained dispatch binding near {line} vs {next}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_imitation_atomic_even_when_the_method_spelling_matches() -> Result<()> {
        let param = syn::parse_str::<syn::Ident>("T")?;
        let mut ops = [
            (String::new(), "T,core::sync::atomic::Atomic<u64>".into()),
            (String::new(), "u64,T".into()),
            ("core:hash:core::sync::atomic::Atomic::<u64>::load".into(), String::new()),
            (String::new(), String::new()),
        ];
        selected_atomic(&ops, &param)?;
        ops[1].1 = "u32,T".into();
        assert!(selected_atomic(&ops, &param).is_err());
        ops[1].1 = "u64,T".into();
        ops[2].0 = "other:hash:Word::load".into();
        assert!(selected_atomic(&ops, &param).is_err());
        Ok(())
    }
}
