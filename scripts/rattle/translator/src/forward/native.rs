//! Rattle-only syntax is added after the Rust form has type checked.
//! Only synthesize projections the compiler can check structurally.
use super::{lower::Edits, *};
use syn::{Expr, ImplItem, ImplItemFn, Item, ItemImpl, Stmt, Type};

#[derive(Default)]
pub(super) struct Native {
    expanded: Option<syn::File>,
    projections: BTreeSet<(String, String)>,
    deref: BTreeSet<String>,
    proof: Option<String>,
}

fn type_name(imp: &ItemImpl) -> Option<String> {
    let Type::Path(t) = &*imp.self_ty else { return None };
    Some(t.path.segments.last()?.ident.to_string())
}

fn one(block: &syn::Block) -> Option<&Expr> {
    let [Stmt::Expr(x, None)] = block.stmts.as_slice() else { return None };
    Some(x)
}
fn variable(e: &Expr, id: &str) -> bool {
    matches!(e,Expr::Path(x) if x.qself.is_none() && x.path.is_ident(id))
}
fn invoke<'a>(e: &'a Expr, func: &str) -> Option<&'a Expr> {
    let Expr::Call(call) = e else { return None };
    let Expr::Path(p) = &*call.func else { return None };
    (p.path.segments.last()?.ident == func && call.args.len() == 1).then(|| &call.args[0])
}

// Match only a complete one-to-one projection of a sum of single fields.
// Validate expanded code so a macro that wraps a side effect can't be
// replaced just because its invocation looks like a projection.
fn projection(f: &ImplItemFn, variants: &BTreeSet<String>, pin: bool) -> Result<()> {
    let mut expr = one(&f.block).context("extra projection statements")?;
    if pin {
        let Expr::Unsafe(u) = expr else { bail!("expected checked unsafe projection") };
        expr = one(&u.block).context("unexpected unsafe statements")?;
    }
    let Expr::Match(m) = expr else { bail!("expected a projection match") };
    if pin {
        ensure!(
            ["get_ref", "get_unchecked_mut"]
                .iter()
                .any(|name| invoke(&m.expr, name).is_some_and(|x| variable(x, "self"))),
            "unexpected Pin receiver"
        );
    } else {
        ensure!(variable(&m.expr, "self"), "unexpected Deref receiver");
    }
    let mut seen = BTreeSet::new();
    for arm in &m.arms {
        let syn::Pat::TupleStruct(pat) = &arm.pat else { bail!("expected a variant") };
        let name = pat.path.segments.last().context("missing variant")?.ident.to_string();
        ensure!(
            seen.insert(name.clone()) && pat.elems.len() == 1 && arm.guard.is_none() && arm.attrs.is_empty(),
            "ambiguous variant"
        );
        let syn::Pat::Ident(binding) = &pat.elems[0] else { bail!("expected a field binding") };
        ensure!(
            binding.by_ref.is_none() && binding.subpat.is_none() && binding.mutability.is_none(),
            "complex binding"
        );
        let bound = binding.ident.to_string();
        if pin {
            let arg =
                invoke(&arm.body, &name).and_then(|x| invoke(x, "new_unchecked")).context("unexpected Pin mapping")?;
            ensure!(variable(arg, &bound), "pinning another value");
        } else {
            let Expr::Reference(r) = &*arm.body else { bail!("expected a direct reborrow") };
            fn deref(e: &Expr) -> Option<&Expr> {
                if let Expr::Unary(u) = e
                    && matches!(u.op, syn::UnOp::Deref(_))
                {
                    Some(&*u.expr)
                } else {
                    None
                }
            }
            ensure!(
                r.mutability.is_none() && deref(&r.expr).and_then(deref).is_some_and(|e| variable(e, &bound)),
                "Deref does not forward to its payload"
            );
        }
    }
    ensure!(&seen == variants, "incomplete projection");
    Ok(())
}

fn expanded_method<'a>(file: &'a syn::File, ty: &str, name: &str) -> Result<&'a ImplItemFn> {
    let matches = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Impl(i) if type_name(i).as_deref() == Some(ty) => Some(i),
            _ => None,
        })
        .flat_map(|i| &i.items)
        .filter_map(|item| match item {
            ImplItem::Fn(f) if f.sig.ident == name => Some(f),
            _ => None,
        })
        .collect::<Vec<_>>();
    ensure!(matches.len() == 1, "ambiguous expanded projection {ty}::{name}");
    Ok(matches[0])
}

pub(super) fn prepare(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str, plan: &Plan) -> Result<Native> {
    let mut native = Native::default();
    let root = src.join("lib.rs");
    let mut pins = BTreeMap::<usize, Vec<(&str, &str)>>::new();
    let hooks = facts.lines().filter_map(|l| l.strip_prefix("forward_pin_hook\t")).collect::<BTreeSet<_>>();
    let mut deref = BTreeSet::new();
    for line in facts.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["forward_pin", at, id, method]
                if let Ok((path, n)) = site(src, at)
                    && path == root =>
            {
                pins.entry(n).or_default().push((*id, *method));
            }
            ["forward_impl", _, at, _, "Deref", "deref", _]
                if plan.families.contains_key("AsMut")
                    && let Ok((path, n)) = site(src, at)
                    && path == root =>
            {
                deref.insert(n);
            }
            _ => (),
        }
    }
    if !pins.is_empty() || !deref.is_empty() {
        let file = syn::parse_file(&fs::read_to_string(&root)?)?;
        for item in &file.items {
            let Item::Impl(i) = item else { continue };
            let Some(ty) = type_name(i) else { continue };
            let Some(arity) = file.items.iter().find_map(|item| match item {
                Item::Enum(e) if e.ident == ty => Some(e.variants.len()),
                _ => None,
            }) else {
                continue;
            };
            for member in &i.items {
                let ImplItem::Fn(f) = member else { continue };
                let at = f.sig.ident.span().byte_range().start;
                if i.trait_.is_none()
                    && let Some(calls) = pins.get(&at)
                    && calls.iter().any(|(_, m)| *m == "new_unchecked")
                    && calls.iter().any(|(_, m)| matches!(*m, "get_ref" | "get_unchecked_mut"))
                {
                    ensure!(
                        calls.iter().all(|(id, _)| !hooks.contains(id)),
                        "pinned projection with a manual Drop or Unpin implementation"
                    );
                    for part in facts.split("\n--tests--\n") {
                        let mut constructors = 0;
                        let mut receivers = 0;
                        for row in part.lines().filter_map(|l| l.strip_prefix("forward_pin\t")) {
                            let fields = row.split('\t').collect::<Vec<_>>();
                            if let [loc, _, method] = fields.as_slice()
                                && site(src, loc).is_ok_and(|(p, n)| p == root && n == at)
                            {
                                if *method == "new_unchecked" { constructors += 1 } else { receivers += 1 }
                            }
                        }
                        ensure!(
                            receivers == 1 && constructors == arity,
                            "unresolved Pin operation or different test projection"
                        );
                    }
                    native.projections.insert((ty.clone(), f.sig.ident.to_string()));
                }
                if deref.contains(&at) {
                    native.deref.insert(ty.clone());
                }
            }
        }
    }
    if !native.projections.is_empty()
        || !native.deref.is_empty()
        || plan.files.values().any(|file| file.declarations.values().any(|(t, _)| provider(t) == "Iterator"))
    {
        let expanded =
            syn::parse_file(&r.expansion(id, p, src, false, false)?).context("inspecting expanded projections")?;
        native.proof = proofs::derive(src, id, &expanded, plan)?;
        native.expanded = Some(expanded);
    }
    Ok(native)
}

// Name the receiver's elided lifetime and provide an instance of each
// for<'a> bound for that exact lifetime. Keep the original quantifier too.
fn borrowed(source: &str, f: &ImplItemFn, edits: &mut Edits) -> Result<bool> {
    let g = &f.sig.generics;
    let Some(w) = &g.where_clause else { return Ok(false) };
    if !g.params.is_empty() || f.sig.inputs.len() != 1 {
        return Ok(false);
    }
    let Some((amp, None)) = f.sig.receiver().and_then(|r| r.reference.as_ref()) else { return Ok(false) };
    let syn::ReturnType::Type(_, ret) = &f.sig.output else { return Ok(false) };
    #[derive(Default)]
    struct Projections {
        refs: Vec<usize>,
        other: bool,
    }
    impl<'a> Visit<'a> for Projections {
        fn visit_type_path(&mut self, x: &'a syn::TypePath) {
            if let Some(q) = &x.qself {
                if let Type::Reference(r) = &*q.ty
                    && r.lifetime.is_none()
                    && q.position == 1
                    && x.path.segments.first().is_some_and(|s| s.ident == "IntoIterator")
                {
                    self.refs.push(r.and_token.span.byte_range().end);
                } else {
                    self.other = true
                }
            }
            syn::visit::visit_type_path(self, x)
        }
    }
    let mut uses = Projections::default();
    uses.visit_type(ret);
    if uses.refs.is_empty() || uses.other {
        return Ok(false);
    }
    let region = "'__bald_borrow";
    ensure!(!source.contains(region), "borrow lifetime already used");
    let mut inst = Vec::new();
    for pred in &w.predicates {
        let syn::WherePredicate::Type(t) = pred else { return Ok(false) };
        let Some(vars) = &t.lifetimes else { return Ok(false) };
        let Some(syn::GenericParam::Lifetime(v)) = vars.lifetimes.first() else { return Ok(false) };
        if vars.lifetimes.len() != 1
            || !v.bounds.is_empty()
            || !matches!(&t.bounded_ty, Type::Reference(_))
            || !matches!(t.bounds.first(),Some(syn::TypeParamBound::Trait(b)) if b.path.is_ident("IntoIterator") ||
                b.path.segments.last().is_some_and(|seg|seg.ident=="IntoIterator"))
        {
            return Ok(false);
        }
        let part = t.bounded_ty.span().byte_range().start..t.span().byte_range().end;
        let mut names = Regions { edits: Edits::default(), name: v.lifetime.ident.to_string(), region };
        names.visit_predicate_type(t);
        let at = t.span().byte_range().start;
        inst.push((at, names.edits.take(part.clone()).within(source, part)?));
    }
    for (at, instance) in inst {
        edits.insert(at, format!("{instance}, "));
    }
    edits.insert(f.sig.ident.span().byte_range().end, format!("<{region}>"));
    for at in uses.refs.into_iter().chain([amp.span.byte_range().end]) {
        edits.insert(at, format!("{region} "));
    }
    Ok(true)
}
struct Regions<'a> {
    edits: Edits,
    name: String,
    region: &'a str,
}
impl<'a> Visit<'a> for Regions<'_> {
    fn visit_lifetime(&mut self, v: &'a syn::Lifetime) {
        if v.ident == self.name {
            self.edits.put(v.span().byte_range(), self.region);
        }
    }
}

impl Native {
    pub(super) fn publish(self, stage: &Path, _: &str) -> Result<Value> {
        let Some(expanded) = &self.expanded else { return Ok(Value::Null) };
        let path = stage.join("src/lib.rs");
        let text = fs::read_to_string(&path)?;
        let file = syn::parse_file(&text)?;
        let mut edits = Edits::default();
        let mut borrows = vec![];
        let mut body = String::new();
        let mut projected = BTreeSet::new();
        let mut has_text = false;
        for item in &file.items {
            let Item::Enum(e) = item else { continue };
            let ty = e.ident.to_string();
            let pin = self.projections.iter().any(|(t, _)| t == &ty);
            let string = self.deref.contains(&ty);
            if !pin && !string {
                continue;
            }
            let vars = e.generics.type_params().map(|p| p.ident.to_string()).collect::<Vec<_>>();
            ensure!(
                e.variants.len() == vars.len() && e.generics.params.len() == vars.len(),
                "expected one parameter per variant"
            );
            let mut variants = BTreeSet::new();
            for (variant, param) in e.variants.iter().zip(&vars) {
                let syn::Fields::Unnamed(fields) = &variant.fields else { bail!("expected tuple variant") };
                ensure!(
                    fields.unnamed.len() == 1
                        && matches!(&fields.unnamed[0].ty,Type::Path(t) if t.path.is_ident(param)),
                    "expected a single generic field"
                );
                if pin {
                    edits.insert(fields.unnamed[0].ty.span().byte_range().start, "pin ");
                }
                variants.insert(variant.ident.to_string());
            }
            if string {
                projection(expanded_method(expanded, &ty, "deref")?, &variants, false)?;
                if !has_text {
                    body.push_str(include_str!("deref.rs.in"));
                    has_text = true;
                }
                let bounds = vars.iter().map(|v| format!("{v}: __BaldProjectText")).collect::<Vec<_>>().join(",");
                body.push_str(&format!(
                    "\nimpl<{bounds}> core::ops::DerefStr for {ty}<{}> {{\nfn deref(&self)->&str {{match self {{\n",
                    vars.join(",")
                ));
                for v in &variants {
                    body.push_str(&format!("Self::{v}(field)=>field.__bald_deref_text(),\n"));
                }
                body.push_str("}}}\n");
            }
            for item in &file.items {
                let Item::Impl(imp) = item else { continue };
                if type_name(imp).as_deref() != Some(&ty) {
                    continue;
                }
                if pin {
                    ensure!(
                        !imp.trait_.as_ref().is_some_and(|(_, p, _)| p
                            .segments
                            .last()
                            .is_some_and(|s| s.ident == "Unpin" || s.ident == "Drop")),
                        "pinned projection with manual Drop or Unpin"
                    );
                }
                for member in &imp.items {
                    let ImplItem::Fn(f) = member else { continue };
                    let key = (ty.clone(), f.sig.ident.to_string());
                    if self.projections.contains(&key) {
                        ensure!(projected.insert(key.clone()), "duplicated pin function");
                        projection(expanded_method(expanded, &ty, &key.1)?, &variants, true)?;
                        let mut code = String::from("{ match self {\n");
                        for v in &variants {
                            code.push_str(&format!("Self::{v}(field)=>{ty}::{v}(field),\n"));
                        }
                        code.push_str("} }");
                        edits.put(f.block.span().byte_range(), code);
                    }
                    if imp.trait_.is_none() && borrowed(&text, f, &mut edits)? {
                        borrows.push(key);
                    }
                }
            }
        }
        ensure!(projected == self.projections, "failed to place structural pinning");
        let mut output = edits.finish(&text)?;
        output.push_str(&body);
        if output == text && self.proof.is_none() {
            return Ok(Value::Null);
        }
        // Keep exactly the Rust sources checked by the resolver. The
        // published target may use Rattle-only pin syntax and text traits.
        let reference = stage.join("rust-reference");
        fs::create_dir_all(&reference)?;
        crate::emit::copy(&stage.join("src"), &reference.join("src"))?;
        let reference_hash = crate::emit::hash(&reference.join("src"))?;
        fs::write(path, output)?;
        if let Some(s) = &self.proof {
            fs::create_dir_all(stage.join("proofs"))?;
            fs::write(stage.join("proofs/IteratorForward.antt"), s)?;
        }
        Ok(json!({"pin":projected,"deref_text":self.deref,"borrowed":borrows,"iterator_proofs":self.proof.is_some(),
            "rust_reference_sha256":reference_hash}))
    }
}
