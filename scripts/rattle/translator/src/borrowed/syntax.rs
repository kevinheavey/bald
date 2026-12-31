use super::{BTreeMap, Context, Evidence, Path, PathBuf, Result, Site, bail, ensure};
use std::{fs, ops::Range};
use syn::{Expr, FnArg, ImplItem, Item, ReturnType, Type, spanned::Spanned, visit::Visit};

const BORROW: &str = "'__rt_view";

pub(super) struct Edit {
    pub path: PathBuf,
    pub start: usize,
    pub old: String,
    pub new: String,
    pub copies: usize,
}

#[derive(Default)]
pub(super) struct Plan {
    originals: BTreeMap<PathBuf, String>,
    pub edits: Vec<Edit>,
}

impl Plan {
    fn add(&mut self, path: &Path, range: Range<usize>, new: impl Into<String>, copies: usize) -> Result<()> {
        let start = range.start;
        let old = self.originals[path].get(range).context("invalid wrapper span")?.to_string();
        self.edits.push(Edit { path: path.into(), start, old, new: new.into(), copies });
        Ok(())
    }

    fn insert(&mut self, path: &Path, at: usize, new: impl Into<String>) -> Result<()> {
        self.add(path, at..at, new, 0)
    }

    pub fn write(&self, fragments_only: bool) -> Result<()> {
        for (path, original) in &self.originals {
            let mut result = String::new();
            let mut cursor = 0;
            for edit in self.edits.iter().filter(|e| e.path == *path && (!fragments_only || e.copies != 0)) {
                result.push_str(original.get(cursor..edit.start).context("overlapping borrowed wrapper changes")?);
                result.push_str(&edit.new);
                cursor = edit.start + edit.old.len();
            }
            result.push_str(&original[cursor..]);
            fs::write(path, result)?;
        }
        Ok(())
    }
}

fn direct(t: &Type, name: &str) -> bool {
    matches!(t,Type::Path(p) if p.qself.is_none() && p.path.is_ident(name))
}

// The compiler already resolved the argument and the destination. Limit
// this substitution to one expression in an otherwise empty unsafe block.
#[derive(Default)]
struct Constructors(BTreeMap<usize, (usize, Range<usize>, String)>);
impl<'a> Visit<'a> for Constructors {
    fn visit_expr_unsafe(&mut self, b: &'a syn::ExprUnsafe) {
        if b.attrs.is_empty()
            && let [syn::Stmt::Expr(Expr::Call(e), None)] = b.block.stmts.as_slice()
            && e.args.len() == 1
            && e.attrs.is_empty()
            && let Expr::Path(x) = &e.args[0]
            && let Some(arg) = x.path.get_ident()
            && x.qself.is_none()
            && x.attrs.is_empty()
        {
            let span = e.span().byte_range();
            self.0.insert(span.start, (span.end, b.span().byte_range(), arg.to_string()));
        }
        syn::visit::visit_expr_unsafe(self, b);
    }
}

// When &self becomes self, Rust no longer supplies the receiver lifetime
// to elided output borrows. Name that lifetime on the output explicitly.
#[derive(Default)]
struct Output {
    substitutions: Vec<(Range<usize>, String)>,
    self_refs: Vec<Range<usize>>,
    invalid: bool,
}

impl<'a> Visit<'a> for Output {
    fn visit_type_reference(&mut self, t: &'a syn::TypeReference) {
        if direct(&t.elem, "Self") {
            self.self_refs.push(t.span().byte_range());
            self.invalid |= t.lifetime.is_some() || t.mutability.is_some();
            return;
        }
        if t.lifetime.is_none() {
            let pos = t.and_token.span.byte_range().end;
            self.substitutions.push((pos..pos, format!("{BORROW} ")));
        }
        syn::visit::visit_type_reference(self, t);
    }
    fn visit_lifetime(&mut self, t: &'a syn::Lifetime) {
        if t.ident == "_" {
            self.substitutions.push((t.span().byte_range(), BORROW.to_owned()));
        }
    }
    fn visit_type_bare_fn(&mut self, _: &'a syn::TypeBareFn) {
        self.invalid = true;
    }
    fn visit_type_macro(&mut self, _: &'a syn::TypeMacro) {
        self.invalid = true;
    }
}

fn implementation(
    plan: &mut Plan,
    path: &Path,
    imp: &syn::ItemImpl,
    element: &str,
    name: &str,
) -> Result<Constructors> {
    ensure!(
        imp.trait_.is_none()
            && imp.generics.params.is_empty()
            && imp.generics.where_clause.is_none()
            && direct(&imp.self_ty, name),
        "need a direct inherent implementation of the slice wrapper"
    );
    plan.insert(path, imp.impl_token.span.byte_range().end, format!("<{BORROW}>"))?;
    plan.insert(path, imp.self_ty.span().byte_range().end, format!("<{BORROW}>"))?;
    let mut constructors = Constructors::default();
    for item in &imp.items {
        let ImplItem::Fn(f) = item else { bail!("unsupported wrapper item") };
        let sig = &f.sig;
        ensure!(
            sig.generics.params.is_empty()
                && sig.generics.where_clause.is_none()
                && sig.asyncness.is_none()
                && sig.abi.is_none()
                && sig.variadic.is_none(),
            "unsupported wrapper method signature"
        );
        let receiver = sig.receiver().is_some();
        if let Some(r) = sig.receiver() {
            ensure!(
                r.mutability.is_none()
                    && r.colon_token.is_none()
                    && matches!(r.reference, Some((_, None)))
                    && r.attrs.is_empty(),
                "expected a shared wrapper receiver"
            );
        } else {
            let Some(FnArg::Typed(p)) = sig.inputs.first() else { bail!("missing shared slice input") };
            let Type::Reference(t) = &*p.ty else { bail!("expected a shared slice input") };
            ensure!(
                sig.inputs.len() == 1
                    && t.mutability.is_none()
                    && t.lifetime.is_none()
                    && matches!(t.elem.as_ref(),Type::Slice(s) if direct(&s.elem,element)),
                "wrapper constructor needs one shared slice"
            );
            plan.insert(path, t.and_token.span.byte_range().end, format!("{BORROW} "))?;
            constructors.visit_block(&f.block);
        }
        let mut out = Output::default();
        if let ReturnType::Type(_, t) = &sig.output {
            out.visit_type(t)
        }
        ensure!(!out.invalid && receiver == out.self_refs.is_empty(), "ambiguous wrapper output lifetime");
        for (range, new) in out.substitutions {
            plan.add(path, range, new, 0)?;
        }
    }
    Ok(constructors)
}

fn reference(plan: &mut Plan, s: &Site, copies: usize, own: bool) -> Result<()> {
    let old = &plan.originals[&s.source][s.lo..s.hi];
    if matches!(old, "&Self" | "&self") {
        ensure!(own && copies == 1, "indirect wrapper receiver");
        let new = old[1..].to_string();
        return plan.add(&s.source, s.lo..s.hi, new, 0);
    }
    let r = syn::parse_str::<syn::TypeReference>(old)?;
    let Type::Path(t) = &*r.elem else { bail!("indirect wrapper type") };
    ensure!(
        !own && r.mutability.is_none()
            && t.qself.is_none()
            && t.path.segments.iter().all(|s| s.arguments.is_empty())
            && !t.path.is_ident("Self"),
        "indirect or mutable wrapper reference"
    );
    let name = &old[t.span().byte_range()];
    let lt = r.lifetime.as_ref().map(ToString::to_string).unwrap_or_else(|| "'_".into());
    plan.add(&s.source, s.lo..s.hi, format!("{name}<{lt}>"), copies)
}

pub(super) fn plan(src: &Path, e: &Evidence) -> Result<Plan> {
    let mut files = Vec::new();
    crate::specialize::files(src, &mut files)?;
    let mut plan = Plan::default();
    let path = &e.shape.source;
    for f in files {
        let text = fs::read_to_string(&f)?;
        ensure!(!text.contains(BORROW), "reserved wrapper lifetime");
        if f == *path || e.sites.keys().any(|s| s.source == f) {
            plan.originals.insert(f, text);
        }
    }
    let text = plan.originals.get(path).context("missing wrapper source")?;
    let syntax = syn::parse_file(text)?;
    let item = syntax
        .items
        .iter()
        .find_map(|i| match i {
            Item::Struct(d) if d.ident.span().byte_range().start == e.shape.name => Some(d),
            _ => None,
        })
        .context("need a module-level wrapper definition")?;
    let syn::Fields::Unnamed(fields) = &item.fields else { bail!("expected a tuple wrapper") };
    let field = fields.unnamed.first().context("missing wrapper field")?;
    let element = e.shape.slice.strip_prefix('[').and_then(|v| v.strip_suffix(']')).context("invalid shared slice")?;
    ensure!(
        fields.unnamed.len() == 1
            && item.generics.params.is_empty()
            && item.generics.where_clause.is_none()
            && field.attrs.is_empty()
            && matches!(field.vis, syn::Visibility::Inherited)
            && matches!(&field.ty,Type::Slice(s) if direct(&s.elem,element))
            && item.attrs.iter().all(|a| ["doc", "cfg", "allow", "repr"].iter().any(|p| a.path().is_ident(p))),
        "expected one private, directly spelled slice field"
    );
    let name = item.ident.to_string();
    let derive = if matches!(item.vis, syn::Visibility::Inherited) {
        item.struct_token.span.byte_range().start
    } else {
        item.vis.span().byte_range().start
    };
    plan.insert(path, derive, "#[derive(Clone, Copy)] ")?;
    plan.insert(path, item.ident.span().byte_range().end, format!("<{BORROW}>"))?;
    plan.insert(path, field.ty.span().byte_range().start, format!("&{BORROW} "))?;

    let site = e.sites.keys().find(|s| s.op == "impl").context("missing wrapper implementation")?;
    ensure!(site.source == *path, "wrapper implementation must share the module");
    let imp = syntax
        .items
        .iter()
        .find_map(|it| match it {
            Item::Impl(i)
                if i.impl_token.span.byte_range().start == site.lo
                    && i.brace_token.span.close().byte_range().end == site.hi =>
            {
                Some(i)
            }
            _ => None,
        })
        .context("expected direct wrapper implementation")?;
    let ctors = implementation(&mut plan, path, imp, element, &name)?;
    for (s, &count) in &e.sites {
        let text = plan.originals.get(&s.source).context("unknown wrapper source")?;
        let old = text.get(s.lo..s.hi).context("invalid wrapper observation")?;
        let own = s.source == *path && site.lo <= s.lo && s.hi <= site.hi;
        match s.op.as_str() {
            "impl" => (),
            "reference" => reference(&mut plan, s, count, own)?,
            "constructor" => {
                let (end, block, arg) = ctors.0.get(&s.lo).context("expected a single transmute in an unsafe block")?;
                ensure!(own && count == 1 && s.hi == *end, "indirect wrapper constructor");
                plan.add(path, block.clone(), format!("Self({arg})"), 0)?;
            }
            "reborrow" => {
                let r = syn::parse_str::<syn::ExprReference>(old)?;
                ensure!(
                    r.attrs.is_empty()
                        && r.mutability.is_none()
                        && matches!(&*r.expr, Expr::Field(f) if matches!(&f.member,syn::Member::Unnamed(i) if i.index==0)),
                    "indirect wrapper field borrow"
                );
                // Leave the field access itself in place. Only its borrow
                // disappears, since it now holds the reference.
                plan.add(&s.source, s.lo..s.lo + 1, "", 0)?;
            }
            _ => bail!("unknown wrapper operation"),
        }
    }
    plan.edits.sort_by(|a, b| (&a.path, a.start).cmp(&(&b.path, b.start)));
    Ok(plan)
}
