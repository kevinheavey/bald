use super::*;
use std::collections::BTreeSet;
use std::ops::Range;
use syn::{
    Expr, FnArg, GenericParam, Item, Signature, TraitBoundModifier as Mode, Type, TypeParamBound as Bound,
    spanned::Spanned, visit::Visit,
};

pub(super) struct Body {
    pub offset: usize,
    pub text: String,
}

#[derive(Default)]
pub(super) struct Changes(BTreeMap<usize, (usize, String)>);

impl Changes {
    pub fn insert(&mut self, at: usize, body: String) {
        self.0.entry(at).or_insert_with(|| (at, String::new())).1.push_str(&body);
    }
    pub fn call(&mut self, text: &str, site: &Call, name: &str) -> Result<()> {
        let original = &site.target.name;
        let width = original.len();
        ensure!(name.len() <= width, "specialization name too long");
        self.redirect(text, site.at, original, &format!("{name:width$}"), site.target.method)
    }
    pub fn redirect(&mut self, text: &str, at: usize, original: &str, name: &str, method: bool) -> Result<()> {
        let end = at.checked_add(original.len()).context("invalid call position")?;
        let mut direct = Direct::default();
        direct.visit_file(&syn::parse_file(text)?);
        ensure!(
            original.is_ascii() && text.get(at..end) == Some(original) && direct.0.contains(&(at, method)),
            "expected a direct, unqualified call to {original} at byte {at}"
        );
        ensure!(self.0.insert(at, (end, name.to_owned())).is_none(), "overlapping slice calls");
        Ok(())
    }
    // Qualified function calls have no macro route. Only the final
    // token changes. The original import, arguments and receiver remain.
    pub(super) fn byte_sink(&mut self, text: &str, at: usize, original: &str, name: &str) -> Result<()> {
        let end = at.checked_add(original.len()).context("invalid sink position")?;
        let mut direct = Direct::default();
        direct.visit_file(&syn::parse_file(text)?);
        ensure!(
            original.is_ascii() && text.get(at..end) == Some(original) && direct.1.contains(&at),
            "expected a direct qualified sink call at {at}"
        );
        ensure!(self.0.insert(at, (end, name.to_owned())).is_none(), "overlapping sink calls");
        Ok(())
    }
    // This entry point is used only by callers that check the two
    // expanded crates, with every edited method token masked exactly
    // once. Local slice specializations still require direct syntax.
    pub(super) fn imported(&mut self, text: &str, at: usize, original: &str, name: &str) -> Result<bool> {
        let end = at.checked_add(original.len()).context("invalid method position")?;
        ensure!(original.is_ascii() && text.get(at..end) == Some(original), "changed method at {at}");
        let file = syn::parse_file(text)?;
        let mut direct = Direct::default();
        direct.visit_file(&file);
        let indirect = !direct.0.contains(&(at, true));
        if indirect {
            let mut tokens = InMacro { at, found: false };
            tokens.visit_file(&file);
            ensure!(tokens.found, "expected a direct method token at {at}");
        }
        ensure!(self.0.insert(at, (end, name.to_owned())).is_none(), "overlapping key calls");
        Ok(indirect)
    }

    pub fn write(self, file: &Path, data: &str) -> Result<()> {
        if self.0.is_empty() {
            return Ok(());
        }
        let mut text = data.to_owned();
        let mut limit = data.len();
        for (at, (end, replacement)) in self.0.into_iter().rev() {
            ensure!(end <= limit && at <= end && text.get(at..end).is_some(), "overlapping specializations");
            text.replace_range(at..end, &replacement);
            limit = at;
        }
        fs::write(file, text)?;
        Ok(())
    }
}

#[derive(Default)]
struct Direct(BTreeSet<(usize, bool)>, BTreeSet<usize>);
impl<'a> Visit<'a> for Direct {
    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        if m.turbofish.is_none() {
            self.0.insert((m.method.span().byte_range().start, true));
        }
        syn::visit::visit_expr_method_call(self, m);
    }
    fn visit_expr_call(&mut self, c: &'a syn::ExprCall) {
        if let Expr::Path(p) = &*c.func
            && p.qself.is_none()
            && let Some(id) = p.path.get_ident()
        {
            self.0.insert((id.span().byte_range().start, false));
        } else if let Expr::Path(p) = &*c.func
            && p.qself.is_none()
            && p.path.leading_colon.is_none()
            && p.path.segments.len() == 2
            && p.path.segments.iter().all(|s| s.arguments.is_none())
            && let Some(last) = p.path.segments.last()
        {
            self.1.insert(last.ident.span().byte_range().start);
        }
        syn::visit::visit_expr_call(self, c);
    }
}

struct InMacro {
    at: usize,
    found: bool,
}

impl InMacro {
    fn inspect(&mut self, tree: proc_macro2::TokenStream) {
        use proc_macro2::{Delimiter, TokenTree};
        let mut previous_dot = false;
        let mut stream = tree.into_iter().peekable();
        while let Some(t) = stream.next() {
            match &t {
                TokenTree::Group(g) => self.inspect(g.stream()),
                TokenTree::Ident(token)
                    if previous_dot
                        && token.span().byte_range().start == self.at
                        && matches!(stream.peek(),Some(TokenTree::Group(g)) if g.delimiter()==Delimiter::Parenthesis) =>
                {
                    self.found = true;
                }
                _ => {}
            }
            previous_dot = matches!(&t,TokenTree::Punct(p) if p.as_char()=='.');
        }
    }
}
impl<'a> Visit<'a> for InMacro {
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        self.inspect(m.tokens.clone());
    }
}

struct Template<'a> {
    sig: &'a Signature,
    attrs: &'a [syn::Attribute],
    block: &'a syn::Block,
    end: usize,
}

fn find<'a>(file: &'a syn::File, instance: &Instance, len: usize) -> Option<Template<'a>> {
    let matches = |s: &Signature| s.ident.span().byte_range().start == instance.definition && s.ident == instance.name;
    for item in &file.items {
        match item {
            Item::Fn(f) if !instance.method && matches(&f.sig) => {
                return Some(Template { sig: &f.sig, attrs: &f.attrs, block: &f.block, end: len });
            }
            Item::Impl(i) if instance.method && i.trait_.is_none() && i.defaultness.is_none() => {
                for item in &i.items {
                    if let syn::ImplItem::Fn(f) = item
                        && f.defaultness.is_none()
                        && matches(&f.sig)
                    {
                        return Some(Template {
                            sig: &f.sig,
                            attrs: &f.attrs,
                            block: &f.block,
                            end: i.brace_token.span.close().byte_range().start,
                        });
                    }
                }
            }
            _ => (),
        }
    }
    None
}

fn bound<'a>(xs: &'a syn::punctuated::Punctuated<Bound, syn::Token![+]>, input: &Input) -> Option<&'a syn::Path> {
    if xs.len() != 2 {
        return None;
    }
    let mut path = None;
    let mut maybe = false;
    for bound in xs {
        let Bound::Trait(t) = bound else { return None };
        if t.lifetimes.is_some() || t.paren_token.is_some() {
            return None;
        }
        match t.modifier {
            Mode::Maybe(_) if t.path.is_ident("Sized") => maybe = true,
            Mode::None => {
                let last = t.path.segments.last()?;
                let supported = match input {
                    Input::Text => false,
                    Input::Slice(_) => t.path.segments.iter().all(|s| s.arguments.is_none()),
                    Input::Callback => {
                        last.ident == "Fn" && matches!(last.arguments, syn::PathArguments::Parenthesized(_))
                    }
                };
                if !supported {
                    return None;
                }
                path = Some(&t.path);
            }
            _ => return None,
        }
    }
    path.filter(|_| maybe)
}

fn input(t: &Type) -> &Type {
    match t {
        Type::Paren(p) => input(&p.elem),
        _ => t,
    }
}

// Do not copy a static, a nested item, macro expansion, or source-dependent
// token. A parameter method may have the same name as an inherent slice
// operation. Use the original trait for no-arg calls and the selected callback.
// rustc must prove that this resolved to the same call in the copy.
struct Inspect<'a> {
    parameter: &'a syn::Ident,
    edits: Vec<(Range<usize>, String)>,
    receiver: Option<String>,
    callback: Option<usize>,
    unsupported: bool,
}
impl<'a> Visit<'a> for Inspect<'_> {
    fn visit_macro(&mut self, _: &'a syn::Macro) {
        self.unsupported = true
    }
    fn visit_item(&mut self, _: &'a Item) {
        self.unsupported = true
    }
    fn visit_attribute(&mut self, _: &'a syn::Attribute) {
        self.unsupported = true
    }
    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        if let Some(receiver) = &self.receiver
            && m.turbofish.is_none()
            && m.attrs.is_empty()
            && matches!(&*m.receiver,Expr::Path(p) if p.qself.is_none()&&p.path.is_ident(self.parameter))
        {
            if m.args.is_empty() {
                let ufcs = format!("{receiver}::{}({})", m.method, self.parameter);
                self.edits.push((m.span().byte_range(), ufcs));
            } else if self.callback == Some(m.method.span().byte_range().start)
                && m.args.len() == 1
                && matches!(m.args.first(), Some(Expr::Closure(_)))
            {
                let head = m.span().byte_range().start..m.paren_token.span.open().byte_range().end;
                self.edits.push((head, format!("{receiver}::{}({},", m.method, self.parameter)));
                self.callback = None;
            }
        }
        syn::visit::visit_expr_method_call(self, m);
    }
}

// A call with Q = str already satisfies these predicates. Only remove
// them from a concrete copy in a non-generic impl. Its receiver and
// return type, and the resolved call on the field, must remain identical.
fn key_edits(
    sig: &Signature,
    ty: &Type,
    call: &syn::ExprMethodCall,
    parameter: &syn::Ident,
) -> Option<Vec<(Range<usize>, String)>> {
    let Expr::Field(field) = &*call.receiver else { return None };
    let Expr::Path(base) = &*field.base else { return None };
    let Some(Expr::Path(key)) = call.args.first() else { return None };
    if call.args.len() != 1
        || call.turbofish.is_some()
        || base.qself.is_some()
        || !base.path.is_ident("self")
        || key.qself.is_some()
        || !key.path.is_ident(parameter)
        || sig.unsafety.is_some()
        || sig.receiver()?.reference.is_none()
        || sig.inputs.len() != 2
    {
        return None;
    }
    let g = &sig.generics;
    let GenericParam::Type(t) = g.params.first()? else { return None };
    let Type::Path(path) = ty else { return None };
    if g.params.len() != 1
        || !t.attrs.is_empty()
        || t.default.is_some()
        || path.qself.is_some()
        || !path.path.is_ident(&t.ident)
    {
        return None;
    }
    let mut edits = vec![(g.lt_token?.span.byte_range().start..g.gt_token?.span.byte_range().end, String::new())];
    if let Some(clause) = &g.where_clause {
        edits.push((clause.span().byte_range(), String::new()));
    }
    Some(edits)
}

// A cfg can choose between different return statements. Use only the
// exact expression selected by both Rust compilers. Never copy inactive
// statements into the new body or decide a cfg condition from its spelling.
fn key_call(block: &syn::Block, export: Option<usize>) -> Option<(&syn::ExprMethodCall, bool)> {
    let Some(at) = export else {
        let [syn::Stmt::Expr(Expr::MethodCall(call), None)] = block.stmts.as_slice() else { return None };
        return Some((call, false));
    };
    block.stmts.iter().find_map(|s| {
        let (call, ret) = match s {
            syn::Stmt::Expr(Expr::MethodCall(c), None) => (c, false),
            syn::Stmt::Expr(Expr::Return(r), _) if r.attrs.iter().all(|a| a.path().is_ident("cfg")) => {
                let Expr::MethodCall(c) = r.expr.as_deref()? else { return None };
                (c, true)
            }
            _ => return None,
        };
        (call.method.span().byte_range().start == at && call.attrs.is_empty()).then_some((call, ret))
    })
}

pub(super) fn specialize(text: &str, instance: &Instance, name: &str, export: Option<usize>) -> Result<Option<Body>> {
    let file = syn::parse_file(text)?;
    let Some(template) = find(&file, instance, text.len()) else { return Ok(None) };
    let Template { sig, attrs, block, end } = template;
    if sig.abi.is_some()
        || sig.variadic.is_some()
        || sig.asyncness.is_some()
        || sig.constness.is_some()
        || (sig.generics.where_clause.is_some() && instance.input != Input::Text)
        || attrs.iter().any(|a| !a.path().is_ident("doc") && !a.path().is_ident("inline"))
    {
        return Ok(None);
    }
    let Some(FnArg::Typed(arg)) = sig.inputs.iter().nth(instance.index) else { return Ok(None) };
    let syn::Pat::Ident(pat) = &*arg.pat else { return Ok(None) };
    let Type::Reference(r) = &*arg.ty else { return Ok(None) };
    if pat.by_ref.is_some()
        || pat.subpat.is_some()
        || r.mutability.is_some() != matches!(instance.input, Input::Slice(_))
    {
        return Ok(None);
    }
    let mut edits = vec![(sig.ident.span().byte_range(), name.to_owned())];
    let mut selected = None;
    let (receiver, replacement) = if instance.input == Input::Text {
        if !instance.method {
            return Ok(None);
        }
        let Some((call, ret)) = key_call(block, export) else { return Ok(None) };
        if export.is_some() {
            let expr = &text[call.span().byte_range()];
            let body = if ret { format!("{{ return {expr}; }}") } else { format!("{{ {expr} }}") };
            edits.push((block.span().byte_range(), body));
            selected = Some(call);
        }
        let Some(extra) = key_edits(sig, &r.elem, call, &pat.ident) else { return Ok(None) };
        edits.extend(extra);
        (None, "str".to_owned())
    } else {
        let trait_path = match (sig.generics.params.first(), input(&r.elem)) {
            (Some(GenericParam::Type(t)), Type::Path(p))
                if sig.generics.params.len() == 1
                    && p.qself.is_none()
                    && p.path.is_ident(&t.ident)
                    && t.default.is_none()
                    && t.attrs.is_empty() =>
            {
                edits.push((sig.generics.span().byte_range(), String::new()));
                bound(&t.bounds, &instance.input)
            }
            (None, Type::ImplTrait(t)) => bound(&t.bounds, &instance.input),
            _ => None,
        };
        let Some(path) = trait_path else { return Ok(None) };
        let trait_name = &text[path.span().byte_range()];
        match &instance.input {
            Input::Text => unreachable!(),
            Input::Slice(element) => (Some(format!("<[{element}] as {trait_name}>")), format!("[{element}]")),
            Input::Callback => (None, format!("dyn {trait_name}")),
        }
    };
    edits.push((r.elem.span().byte_range(), replacement));
    let callback = export.filter(|_| matches!(instance.input, Input::Slice(_)));
    let mut inspect = Inspect { parameter: &pat.ident, edits, receiver, callback, unsupported: false };
    if let Some(call) = selected {
        inspect.visit_expr_method_call(call)
    } else {
        inspect.visit_block(block)
    }
    if inspect.unsupported || inspect.callback.is_some() {
        return Ok(None);
    }
    let start = sig.span().byte_range().start;
    let mut stop = block.brace_token.span.close().byte_range().end;
    let mut copy = text[start..stop].to_owned();
    inspect.edits.sort_by_key(|(r, _)| r.start);
    for (r, new) in inspect.edits.into_iter().rev() {
        ensure!(start <= r.start && r.end <= stop, "overlapping specialized body edits");
        stop = r.start;
        copy.replace_range(r.start - start..r.end - start, &new);
    }
    if instance.input == Input::Text || export.is_some() {
        copy.insert_str(0, if export.is_some() { "#[doc(hidden)] pub " } else { "pub(crate) " });
    }
    for attr in attrs.iter().rev().filter(|a| a.path().is_ident("inline")) {
        copy.insert_str(0, &text[attr.span().byte_range()]);
    }
    let tokens = copy.parse::<proc_macro2::TokenStream>().map_err(|_| anyhow::anyhow!("invalid specialization"))?;
    let mut text = format!(" {tokens} ");
    ensure!(!text.contains(['\r', '\n']), "multiline literal in specialization");
    if instance.method {
        syn::parse_str::<syn::ImplItemFn>(&text)?;
    } else {
        syn::parse_str::<syn::ItemFn>(&text)?;
        text.insert(0, '\n');
    }
    Ok(Some(Body { offset: end, text }))
}
