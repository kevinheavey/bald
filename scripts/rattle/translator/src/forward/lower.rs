use super::*;

#[derive(Clone, PartialEq, Eq, Serialize)]
pub(super) struct Call {
    pub family: String,
    pub method: String,
    pub kind: String,
}
#[derive(Clone, PartialEq, Eq, Serialize)]
pub(super) struct Mapped {
    pub offsets: Vec<usize>,
    pub sum: Option<String>,
    pub checked: bool,
}
#[derive(Serialize)]
pub(super) struct Count {
    pub checked: bool,
    pub assertion: Option<usize>,
}
#[derive(Default)]
pub(super) struct File {
    pub default_clones: BTreeSet<usize>,
    pub declarations: BTreeMap<usize, (String, String)>,
    pub calls: BTreeMap<usize, Call>,
    pub counts: BTreeMap<usize, Count>,
    pub extended: extend::Changes,
    pub maps: BTreeMap<usize, Mapped>,
    pub text: BTreeSet<usize>,
    pub bounds: BTreeSet<(usize, Option<usize>, String)>,
}

#[derive(Default)]
pub(super) struct Items<'a> {
    pub(super) modules: Vec<Range<usize>>,
    types: BTreeMap<usize, &'a syn::Ident>,
    pub(super) implementations: Vec<&'a syn::ItemImpl>,
    params: BTreeMap<usize, &'a syn::TypeParam>,
    opaque: BTreeMap<usize, &'a syn::TypeImplTrait>,
    paths: BTreeMap<usize, &'a syn::Path>,
    pub(super) methods: BTreeMap<usize, &'a syn::ExprMethodCall>,
    functions: BTreeMap<usize, &'a syn::ExprPath>,
    macros: BTreeMap<usize, &'a syn::Macro>,
}

impl<'a> Visit<'a> for Items<'a> {
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        self.macros.insert(m.span().byte_range().start, m);
    }
    fn visit_item(&mut self, item: &'a syn::Item) {
        let decl = match item {
            syn::Item::Struct(s) => Some((&s.ident, &s.generics)),
            syn::Item::Enum(s) => Some((&s.ident, &s.generics)),
            syn::Item::Union(s) => Some((&s.ident, &s.generics)),
            _ => None,
        };
        if let Some((name, g)) = decl
            && g.params.is_empty()
            && g.where_clause.is_none()
        {
            self.types.insert(name.span().byte_range().start, name);
        }
        syn::visit::visit_item(self, item);
    }
    fn visit_item_mod(&mut self, x: &'a syn::ItemMod) {
        if let Some((braces, _)) = &x.content {
            self.modules.push(braces.span.open().byte_range().end..braces.span.close().byte_range().start);
        }
        syn::visit::visit_item_mod(self, x)
    }
    fn visit_item_impl(&mut self, x: &'a syn::ItemImpl) {
        self.implementations.push(x);
        syn::visit::visit_item_impl(self, x)
    }
    fn visit_path(&mut self, x: &'a syn::Path) {
        self.paths.insert(x.span().byte_range().start, x);
        syn::visit::visit_path(self, x)
    }
    fn visit_type_param(&mut self, x: &'a syn::TypeParam) {
        self.params.insert(x.ident.span().byte_range().start, x);
        syn::visit::visit_type_param(self, x)
    }
    fn visit_item_fn(&mut self, x: &'a syn::ItemFn) {
        if let syn::ReturnType::Type(_, ty) = &x.sig.output
            && let syn::Type::ImplTrait(opaque) = ty.as_ref()
            && x.sig.asyncness.is_none()
        {
            self.opaque.insert(opaque.impl_token.span.byte_range().start, opaque);
        }
        syn::visit::visit_item_fn(self, x);
    }
    fn visit_fn_arg(&mut self, x: &'a syn::FnArg) {
        if let syn::FnArg::Typed(input) = x
            && input.attrs.is_empty()
        {
            let mut ty = input.ty.as_ref();
            loop {
                ty = match ty {
                    syn::Type::Reference(r) => &r.elem,
                    syn::Type::Paren(p) => &p.elem,
                    syn::Type::ImplTrait(opaque) => {
                        self.opaque.insert(opaque.impl_token.span.byte_range().start, opaque);
                        break;
                    }
                    _ => break,
                };
            }
        }
        syn::visit::visit_fn_arg(self, x)
    }
    fn visit_expr_method_call(&mut self, x: &'a syn::ExprMethodCall) {
        self.methods.insert(x.method.span().byte_range().start, x);
        syn::visit::visit_expr_method_call(self, x)
    }
    fn visit_expr_path(&mut self, x: &'a syn::ExprPath) {
        if let Some(last) = x.path.segments.last() {
            self.functions.insert(last.ident.span().byte_range().start, x);
        }
        syn::visit::visit_expr_path(self, x)
    }
}

#[derive(Default, Clone)]
pub(super) struct Edits(Vec<(Range<usize>, String)>);
impl Edits {
    pub fn put(&mut self, span: Range<usize>, code: impl Into<String>) {
        self.0.push((span, code.into()));
    }
    pub fn insert(&mut self, at: usize, code: impl Into<String>) {
        self.put(at..at, code)
    }
    pub fn take(&mut self, window: Range<usize>) -> Self {
        let mut found = Self::default();
        self.0.retain(|e| {
            if window.contains(&e.0.start) && e.0.end <= window.end {
                found.0.push(e.clone());
                false
            } else {
                true
            }
        });
        found
    }
    pub fn within(mut self, s: &str, window: Range<usize>) -> Result<String> {
        self.0.sort_by_key(|e| (e.0.start, e.0.end));
        self.0.dedup();
        let mut prev = window.start;
        let mut out = String::new();
        for (r, text) in self.0 {
            ensure!(
                window.start <= r.start
                    && r.end <= window.end
                    && prev <= r.start
                    && r.start <= r.end
                    && s.is_char_boundary(r.start)
                    && s.is_char_boundary(r.end),
                "overlapping dispatch edits"
            );
            out.push_str(&s[prev..r.start]);
            out.push_str(&text);
            prev = r.end;
        }
        out.push_str(&s[prev..window.end]);
        Ok(out)
    }
    pub fn finish(self, s: &str) -> Result<String> {
        self.within(s, 0..s.len())
    }
}

fn qualified(family: &str) -> String {
    format!("crate::__bald_dispatch::{}", companion(family))
}

fn bound(edits: &mut Edits, param: &syn::TypeParam, families: &BTreeSet<String>) -> Result<()> {
    ensure!(param.attrs.is_empty(), "attributed forwarding parameter");
    let addition = families.iter().map(|t| qualified(t)).collect::<Vec<_>>().join(" + ");
    if let Some(first) = param.bounds.first() {
        edits.insert(first.span().byte_range().start, format!("{addition} + "));
    } else {
        ensure!(param.colon_token.is_none(), "empty bound");
        edits.insert(param.ident.span().byte_range().end, format!(": {addition}"));
    }
    Ok(())
}

fn renamed(t: &str, m: &str) -> String {
    if t == "IoWrite" { format!("__bald_io_{m}") } else { format!("__bald_{m}") }
}

impl Count {
    fn validate(&self, items: &Items<'_>, at: usize) -> Result<()> {
        fn check(items: &Items<'_>, at: usize) -> Result<()> {
            let m = items.methods.get(&at).context("count in an opaque macro or unsupported expression")?;
            ensure!(
                m.method == "count" && m.turbofish.is_none() && m.args.is_empty() && m.attrs.is_empty(),
                "unsupported count syntax"
            );
            Ok(())
        }
        if let Some(start) = self.assertion {
            let m = items.macros.get(&start).context("unrecognized assertion around count")?;
            let args = m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated)?;
            let mut inner = Items::default();
            for arg in args.iter().take(2) {
                inner.visit_expr(arg);
            }
            check(&inner, at)
        } else {
            check(items, at)
        }
    }
}

impl File {
    pub(super) fn rewrite(&self, input: &str, test: &BTreeSet<String>) -> Result<String> {
        ensure!(!input.contains("__bald_"), "reserved method name already used");
        let syntax = syn::parse_file(input)?;
        let mut items = Items::default();
        items.visit_file(&syntax);
        let mut edits = Edits::default();
        self.extended.rewrite(input, &items, &mut edits, test.contains("Extend"))?;
        // Rust method lookup does not inherit imports from an enclosing
        // module. Import anonymously at the nearest module's closing brace,
        // after any inner attributes. Explicit paths need no imports.
        let mut imports = BTreeSet::new();
        for position in &self.default_clones {
            let name = items.types.get(position).context("expected a concrete local Clone type")?;
            let end = items.modules.iter().filter(|m| m.contains(position)).map(|m| m.end).min().unwrap_or(input.len());
            edits.insert(end, format!("\nimpl ::{NAME}::ForwardClone for {name} {{}}\n"));
        }
        let mut require = |position: usize, name: String| {
            let end = items.modules.iter().filter(|m| m.contains(&position)).map(|m| m.end).min();
            imports.insert((end.unwrap_or(input.len()), name));
        };
        for n in &self.text {
            let path = items.paths.get(n).context("missing resolved text trait")?;
            let last = path.segments.last().context("empty text trait")?;
            let syn::PathArguments::AngleBracketed(args) = &last.arguments else { bail!("expected AsMut<str>") };
            ensure!(
                matches!(args.args.first(),Some(syn::GenericArgument::Type(syn::Type::Path(p))) if p.path.is_ident("str")),
                "unexpected text type"
            );
            edits.put(path.span().byte_range(), qualified("AsMut"));
        }
        for (&n, call) in &self.calls {
            let name = &call.method;
            ensure!(input.get(n..n + name.len()) == Some(name), "method token mismatch for {name}");
            edits.put(n..n + name.len(), renamed(&call.family, name));
            match call.kind.as_str() {
                "dot" => require(n, companion(&call.family)),
                "type" => {
                    ensure!(items.functions.contains_key(&n), "macro-generated associated call");
                    require(n, companion(&call.family));
                }
                "trait" => {
                    let x = items.functions.get(&n).context("macro-generated trait path")?;
                    ensure!(x.path.segments.len() > 1, "unsupported abbreviated trait path");
                    let end = x.path.segments[x.path.segments.len() - 2].span().byte_range().end;
                    let start = x.path.span().byte_range().start;
                    edits.put(start..end, qualified(&call.family));
                }
                _ => bail!("unsupported method path"),
            }
        }

        for (&at, count) in &self.counts {
            count.validate(&items, at)?;
            require(at, "ForwardIterator".into());
            ensure!(input.get(at..at + 5) == Some("count"), "count token mismatch");
            edits.put(at..at + 5, if count.checked { "__bald_count_checked" } else { "__bald_count_wrapping" });
        }

        for (at, chain) in &self.maps {
            let terminal = items.methods.get(at).context("missing reduction")?;
            ensure!(terminal.attrs.is_empty(), "attributed mapped reduction");
            require(*at, "MapFold".into());
            if let Some(total) = &chain.sum {
                ensure!(terminal.method == "sum" && terminal.args.is_empty(), "wrong sum expression");
                let addition = if chain.checked { "a + b" } else { "a.wrapping_add(b)" };
                edits.put(
                    *at..terminal.paren_token.span.close().byte_range().end,
                    format!("__bald_finish(0{total}, |a, b| {addition})"),
                );
            } else {
                ensure!(terminal.method == "fold" && terminal.args.len() == 2, "wrong fold expression");
                edits.put(terminal.method.span().byte_range(), "__bald_finish");
            }
            let mut input = terminal.receiver.as_ref();
            for offset in &chain.offsets {
                while let syn::Expr::Paren(p) = input {
                    ensure!(p.attrs.is_empty(), "attributed map group");
                    input = &p.expr;
                }
                let syn::Expr::MethodCall(map) = input else { bail!("map is inside an expansion") };
                let name = map.method.span().byte_range();
                ensure!(
                    name.start == *offset && map.method == "map" && map.args.len() == 1 && map.attrs.is_empty(),
                    "inconsistent map sequence"
                );
                edits.put(name, "__bald_map");
                input = &map.receiver;
            }
            let receiver = input.span().byte_range();
            edits.insert(receiver.start, "crate::__bald_dispatch::MapSource(");
            edits.insert(receiver.end, ")");
        }

        let mut extra = BTreeMap::<usize, BTreeMap<usize, BTreeSet<String>>>::new();
        for (at, scope, family) in &self.bounds {
            // Bounds used exclusively in a moved method belong to its
            // new implementation. Do not narrow the original trait.
            let mut key = usize::MAX;
            for imp in &items.implementations {
                let header = imp.impl_token.span.byte_range().start..imp.brace_token.span.open().byte_range().start;
                if imp.trait_.is_none() || !header.contains(at) {
                    continue;
                }
                ensure!(
                    scope.is_some_and(|owner| imp.span().byte_range().contains(&owner)
                        && self.declarations.get(&owner).is_some_and(|(t, _)| t != "AsMut")),
                    "forwarding would narrow the original trait implementation"
                );
                key = header.start;
                break;
            }
            extra.entry(key).or_default().entry(*at).or_default().insert(family.clone());
        }
        let mut bounds = |key, edits: &mut Edits| -> Result<()> {
            if let Some(b) = extra.remove(&key) {
                for (n, types) in b {
                    if let Some(param) = items.params.get(&n) {
                        bound(edits, param, &types)?;
                    } else if let Some(arg) = items.opaque.get(&n) {
                        let first = arg.bounds.first().context("empty impl Trait bound")?;
                        let addition = types.iter().map(|t| qualified(t)).collect::<Vec<_>>().join(" + ");
                        edits.insert(first.span().byte_range().start, format!("{addition} + "));
                    } else {
                        bail!("expected editable generic parameter at byte {n}");
                    }
                }
            }
            Ok(())
        };
        bounds(usize::MAX, &mut edits)?;
        let mut resolved = BTreeSet::new();
        for imp in &items.implementations {
            let mut new_body = String::new();
            let mut family = None;
            for x in &imp.items {
                let syn::ImplItem::Fn(f) = x else { continue };
                let name = f.sig.ident.span().byte_range();
                let Some((t, m)) = self.declarations.get(&name.start) else { continue };
                ensure!(
                    resolved.insert(name.start) && f.sig.ident == m && f.sig.receiver().is_some(),
                    "unexpected override site"
                );
                let rename = renamed(t, m);
                edits.put(name, rename);
                if t == "AsMut" {
                    let syn::ReturnType::Type(_, ty) = &f.sig.output else { bail!("missing mutable text result") };
                    ensure!(
                        matches!(&**ty,syn::Type::Reference(r) if r.lifetime.is_none() && r.mutability.is_some() &&
                        matches!(&*r.elem,syn::Type::Path(p) if p.path.is_ident("str"))),
                        "unexpected text output"
                    );
                    edits.put(ty.span().byte_range(), "crate::__bald_dispatch::TextView<'_>");
                    continue;
                }
                ensure!(family.replace(t).is_none_or(|prev| prev == t), "two traits at the same impl");
                let range = f.span().byte_range();
                new_body.push_str(&edits.take(range.clone()).within(input, range.clone())?);
                // The moved bodies already contain the original line
                // breaks. Separate adjacent items without moving later
                // calls by an extra line per method.
                new_body.push(' ');
                edits.put(range, "");
            }
            if let Some(t) = family {
                ensure!(
                    imp.unsafety.is_none()
                        && imp.defaultness.is_none()
                        && imp.attrs.iter().all(|a| a.path().is_ident("cfg")
                            || a.path().is_ident("doc")
                            || a.path().is_ident("allow")),
                    "unsupported attributed or specialized impl"
                );
                let (_, path, _) = imp.trait_.as_ref().context("override without a trait")?;
                let header = imp.span().byte_range().start..imp.brace_token.span.open().byte_range().start;
                let mut copy = Edits::default();
                copy.put(path.span().byte_range(), qualified(t));
                bounds(imp.impl_token.span.byte_range().start, &mut copy)?;
                let before = copy.within(input, header)?;
                edits.insert(imp.span().byte_range().end, format!(" {before}{{ {new_body}}}"));
            }
        }
        ensure!(resolved.len() == self.declarations.len() && extra.is_empty(), "not every override could be forwarded");
        for (end, name) in imports {
            let cfg = if test.iter().any(|t| companion(t) == name) { "#[cfg(test)]\n" } else { "" };
            edits.insert(end, format!("\n{cfg}#[allow(unused_imports)]\nuse crate::__bald_dispatch::{name} as _;\n"));
        }
        edits.finish(input)
    }
}
