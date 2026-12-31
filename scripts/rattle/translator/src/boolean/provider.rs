//! A finite implementation family. Only split the single-parameter case
//! with a total two-way selection of unit variants. A companion method
//! calls the same trait default with a concrete owner in each branch.
use super::*;
use syn::{Expr, GenericParam, Item, ItemImpl, ItemTrait, TraitItem, spanned::Spanned};

fn bare(ty: &syn::Type) -> Option<&syn::Ident> {
    if let syn::Type::Path(t) = ty
        && t.qself.is_none()
    {
        t.path.get_ident()
    } else {
        None
    }
}

fn pair(path: &syn::Path, first: &syn::Ident) -> Result<syn::Ident> {
    ensure!(
        path.leading_colon.is_none()
            && path.segments.len() == 2
            && path.segments[0].ident == *first
            && path.segments.iter().all(|seg| seg.arguments.is_none()),
        "expected simple variant of {first}"
    );
    Ok(path.segments[1].ident.clone())
}

fn variant(block: &syn::Block, ty: &syn::Ident) -> Result<syn::Ident> {
    let [syn::Stmt::Expr(Expr::Path(p), None)] = block.stmts.as_slice() else { bail!("nontrivial boolean arm") };
    ensure!(p.qself.is_none() && p.attrs.is_empty(), "qualified boolean arm");
    pair(&p.path, ty)
}

pub(super) fn parameter(args: &syn::Generics) -> Result<&syn::Ident> {
    let Some(GenericParam::Const(param)) = args.params.first() else { bail!("expected const parameter") };
    ensure!(
        args.params.len() == 1
            && args.where_clause.is_none()
            && param.default.is_none()
            && param.attrs.is_empty()
            && bare(&param.ty).is_some_and(|n| n == "bool"),
        "expected single boolean parameter"
    );
    Ok(&param.ident)
}

pub(super) fn docs(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|attr| attr.path().is_ident("doc"))
}

fn method(source: &str, item: &syn::TraitItemFn, tr: &str, owner: &str, prefix: &str) -> Result<(String, String)> {
    let sig = &item.sig;
    let name = &sig.ident;
    ensure!(
        item.default.is_some()
            && sig.abi.is_none()
            && sig.constness.is_none()
            && sig.asyncness.is_none()
            && sig.unsafety.is_none()
            && sig.variadic.is_none()
            && sig.generics.where_clause.is_none()
            && item.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline")),
        "unsupported method in boolean family: {name}"
    );
    let mut vars = vec![];
    for arg in &sig.inputs {
        let syn::FnArg::Typed(arg) = arg else { bail!("boolean family has a receiver: {name}") };
        let syn::Pat::Ident(p) = &*arg.pat else { bail!("pattern in boolean method: {name}") };
        ensure!(
            p.attrs.is_empty()
                && arg.attrs.is_empty()
                && p.by_ref.is_none()
                && p.mutability.is_none()
                && p.subpat.is_none(),
            "nontrivial parameter in boolean method: {name}"
        );
        vars.push(p.ident.to_string());
    }
    let mut types = vec![];
    for p in &sig.generics.params {
        let GenericParam::Type(t) = p else { bail!("non-type parameter in boolean method: {name}") };
        ensure!(t.attrs.is_empty() && t.default.is_none(), "conditional type in boolean method");
        types.push(t.ident.to_string());
    }
    let span = sig.span().byte_range();
    let name_span = name.span().byte_range();
    let mut decl = source[span.clone()].to_owned();
    ensure!(
        !decl.contains("Self") && !decl.contains('!') && !decl.contains("impl ") && !decl.contains("r#"),
        "unsupported signature in boolean method: {name}"
    );
    decl.replace_range(name_span.start - span.start..name_span.end - span.start, &format!("{prefix}_{name}"));
    let turbofish = if types.is_empty() { String::new() } else { format!("::<{}>", types.join(", ")) };
    let args = vars.join(", ");
    let call = |bit| format!("<{owner}<{bit}> as {tr}>::{name}{turbofish}({args})");
    Ok((
        name.to_string(),
        format!(
            "\n    #[doc(hidden)] #[inline(always)]\n    pub {decl} {{\n        if {prefix} {{ {} }} else {{ {} }}\n    }}",
            call(true),
            call(false)
        ),
    ))
}

pub(super) fn items(file: &syn::File, index: usize) -> Result<(&ItemImpl, &[Item])> {
    let mut set = &file.items;
    loop {
        let item = set
            .iter()
            .find(|x| x.span().byte_range().contains(&index))
            .context("missing conditional implementation")?;
        match item {
            Item::Impl(i) if i.impl_token.span.byte_range().start == index => return Ok((i, set)),
            Item::Mod(m) => set = &m.content.as_ref().context("missing module body")?.1,
            _ => bail!("conditional implementation is not a freestanding item"),
        }
    }
}

pub(super) fn explicit(src: &Path, file: &Path, index: usize, rule: &Family, edits: &mut Edits) -> Result<()> {
    let source = fs::read_to_string(file)?;
    let ast = syn::parse_file(&source)?;
    let (instance, _) = items(&ast, index)?;
    if instance.items.iter().any(|i| matches!(i,syn::ImplItem::Const(c) if c.ident == rule.flag && docs(&c.attrs))) {
        return Ok(());
    }
    let at = instance.brace_token.span.close().byte_range().start;
    let (_, path, _) = instance.trait_.as_ref().context("expected a trait implementation")?;
    let tr = &source[path.span().byte_range()];
    // The trait default resolves its own constant even when an inherent
    // constant with the same spelling is visible on this owner.
    let body = format!("\n    const {}: bool = <Self as {tr}>::{}.{}_flag();\n", rule.flag, rule.key, rule.prefix);
    edits.add(src, file, at..at, body, "inherited flag")
}

struct Input {
    target: syn::ExprPath,
    pattern: syn::Path,
}
impl syn::parse::Parse for Input {
    fn parse(s: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let target = s.parse()?;
        s.parse::<syn::Token![,]>()?;
        let pattern = s.parse()?;
        let _ = s.parse::<Option<syn::Token![,]>>()?;
        Ok(Self { target, pattern })
    }
}

fn constants<'a>(
    decl: &'a ItemTrait,
    key: &syn::Ident,
    ty: &syn::Ident,
) -> Result<(&'a syn::TraitItemConst, &'a syn::TraitItemConst)> {
    let mut constants = decl.items.iter().filter_map(|i| if let TraitItem::Const(c) = i { Some(c) } else { None });
    let first = constants.next().context("missing selected constant")?;
    let second = constants.next().context("missing dependent flag")?;
    let (base, flag) = if first.ident == *key { (first, second) } else { (second, first) };
    ensure!(
        constants.next().is_none()
            && base.ident == *key
            && base.default.is_none()
            && bare(&base.ty) == Some(ty)
            && bare(&flag.ty).is_some_and(|n| n == "bool")
            && [base, flag]
                .iter()
                .all(|c| docs(&c.attrs) && c.generics.params.is_empty() && c.generics.where_clause.is_none()),
        "unsupported dependent constants"
    );
    Ok((base, flag))
}

pub(super) fn split(
    src: &Path,
    file: &Path,
    index: usize,
    names: (&str, &str),
    facts: &str,
    edits: &mut Edits,
) -> Result<Family> {
    let (trait_path, owner_path) = names;
    let (module, tr) = trait_path.rsplit_once("::").context("missing trait name")?;
    let (other, owner) = owner_path.rsplit_once("::").context("missing owner name")?;
    ensure!(module == other, "different modules in boolean selection");
    let source = fs::read_to_string(file)?;
    let ast = syn::parse_file(&source)?;
    let (instance, set) = items(&ast, index)?;
    let arg = parameter(&instance.generics)?;
    ensure!(
        instance.trait_.as_ref().is_some_and(|(neg, t, _)| neg.is_none() && t.is_ident(tr))
            && instance.attrs.is_empty()
            && instance.defaultness.is_none()
            && instance.unsafety.is_none(),
        "complex boolean implementation"
    );
    let Some(ty) = set.iter().find_map(|i| {
        if let Item::Struct(s) = i
            && s.ident == owner
        {
            Some(s)
        } else {
            None
        }
    }) else {
        bail!("missing boolean owner")
    };
    ensure!(
        matches!(ty.fields, syn::Fields::Unit) && matches!(ty.vis, syn::Visibility::Public(_)),
        "non-unit boolean owner"
    );
    parameter(&ty.generics)?;
    let Some(decl) = set.iter().find_map(|i| {
        if let Item::Trait(t) = i
            && t.ident == tr
        {
            Some(t)
        } else {
            None
        }
    }) else {
        bail!("missing local trait for boolean owner")
    };
    ensure!(
        decl.generics.params.is_empty()
            && decl.generics.where_clause.is_none()
            && docs(&decl.attrs)
            && decl.unsafety.is_none()
            && matches!(decl.vis, syn::Visibility::Public(_)),
        "nontrivial boolean trait"
    );
    let [syn::ImplItem::Const(value)] = instance.items.as_slice() else {
        bail!("expected one constant in boolean implementation")
    };
    let key = &value.ident;
    let ty = bare(&value.ty).context("unqualified enum type required")?;
    let Expr::If(c) = &value.expr else { bail!("expected a boolean conditional") };
    ensure!(
        value.attrs.is_empty()
            && c.attrs.is_empty()
            && matches!(&*c.cond,Expr::Path(p)
        if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident(arg)),
        "expected a bare boolean selector"
    );
    let Some((_, alt)) = &c.else_branch else { bail!("missing false arm") };
    let Expr::Block(no) = &**alt else { bail!("non-block false arm") };
    ensure!(no.attrs.is_empty() && no.label.is_none(), "attributed false arm");
    let yes = variant(&c.then_branch, ty)?;
    let no = variant(&no.block, ty)?;
    let (_, flag) = constants(decl, key, ty)?;
    let Some((eq, Expr::Macro(mac))) = &flag.default else { bail!("expected a default variant test") };
    let start = mac.span().byte_range().start;
    ensure!(
        mac.attrs.is_empty()
            && facts.lines().any(|s| s
                .strip_prefix("boolean_match\t")
                .and_then(|p| at(src, p).ok())
                .is_some_and(|(p, n)| p == file && n == start)),
        "unresolved core variant test"
    );
    let Input { target, pattern } = mac.mac.parse_body()?;
    ensure!(
        target.qself.is_none() && pair(&target.path, &syn::Ident::new("Self", proc_macro2::Span::call_site()))? == *key,
        "flag tests another constant"
    );
    let selected = pair(&pattern, ty)?;
    let Some(enumeration) = set.iter().find_map(|i| {
        if let Item::Enum(e) = i
            && e.ident == *ty
        {
            Some(e)
        } else {
            None
        }
    }) else {
        bail!("missing local boolean selection enum")
    };
    ensure!(
        enumeration.generics.params.is_empty()
            && [&yes, &no, &selected].into_iter().all(|v| enumeration
                .variants
                .iter()
                .any(|item| item.ident == *v && matches!(item.fields, syn::Fields::Unit))),
        "unsupported selection variant"
    );
    let prefix = format!("__rt_select_{}", &crate::reports::digest_bytes(trait_path.as_bytes())[..12]);
    let mut methods = BTreeSet::new();
    let mut helpers = String::new();
    for item in &decl.items {
        match item {
            TraitItem::Const(_) => {}
            TraitItem::Fn(f) => {
                let (name, body) = method(&source, f, tr, owner, &prefix)?;
                ensure!(methods.insert(name), "conditional boolean method");
                helpers.push_str(&body);
            }
            _ => bail!("unsupported item in boolean trait"),
        }
    }
    let flag = &flag.ident;
    let mut replacement = format!(
        "impl {ty} {{\n    #[doc(hidden)]\n    pub const fn {prefix}_flag(self) -> bool {{ ::core::matches!(self, {ty}::{selected}) }}\n}}\n"
    );
    for (value, variant) in [(false, no), (true, yes)] {
        replacement.push_str(&format!(
            "impl {tr} for {owner}<{value}> {{\n    const {key}: {ty} = {ty}::{variant};\n    const {flag}: bool = <Self as {tr}>::{key}.{prefix}_flag();\n}}\n"));
    }
    if !helpers.is_empty() {
        replacement.push_str(&format!(
            "#[allow(non_upper_case_globals)]\nimpl<const {prefix}: bool> {owner}<{prefix}> {{{helpers}\n}}"
        ));
    }
    edits.add(src, file, eq.span.byte_range().start..mac.span().byte_range().end, String::new(), "move default")?;
    edits.add(src, file, instance.span().byte_range(), replacement, "concrete implementations")?;
    Ok(Family { owner: owner_path.into(), prefix, key: key.to_string(), flag: flag.to_string(), methods })
}
