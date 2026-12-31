//! An associated output on the unsized receiver is what Rattle cannot
//! express. Retain both accessor bodies and the borrow of the receiver.
//! Put the trait on the ID. Multiple implementations for a slice would
//! otherwise be ambiguous to Rattle even with different ID arguments.
use super::*;
use proc_macro2::{Delimiter, TokenTree};
use std::ops::Range;
use syn::{ItemImpl, spanned::Spanned};

pub(super) const MODULE: &str = "__bald_elements";
pub(super) const FILE: &str = "__bald_elements.rs";
pub(super) const SOURCE: &str = include_str!("elements.rs.in");
const DECL: &str = "\n#[doc(hidden)] pub mod __bald_elements;\n";

#[derive(PartialEq, Eq)]
pub(super) struct Element {
    pub site: Site,
    pub origin: Option<usize>,
    pub header: String,
}

pub(super) fn owner(k: &str) -> bool {
    k.starts_with("element:")
}

fn trait_name(op: &str) -> Result<&'static str> {
    match op {
        "index" => Ok("ElementIndex"),
        "index_mut" => Ok("ElementIndexMut"),
        _ => bail!("invalid element operation"),
    }
}

pub(super) fn call(target: &Target, local: bool, base: &str, index: &str) -> Result<String> {
    let name = trait_name(&target.method)?;
    let root = if local {
        "crate".to_owned()
    } else {
        let (dep, _) = target.key.trim_start_matches("element:").split_once("::").context("missing ID crate")?;
        format!("::{}", syn::parse_str::<syn::Ident>(dep)?)
    };
    Ok(format!("(*{root}::{MODULE}::{name}::{PREFIX}{}({base}, {index}))", target.method))
}

fn macro_body(unit: &syn::File, origin: usize, start: usize, end: usize) -> Result<()> {
    let item = unit
        .items
        .iter()
        .find_map(|i| match i {
            syn::Item::Macro(m) if m.mac.path.span().byte_range().start == origin => Some(m),
            _ => None,
        })
        .context("index template must be a module-level macro")?;
    ensure!(
        item.ident.is_some()
            && item.mac.path.is_ident("macro_rules")
            && item.attrs.iter().all(|a| a.path().is_ident("doc")),
        "unsupported index macro attributes"
    );
    let v: Vec<_> = item.mac.tokens.clone().into_iter().collect();
    let [TokenTree::Group(matcher), TokenTree::Punct(eq), TokenTree::Punct(gt), TokenTree::Group(body), tail @ ..] =
        &v[..]
    else {
        bail!("expected one index macro arm")
    };
    ensure!(
        eq.as_char() == '='
            && gt.as_char() == '>'
            && body.delimiter() == Delimiter::Brace
            && (tail.is_empty() || matches!(tail,[TokenTree::Punct(p)] if p.as_char()==';')),
        "expected one braced index macro arm"
    );
    let tokens: Vec<_> = matcher.stream().into_iter().collect();
    for (i, tok) in tokens.iter().enumerate() {
        let valid = match (i % 5, tok) {
            (0, TokenTree::Punct(p)) => p.as_char() == '$',
            (1, TokenTree::Ident(_)) => true,
            (2, TokenTree::Punct(p)) => p.as_char() == ':',
            (3, TokenTree::Ident(n)) => n == "ident",
            (4, TokenTree::Punct(p)) => p.as_char() == ',',
            _ => false,
        };
        ensure!(valid, "expected identifier parameters in index template");
    }
    let mut first = false;
    for token in body.stream() {
        let span = token.span().byte_range();
        if span.start == start {
            first = matches!(&token, TokenTree::Ident(id) if id == "impl");
        }
        if first && span.end == end && matches!(token, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace) {
            return Ok(());
        }
    }
    bail!("expected a whole index impl directly in the macro arm")
}

fn signature<'a>(item: &'a ItemImpl, op: &str) -> Result<(&'a syn::Ident, &'a syn::Type, &'a syn::ImplItemFn)> {
    let [s] = item.generics.params.iter().collect::<Vec<_>>()[..] else { bail!("expected one element parameter") };
    let syn::GenericParam::Type(param) = s else { bail!("expected slice element type") };
    ensure!(
        item.attrs.is_empty()
            && item.unsafety.is_none()
            && item.defaultness.is_none()
            && item.generics.where_clause.is_none()
            && param.attrs.is_empty()
            && param.default.is_none()
            && param.bounds.is_empty(),
        "unsupported element impl header"
    );
    let param = &param.ident;
    let direct = |ty: &syn::Type| matches!(ty,syn::Type::Path(p) if p.qself.is_none() && p.path.is_ident(param));
    ensure!(matches!(&*item.self_ty,syn::Type::Slice(s) if direct(&s.elem)), "expected a generic slice receiver");
    let (None, path, _) = item.trait_.as_ref().context("expected index trait")? else { bail!("negative slice impl") };
    let syn::PathArguments::AngleBracketed(args) = &path.segments.last().unwrap().arguments else {
        bail!("expected an ID argument")
    };
    let [syn::GenericArgument::Type(key)] = args.args.iter().collect::<Vec<_>>()[..] else {
        bail!("expected one ID type")
    };
    ensure!(matches!(key,syn::Type::Path(p) if p.qself.is_none()), "expected a direct ID type");
    let method = match item.items.as_slice() {
        [syn::ImplItem::Type(t), syn::ImplItem::Fn(m)]
            if op == "index" && t.ident == "Output" && t.attrs.is_empty() && direct(&t.ty) =>
        {
            m
        }
        [syn::ImplItem::Fn(m)] if op == "index_mut" => m,
        _ => bail!("unsupported element indexing impl"),
    };
    ensure!(
        method.sig.ident == op
            && method.attrs.iter().all(|a| a.path().is_ident("inline") || a.path().is_ident("doc"))
            && matches!(method.vis, syn::Visibility::Inherited),
        "unsupported index method"
    );
    Ok((param, key, method))
}

// Parsing the original template as Rust requires a same-width spelling
// of each metavariable. Recover every retained token from the original.
fn edits(source: &str, start: usize, template: bool, op: &str) -> Result<Vec<(Range<usize>, String)>> {
    let spelling = if template { source.replace('$', "_") } else { source.to_owned() };
    let item = syn::parse_str::<ItemImpl>(&spelling)?;
    let (param, key, method) = signature(&item, op)?;
    ensure!(!source[param.span().byte_range()].contains('$'), "expanded generic element name");
    let key = &source[key.span().byte_range()];
    let mut result = vec![];
    let mut edit = |span: Range<usize>, replacement| result.push((span.start + start..span.end + start, replacement));
    let path = &item.trait_.as_ref().unwrap().1;
    edit(path.span().byte_range(), format!("crate::{MODULE}::{}<{param}>", trait_name(op)?));
    edit(item.self_ty.span().byte_range(), key.to_string());
    let receiver = method.sig.receiver().context("missing Index receiver")?;
    ensure!(
        receiver.reference.is_some()
            && receiver.colon_token.is_none()
            && receiver.attrs.is_empty()
            && receiver.mutability.is_some() == (op == "index_mut"),
        "unsupported Index receiver"
    );
    let borrow = if op == "index_mut" { "&mut " } else { "&" };
    edit(receiver.span().byte_range(), format!("__bald_row_slice: {borrow}[{param}]"));
    // Only direct receiver references can be renamed. A nested item or
    // macro may have its own binding or treat the tokens as source.
    #[derive(Default)]
    struct Uses {
        receiver: Vec<Range<usize>>,
        unsupported: bool,
    }
    impl<'ast> syn::visit::Visit<'ast> for Uses {
        fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
            if p.qself.is_none() && p.path.is_ident("self") {
                self.receiver.push(p.path.span().byte_range());
            } else {
                syn::visit::visit_expr_path(self, p);
            }
        }
        fn visit_ident(&mut self, i: &'ast syn::Ident) {
            self.unsupported |= i == "Self";
        }
        fn visit_item(&mut self, _: &'ast syn::Item) {
            self.unsupported = true;
        }
        fn visit_macro(&mut self, _: &'ast syn::Macro) {
            self.unsupported = true;
        }
    }
    let mut uses = Uses::default();
    syn::visit::Visit::visit_block(&mut uses, &method.block);
    ensure!(!uses.unsupported, "unsupported Self, nested item or macro in element accessor");
    for name in uses.receiver {
        edit(name, "__bald_row_slice".into());
    }
    if let syn::ImplItem::Type(ty) = &item.items[0] {
        let span = ty.span().byte_range();
        edit(span.clone(), edit::blank(&source[span]));
    }
    let syn::ReturnType::Type(_, ty) = &method.sig.output else { bail!("missing output") };
    let syn::Type::Reference(r) = &**ty else { bail!("expected reference output") };
    ensure!(r.mutability.is_some() == (op == "index_mut"), "unexpected element mutability");
    let syn::Type::Path(output) = &*r.elem else { bail!("expected reference to element type") };
    let mut path = output.path.segments.iter();
    ensure!(output.qself.is_none(), "qualified element output");
    if path.next().is_some_and(|p| p.ident == "Self")
        && path.next().is_some_and(|p| p.ident == "Output")
        && path.next().is_none()
    {
        edit(output.span().byte_range(), param.to_string());
    } else {
        ensure!(output.path.is_ident(param), "expected direct element type");
    }
    edit(method.sig.ident.span().byte_range(), format!("{PREFIX}{op}"));
    Ok(result)
}

pub(super) fn apply(src: &Path, first: &Scan, changes: &mut edit::Changes) -> Result<()> {
    if first.elements.is_empty() {
        return Ok(());
    }
    let root = src.join("lib.rs");
    let out = src.join(FILE);
    ensure!(
        !out.try_exists()? && !src.join(MODULE).try_exists()? && !out.with_extension("rt").try_exists()?,
        "element module collision"
    );
    let mut written = BTreeMap::new();
    for ((_, op), row) in &first.elements {
        let (file, a, b) = &row.site;
        if let Some(old) = written.insert(row.site.clone(), (op, row.origin)) {
            ensure!(old == (op, row.origin) && row.origin.is_some(), "conflicting element index expansions");
            continue;
        }
        let text = fs::read_to_string(file)?;
        if let Some(pos) = row.origin {
            macro_body(&syn::parse_file(&text)?, pos, *a, *b)?;
        }
        let source = text.get(*a..*b).context("invalid element indexing coordinates")?;
        changes.entry(file.clone()).or_default().extend(edits(source, *a, row.origin.is_some(), op)?);
    }
    let end = fs::read_to_string(&root)?.len();
    changes.entry(root).or_default().push((end..end, DECL.into()));
    fs::write(out, SOURCE)?;
    Ok(())
}

// An expanded impl header has the whole template's diagnostic span,
// including the changed trait path. Preserve every other byte and check
// both spans against the corresponding compiler item at its stable ID.
pub(super) fn header(a: &str, b: &str, old: &Scan, new: &Scan) -> bool {
    if !a.starts_with("fn ") {
        return false;
    }
    old.elements.iter().any(|(k, row)| {
        let Some(next) = new.elements.get(k) else { return false };
        if row.origin.is_none() || next.origin.is_none() || old.hashes.get(k) != new.hashes.get(k) {
            return false;
        }
        let op = &k.1;
        let Some((prefix, tail)) = a.split_once(&format!("<impl at {}>::{op}(", row.header)) else { return false };
        !prefix.contains(['"', '(', '=']) && b == format!("{prefix}<impl at {}>::{PREFIX}{op}({tail}", next.header)
    })
}
