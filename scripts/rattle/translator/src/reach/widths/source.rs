use super::*;
use crate::reports::digest_bytes;
use anchors::{Change, Edit};
use syn::{Block, Expr, ExprConst, GenericParam, Item, Signature, Stmt};

fn function<'a>(parsed: &'a syn::File, site: &Site) -> Result<(&'a Signature, &'a Block)> {
    let matched = |sig: &Signature| sig.ident.span().byte_range().start == site.at;
    for item in &parsed.items {
        match item {
            Item::Fn(f) if matched(&f.sig) => return Ok((&f.sig, &f.block)),
            Item::Impl(i) if i.trait_.is_none() && i.defaultness.is_none() => {
                for child in &i.items {
                    if let syn::ImplItem::Fn(f) = child
                        && matched(&f.sig)
                    {
                        return Ok((&f.sig, &f.block));
                    }
                }
            }
            _ => {}
        }
    }
    bail!("width must be forwarded by a top-level function or inherent method")
}

struct Blocks<'a>(Vec<&'a ExprConst>);
impl<'a> Visit<'a> for Blocks<'a> {
    fn visit_expr_const(&mut self, c: &'a ExprConst) {
        self.0.push(c)
    }
    fn visit_item(&mut self, _: &'a Item) {}
}

fn message(block: &Block, guard: &Guard) -> Result<(Range<usize>, String)> {
    let mut found = Blocks(vec![]);
    found.visit_block(block);
    let [value] = found.0.as_slice() else { bail!("expected one inline constant") };
    let range = value.span().byte_range();
    ensure!(range.start == guard.expression && value.attrs.is_empty(), "changed inline constant");
    let [Stmt::Expr(Expr::MethodCall(call), None)] = value.block.stmts.as_slice() else {
        bail!("expected an expect call")
    };
    let Expr::Call(new) = &*call.receiver else { bail!("expected a constructor") };
    let Expr::Path(path) = &*new.func else { bail!("indirect constructor") };
    let Some(Expr::Path(input)) = new.args.first() else { bail!("expected the const parameter directly") };
    let Some(Expr::Lit(lit)) = call.args.first() else { bail!("computed message") };
    let syn::Lit::Str(msg) = &lit.lit else { bail!("expected a string literal") };
    ensure!(
        call.method == "expect"
            && call.turbofish.is_none()
            && call.args.len() == 1
            && call.attrs.is_empty()
            && new.args.len() == 1
            && new.attrs.is_empty()
            && path.attrs.is_empty()
            && path.qself.is_none()
            && path.path.segments.last().is_some_and(|s| s.ident == "new" && s.arguments.is_none())
            && input.attrs.is_empty()
            && input.qself.is_none()
            && input.path.is_ident(guard.function.param.as_str())
            && lit.attrs.is_empty()
            && msg.suffix().is_empty(),
        "unsupported inline constant expression"
    );
    Ok((range, format!("{:?}", msg.value())))
}

fn witnesses(marker: &str, values: &BTreeSet<usize>, msg: &str) -> String {
    let mut code = format!(
        "\n#[doc(hidden)] pub struct {marker}<const N: usize>;\n\
        #[doc(hidden)] pub trait {marker}Bound {{ const VALUE: ::core::num::NonZeroUsize; }}\n"
    );
    for n in values {
        code.push_str(&format!(
            "impl {marker}Bound for {marker}<{n}> {{ \
            const VALUE: ::core::num::NonZeroUsize = match ::core::num::NonZeroUsize::new({n}) {{ \
            ::core::option::Option::Some(value) => value, \
            ::core::option::Option::None => ::core::panic!(\"{{}}\", {msg}), \
            }}; }}\n"
        ));
    }
    code
}

pub(super) fn write(
    family: &Family,
    regular: &BTreeSet<usize>,
    guard: &Guard,
    unit: &str,
    p: &Package,
    copy: &Package,
) -> Result<Applied> {
    let mut sites = family.sites.values().filter(|s| s.unit() == unit).peekable();
    let file = &sites.peek().context("missing width owner")?.file;
    let path = file.strip_prefix(&p.src)?;
    ensure!(file.canonicalize()? == *file && !path.as_os_str().is_empty(), "unverified width path");
    let original = fs::read_to_string(file)?;
    let dest = copy.src.join(path);
    ensure!(fs::read_to_string(&dest)? == original, "width input changed");
    let parsed = syn::parse_file(&original)?;
    let provider = guard.function.unit();
    let prefix = if unit == provider { "crate".to_string() } else { format!("::{provider}") };
    let marker = format!("__Width{}", &digest_bytes(guard.function.key.as_bytes())[..10]);
    ensure!(!original.contains(&marker), "width marker collision");
    let ty = format!("{prefix}::{marker}");
    let mut edits = Vec::new();
    let mut bounds = vec![];
    let mut checked = None;
    let mut appended = String::new();
    for site in sites {
        ensure!(site.file == *file, "multiple files forward the checked parameter");
        let (sig, body) = function(&parsed, site)?;
        let param = &site.param;
        ensure!(
            sig.generics.where_clause.is_none() && sig.generics.params.iter().any(|p| {
                matches!(p,GenericParam::Const(c) if c.ident==param.as_str()&&c.attrs.is_empty()&&c.default.is_none()
                &&matches!(&c.ty,Type::Path(t) if t.qself.is_none()&&t.path.is_ident("usize")))
            }),
            "expected a plain usize parameter without a where clause"
        );
        let at = body.brace_token.span.open().byte_range().start;
        ensure!(original[at + 1..].lines().next().unwrap_or("").trim().is_empty(), "width bound moves executable code");
        edits.push(Edit { range: at..at, replacement: format!(" where {ty}<{param}>: {ty}Bound "), prefix: 0 });
        bounds.push(json!({"function":site.key,"parameter":param,"byte":site.at}));
        if site == &guard.function {
            ensure!(path == Path::new("lib.rs"), "checked constant must be at the crate root");
            let (range, msg) = message(body, guard)?;
            ensure!(!original[range.clone()].contains(['\n', '\r']), "multiline width expression");
            let replacement = format!("<{ty}<{param}> as {ty}Bound>::VALUE");
            checked = Some(range.clone());
            edits.push(Edit { range, replacement, prefix: 0 });
            appended = witnesses(&marker, &family.widths, &msg);
        }
    }
    let report = json!({"source":path,"bounds":bounds,"marker":marker,"provider":provider,
        "rule":"positive const parameter","classification":"application subset",
        "checked":["library","test"],"selected_widths":regular,
        "additional_test_widths":family.widths.difference(regular).collect::<Vec<_>>(),
        "limit":"Only the selected application and the recorded concrete arguments. Zero and any unlisted width have no implementation."});
    let patch = Change { file: dest, path: file.clone(), edits, report };
    let witness = checked.as_ref().map(|_| Witness {
        param: guard.function.param.clone(),
        values: family.widths.clone(),
        kind: Kind::NonZero,
    });
    finish(patch, &original, checked, marker, &appended, witness)
}

pub(super) fn finish(
    mut patch: Change,
    original: &str,
    checked: Option<Range<usize>>,
    marker: String,
    appended: &str,
    witness: Option<Witness>,
) -> Result<Applied> {
    let edits = &mut patch.edits;
    edits.sort_by_key(|e| e.range.start);
    let mut output = String::new();
    let mut offset = 0;
    let mut read = None;
    for edit in edits.iter() {
        ensure!(offset <= edit.range.start, "overlapping width edits");
        output.push_str(&original[offset..edit.range.start]);
        let at = output.len();
        output.push_str(&edit.replacement);
        if Some(&edit.range) == checked.as_ref() {
            read = Some(at..output.len());
        }
        offset = edit.range.end;
    }
    output.push_str(&original[offset..]);
    let added = (!appended.is_empty()).then_some(output.len()..output.len() + appended.len());
    output.push_str(appended);
    syn::parse_file(&output)?;
    patch.report["input_sha256"] = json!(digest_bytes(original.as_bytes()));
    patch.report["output_sha256"] = json!(digest_bytes(output.as_bytes()));
    fs::write(&patch.file, output)?;
    Ok(Applied { patch, original: checked, read, added, marker, checked: witness })
}
