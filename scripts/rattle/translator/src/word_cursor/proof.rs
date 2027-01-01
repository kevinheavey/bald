//! Require eight available bytes for a native read, one for a scalar
//! read. All callers have to prove this, including calls made with a
//! computed suffix. For loops, also prove the cursor stays in range
//! and a successful search can never return an out-of-bounds index.
use super::*;
use crate::{
    byte_machine::conditions::Conditions,
    reports::{digest, digest_bytes},
};
use syn::{Item, ItemFn, Pat, spanned::Spanned, visit::Visit};

pub(super) struct Read {
    file: PathBuf,
    rendered: String,
    annotated: String,
    name: String,
    claims: Vec<String>,
    scoped: Vec<String>,
    invariants: Vec<windows::Invariant>,
}

impl Read {
    pub(super) fn report(&self) -> Value {
        json!({"file":self.file, "reader":self.name, "obligations":self.claims, "rust_sha256":self.rendered,
            "dialect_sha256":digest_bytes(self.annotated.as_bytes()),
            "checked_loops":self.invariants.iter().map(|v|&v.function).collect::<Vec<_>>(),
            "scoped_auto":self.scoped})
    }
}

// Every answer is tied to the name of the selected declaration, call
// and result binding. Don't guess a compiler-generated suffix.
struct Binding<'a> {
    call: &'a Extent,
    result: Option<String>,
}

impl<'a> Visit<'a> for Binding<'_> {
    fn visit_local(&mut self, node: &'a syn::Local) {
        if let Some(init) = &node.init
            && init.expr.span().byte_range() == *self.call
            && matches!(init.expr.as_ref(), syn::Expr::Call(_) | syn::Expr::Unary(_))
            && let Pat::Ident(pat) = &node.pat
            && pat.by_ref.is_none()
            && pat.subpat.is_none()
        {
            self.result = Some(pat.ident.to_string());
        }
        syn::visit::visit_local(self, node);
    }

    fn visit_item(&mut self, _: &'a Item) {}
    fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
}

fn enclosing<'a>(file: &'a syn::File, site: &Extent) -> Option<&'a ItemFn> {
    file.items.iter().find_map(|item| {
        let Item::Fn(f) = item else { return None };
        let range = f.block.span().byte_range();
        (range.start <= site.start && range.end >= site.end && f.sig.generics.params.is_empty()).then_some(f)
    })
}

pub(super) fn binding(f: &ItemFn, expr: &Extent) -> Option<String> {
    let mut name = Binding { call: expr, result: None };
    name.visit_block(&f.block);
    name.result
}

fn prefix(load: &Step) -> String {
    let p = load.scope.trim_start_matches("::").replace("::", "-");
    if p.is_empty() { p } else { p + "-" }
}

pub(super) fn names(file: &syn::File, steps: &[Step], load: &Step) -> Option<(String, String, Vec<String>)> {
    let reader = enclosing(file, &load.span)?;
    let site = reader.sig.ident.span().byte_range();
    let syn::FnArg::Typed(arg) = reader.sig.inputs.first()? else {
        return None;
    };
    let Pat::Ident(input) = &*arg.pat else {
        return None;
    };
    if reader.sig.inputs.len() != 1
        || reader.sig.unsafety.is_none()
        || !steps.iter().any(|s| s.op == "helper" && s.span == site)
        || !matches!(reader.block.stmts.as_slice(), [syn::Stmt::Expr(e,None)] if e.span().byte_range() == load.span)
    {
        return None;
    }
    let ident = reader.sig.ident.to_string();
    let prefix = prefix(load);
    let mut claims = vec![format!("{prefix}{ident}-returns")];
    let mut seen = BTreeSet::new();
    for call in steps.iter().filter(|s| s.op == "call" && s.args.get(1) == Some(&site)) {
        let f = enclosing(file, &call.span)?;
        if !seen.insert(f.sig.ident.to_string()) {
            return None;
        }
        claims.push(format!("{prefix}{}-{ident}-{}-requires", f.sig.ident, binding(f, &call.span)?));
    }
    let valid = |s: &str| s.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'));
    let arg = input.ident.to_string();
    if claims.len() == 1 || !valid(&arg) || !claims.iter().all(|s| valid(s)) {
        return None;
    }
    Some((ident, arg, claims))
}

pub(super) fn prepare(
    src: &Path,
    path: &Path,
    steps: &[Step],
    (before, rendered): (&str, &Rendered),
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
) -> Result<Option<Read>> {
    let mut candidates = steps.iter().filter(|s| s.op == "unaligned");
    let (Some(load), None) = (candidates.next(), candidates.next()) else {
        return Ok(None);
    };
    let Some((name, argument, mut claims)) = names(&syn::parse_file(before)?, steps, load) else {
        return Ok(None);
    };
    let after = &rendered.text;
    let Some(conditions) = Conditions::collect(&syn::parse_file(after)?) else {
        return Ok(None);
    };
    let selection = Conditions::resolve([&conditions].into_iter(), id, p, r)?;
    let Some(mut code) = conditions.project(after, &selection)? else {
        return Ok(None);
    };
    let ast = syn::parse_file(&code)?;
    let mut readers = ast.items.iter().filter_map(|item| match item {
        Item::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    });
    let (Some(reader), None) = (readers.next(), readers.next()) else {
        bail!("changed word reader after cfg selection")
    };
    let [syn::Stmt::Expr(expr, None)] = reader.block.stmts.as_slice() else { bail!("changed word read body") };
    let expected =
        format!("::core::primitive::usize::from_ne_bytes(*{BYTES}[{argument}..].first_chunk::<8>().unwrap())");
    if code[expr.span().byte_range()] != expected {
        return Ok(None);
    }
    let at = reader.block.brace_token.span.open().byte_range().start;
    let clause = format!(
        " requires {{ {argument} + 8 ≤ length {BYTES}.now }} \
      ensures {{ result ≡ of_little_endian (take 8 (drop {argument} {BYTES}.now)) % 2 ^ usize_bits }} "
    );
    let mut additions = vec![(at, clause)];
    let mut scoped = vec![];
    let mut invariants = vec![];
    if let Some(scan) = &rendered.scan {
        let p = prefix(load);
        let mut clauses = scan.clauses.clone();
        for item in &ast.items {
            if let Item::Fn(f) = item
                && let Some(text) = clauses.remove(&f.sig.ident.to_string())
            {
                additions.push((f.block.brace_token.span.open().byte_range().start, text));
                scoped.push(format!("{p}{}", f.sig.ident));
            }
        }
        ensure!(clauses.is_empty() && scan.reader == name, "changed byte search after cfg selection");
        claims.extend(scan.claims.iter().map(|goal| format!("{p}{goal}")));
        for mut v in scan.invariants.iter().cloned() {
            v.function.insert_str(0, &p);
            invariants.push(v);
        }
    }
    additions.sort_by_key(|(pos, _)| Reverse(*pos));
    for (pos, text) in additions {
        code.insert_str(pos, &text);
    }
    let imports = ast.items.first().context("missing byte cursor module")?.span().byte_range().start;
    if !invariants.is_empty() {
        code.insert_str(imports, "ghost { from native.List use get_elem? };\n");
    }
    code.insert_str(imports, "ghost { from Rattle.core.specs.Numbers.Bits use of_little_endian };\n");
    code.insert_str(0, "#![dialect(Rust)]\n");
    Ok(Some(Read {
        file: path.strip_prefix(src)?.into(),
        rendered: digest_bytes(after.as_bytes()),
        annotated: code,
        name,
        claims,
        scoped,
        invariants,
    }))
}

pub(super) fn publish(items: &[Read], src: &Path, id: &str) -> Result<()> {
    if items.is_empty() {
        return Ok(());
    }
    let mut claims = BTreeSet::new();
    let mut scoped = BTreeSet::new();
    for item in items {
        let file = src.join(&item.file);
        ensure!(
            file.extension().is_some_and(|e| e == "rs")
                && digest(&file)? == item.rendered
                && !file.with_extension("rt").try_exists()?,
            "stale byte cursor proof input"
        );
        for name in &item.claims {
            ensure!(claims.insert(name), "ambiguous byte cursor proof");
        }
        for name in &item.scoped {
            ensure!(scoped.insert(name), "ambiguous byte cursor tactic");
        }
    }
    let root = src.parent().context("missing byte cursor stage")?.join("proofs");
    fs::create_dir_all(&root)?;
    let proofs = root.join("ByteWords.antt");
    ensure!(!proofs.try_exists()?, "conflicting byte cursor proofs");
    let mut out = "from RattleGenerated.Prelude use ThisTarget\n\
        mod ByteWords ⦃this_target : ThisTarget⦄ where\n\
        from Rattle.core.specs.Lemmas.Auto use auto\n"
        .to_owned();
    for name in &claims {
        out.push_str(&format!("from Rattle.{id}.crate.needs use {name}-goal\n"));
    }
    for name in scoped {
        out.push_str(&format!("pub from Rattle.core.specs.Lemmas.Auto use auto as {name}-default_tactic\n"));
    }
    for name in claims {
        out.push_str(&format!("pub {name} {{𝓁}} : {name}-goal {{𝓁}}\n{name} k = grind auto\n"));
    }
    let loops = items.iter().flat_map(|p| &p.invariants).collect::<Vec<_>>();
    if !loops.is_empty() {
        windows::publish(&root, id, &loops)?;
    }
    for item in items {
        let file = src.join(&item.file);
        fs::write(file.with_extension("rt"), &item.annotated)?;
        fs::remove_file(file)?;
    }
    fs::write(proofs, out)?;
    Ok(())
}
