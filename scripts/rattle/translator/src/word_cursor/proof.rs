//! A checked unaligned native load requires eight available bytes.
//! Publish this as an obligation on the private helper. All of its
//! callers must prove it, including calls made with a computed suffix.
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
}

impl Read {
    pub(super) fn report(&self) -> Value {
        json!({"file":self.file, "reader":self.name, "obligations":self.claims, "rust_sha256":self.rendered,
            "dialect_sha256":digest_bytes(self.annotated.as_bytes())})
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
            && matches!(init.expr.as_ref(), syn::Expr::Call(_))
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

fn names(file: &syn::File, steps: &[Step], load: &Step) -> Option<(String, String, Vec<String>)> {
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
    let prefix = load.scope.trim_start_matches("::").replace("::", "-");
    let prefix = if prefix.is_empty() { prefix } else { prefix + "-" };
    let mut claims = vec![format!("{prefix}{ident}-returns")];
    let mut seen = BTreeSet::new();
    for call in steps.iter().filter(|s| s.op == "call" && s.args.get(1) == Some(&site)) {
        let f = enclosing(file, &call.span)?;
        if !seen.insert(f.sig.ident.to_string()) {
            return None;
        }
        let mut name = Binding { call: &call.span, result: None };
        name.visit_block(&f.block);
        claims.push(format!("{prefix}{}-{ident}-{}-requires", f.sig.ident, name.result?));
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
    [before, after]: [&str; 2],
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
) -> Result<Option<Read>> {
    let mut candidates = steps.iter().filter(|s| s.op == "unaligned");
    let (Some(load), None) = (candidates.next(), candidates.next()) else {
        return Ok(None);
    };
    let Some((name, argument, claims)) = names(&syn::parse_file(before)?, steps, load) else {
        return Ok(None);
    };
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
    code.insert_str(at, &clause);
    let imports = ast.items.first().context("missing byte cursor module")?.span().byte_range().start;
    code.insert_str(imports, "ghost { from Rattle.core.specs.Numbers.Bits use of_little_endian };\n");
    code.insert_str(0, "#![dialect(Rust)]\n");
    Ok(Some(Read {
        file: path.strip_prefix(src)?.into(),
        rendered: digest_bytes(after.as_bytes()),
        annotated: code,
        name,
        claims,
    }))
}

pub(super) fn publish(items: &[Read], src: &Path, id: &str) -> Result<()> {
    if items.is_empty() {
        return Ok(());
    }
    let mut claims = BTreeSet::new();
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
    for name in claims {
        out.push_str(&format!("pub {name} {{𝓁}} : {name}-goal {{𝓁}}\n{name} k = grind auto\n"));
    }
    for item in items {
        let file = src.join(&item.file);
        fs::write(file.with_extension("rt"), &item.annotated)?;
        fs::remove_file(file)?;
    }
    fs::write(proofs, out)?;
    Ok(())
}
