//! A narrow, explicit module boundary. Collect pairs as consecutive
//! words on the producer side and borrow them as fixed arrays in Rust.
use super::*;
use syn::{Expr, GenericArgument, PathArguments, Stmt, spanned::Spanned};

fn input(t: &Type) -> Result<Option<String>> {
    let Type::Reference(r) = t else { return Ok(None) };
    let Type::Slice(s) = &*r.elem else { return Ok(None) };
    let Type::Array(a) = &*s.elem else { return Ok(None) };
    ensure!(r.mutability.is_none() && r.lifetime.is_none(), "expected shared, elided array borrow");
    ensure!(
        matches!(&a.len,Expr::Lit(l) if matches!(&l.lit,syn::Lit::Int(i) if i.base10_digits()=="2" && i.suffix().is_empty())),
        "expected pairs"
    );
    Ok(Some(data(&a.elem)?))
}

fn consumer(source: &str) -> Result<(String, String, String)> {
    let file = syn::parse_file(source)?;
    let mut found = None;
    for item in file.items {
        let Item::Fn(f) = item else { continue };
        if !matches!(f.vis, Visibility::Public(_)) {
            continue;
        }
        for arg in &f.sig.inputs {
            let FnArg::Typed(a) = arg else { continue };
            let Some(word) = input(&a.ty)? else { continue };
            ensure!(found.is_none(), "ambiguous pair inputs");
            ensure!(
                matches!(&f.sig.output,ReturnType::Type(_,t) if scalar(t).is_ok_and(|n|n=="bool")),
                "pair consumer must report acceptance as bool"
            );
            let Pat::Ident(id) = &*a.pat else { bail!("expected a named pair parameter") };
            ensure!(id.mutability.is_none(), "mutable binding on pair input");
            let name = &id.ident;
            let mut code = source.to_owned();
            // Bounds and alignment are enforced by Rust. Neither compiler
            // needs to agree on a tuple layout and there is no second buffer.
            let check =
                format!("\nif {name}.len() % 2 != 0 {{ return false; }}\nlet {name} = {name}.as_chunks::<2>().0;\n");
            code.insert_str(f.block.brace_token.span.open().byte_range().end, &check);
            code.replace_range(a.ty.span().byte_range(), &format!("&[{word}]"));
            found = Some((code, word, f.sig.ident.to_string()));
        }
    }
    found.context("expected one shared slice of scalar pairs in the shim")
}

// A type-correct early exit such as vec![Default::default()] could
// silently emit one scalar instead of two after return type inference.
#[derive(Default)]
struct Exits {
    bypass: bool,
}
impl<'ast> syn::visit::Visit<'ast> for Exits {
    fn visit_expr_return(&mut self, _: &'ast syn::ExprReturn) {
        self.bypass = true;
    }
    fn visit_macro(&mut self, _: &'ast syn::Macro) {
        self.bypass = true;
    }
    fn visit_expr_try(&mut self, _: &'ast syn::ExprTry) {
        self.bypass = true;
    }
}

fn producer(source: &str, word: &str) -> Result<(String, String)> {
    let file = syn::parse_file(source)?;
    let mut exports = Vec::new();
    for item in &file.items {
        let Item::Fn(f) = item else { bail!("expected an isolated module of free functions") };
        if matches!(f.vis, Visibility::Public(_)) {
            exports.push(f)
        }
    }
    let [f] = exports.as_slice() else { bail!("expected one public producer") };
    let mut exits = Exits::default();
    syn::visit::Visit::visit_block(&mut exits, &f.block);
    ensure!(!exits.bypass, "producer must have no explicit returns, macros or ? before packing");
    let sig = &f.sig;
    ensure!(
        sig.generics.params.is_empty()
            && sig.unsafety.is_none()
            && sig.asyncness.is_none()
            && sig.abi.is_none()
            && sig.constness.is_none(),
        "expected a plain producer"
    );
    let ReturnType::Type(_, ret) = &sig.output else { bail!("missing producer result") };
    let Type::Path(path) = &**ret else { bail!("expected Vec of pairs") };
    ensure!(
        path.qself.is_none()
            && path.path.leading_colon.is_none()
            && path.path.segments.len() == 1
            && path.path.segments[0].ident == "Vec",
        "expected Vec"
    );
    let PathArguments::AngleBracketed(args) = &path.path.segments[0].arguments else { bail!("missing vector element") };
    let Some(GenericArgument::Type(Type::Tuple(pair))) = args.args.first() else { bail!("expected tuple elements") };
    ensure!(
        args.args.len() == 1 && pair.elems.len() == 2 && pair.elems.iter().all(|t| data(t).is_ok_and(|s| s == word)),
        "producer and consumer must agree on both words"
    );
    let Some(Stmt::Expr(Expr::MethodCall(call), None)) = f.block.stmts.last() else { bail!("expected a tail collect") };
    ensure!(
        call.method == "collect" && call.attrs.is_empty() && call.turbofish.is_none() && call.args.is_empty(),
        "expected a plain collect"
    );
    let original_at = call.method.span().byte_range().start;
    let flat_map = "flat_map(|(first, second)| [first, second]).";
    let pair_range = pair.span().byte_range();
    let mapped_at = original_at - pair_range.len() + word.len();
    let mut code = source.to_owned();
    code.insert_str(original_at, flat_map);
    code.replace_range(pair_range, word);
    // User-defined methods with identical spelling need not implement
    // iterator semantics. Check the definitions and actual vector elements.
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().to_owned();
    let path = src.join("lib.rs");
    let graph = crate::graph::Graph::new();
    let resolver = crate::resolve::Resolver::new(&graph)?;
    let pkg = crate::graph::Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let collect = |at: usize, elem: &str| format!("vector_collect\t{}:{at}\t{elem}", path.display());
    let check = |text: &str, wanted: &[String]| -> Result<()> {
        std::fs::write(&path, text)?;
        for test in [false, true] {
            let facts = resolver.inspect_pairs("pair_source", &pkg, &src, test)?;
            for fact in wanted {
                ensure!(
                    facts.lines().filter(|l| *l == fact).count() == 1,
                    "missing or ambiguous standard iterator operation: {fact}"
                );
            }
        }
        Ok(())
    };
    check(source, &[collect(original_at, &format!("({word}, {word})"))])?;
    check(
        &code,
        &[format!("iterator_flat_map\t{}:{mapped_at}", path.display()), collect(mapped_at + flat_map.len(), word)],
    )?;
    Ok((code, sig.ident.to_string()))
}

pub(super) fn generate(name: &str, source: &str, module: &str) -> Result<Value> {
    let (shim, word, sink) = consumer(source)?;
    let (packed, entry) = producer(module, &word)?;
    let mut result = imports(name, &shim)?;
    result["generated_shim_sha256"] = result["sha256"].take();
    result["sha256"] = json!(crate::reports::digest_bytes(source.as_bytes()));
    result["pairs"] = json!({"producer":entry,"consumer":sink,"word":word,
        "source_sha256":crate::reports::digest_bytes(module.as_bytes()),
        "module":packed,"shim":shim,
        "limits":"Changes the isolated producer result to a scalar vector. Odd word counts return false. Check both generated modules and the client's use of the encoded vector."});
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    const PRODUCER: &str = "pub fn rows() -> Vec<(u32,u32)> { (1..4).map(|n|(n,n+1)).collect() }";
    const SHIM: &str = "pub fn send(items:&[[u32;2]])->bool { items == [[1,2],[2,3],[3,4]] || items.is_empty() }";
    #[test]
    fn round_trip() -> Result<()> {
        let r = generate("wire", SHIM, PRODUCER)?;
        let temp = tempfile::tempdir()?;
        let src = temp.path().join("main.rs");
        let bin = temp.path().join("check");
        let code = format!(
            "{}\n{}\nfn main(){{let v=rows();assert_eq!(v,[1,2,2,3,3,4]);assert!(send(&v));assert!(send(&[]));assert!(!send(&v[..5]));}}",
            r["pairs"]["module"].as_str().unwrap(),
            r["pairs"]["shim"].as_str().unwrap()
        );
        std::fs::write(&src, code)?;
        ensure!(
            std::process::Command::new("rustc")
                .args(["--edition=2024", "-O"])
                .arg(src)
                .arg("-o")
                .arg(&bin)
                .status()?
                .success()
                && std::process::Command::new(bin).status()?.success(),
            "failed generated client"
        );
        Ok(())
    }
    #[test]
    fn reject_custom_collect() {
        let fake = "pub fn rows()->Vec<(u32,u32)> {struct Source; impl Source {fn collect(self)->Vec<(u32,u32)>{Vec::new()}} Source.collect()}";
        let error = generate("demo", SHIM, fake).unwrap_err();
        assert!(error.to_string().contains("standard iterator operation"), "{error}");
    }
    #[test]
    fn refuse_invalid_boundaries() {
        for p in [
            PRODUCER.replace("{ (1", "{ if true { return Default::default(); } (1"),
            PRODUCER.replace("{ (1", "{ exit!(); (1"),
            PRODUCER.replace("u32,u32", "i32,u32"),
            PRODUCER.replace("collect()", "other()"),
            PRODUCER.replace("collect()", "collect::<Vec<_>>()"),
            format!("{PRODUCER} pub fn more(){{}}"),
        ] {
            assert!(generate("demo", SHIM, &p).is_err());
        }
        for s in [
            SHIM.replace("&[", "&mut ["),
            SHIM.replace(";2", ";3"),
            SHIM.replace("bool", "u8"),
            SHIM.replace("u32", "i32"),
            format!("{SHIM} {}", SHIM.replace("send", "other")),
        ] {
            assert!(generate("demo", &s, PRODUCER).is_err());
        }
    }
}
