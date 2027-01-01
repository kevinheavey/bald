//! Keep the CPU guards, the relaxed atomic cache and the original packed
//! loops in the guest. The two private SIMD vocabularies here are local
//! to the codec. Do not extend the shared CPU or vector passes.
use super::*;

const ADLER: &str = include_str!("adler.rs.in");
const COMPARE: &str = include_str!("compare.rs.in");
const IMPORT: &str = include_str!("import.rs.in");
const FOLD: &str = include_str!("fold.rs.in");

fn vocab(template: &str) -> Result<BTreeSet<String>> {
    let mut names = BTreeSet::new();
    for item in syn::parse_file(template)?.items {
        match item {
            syn::Item::Fn(f) if f.sig.ident.to_string().starts_with("__codec_") => {}
            syn::Item::Fn(f) => {
                names.insert(f.sig.ident.to_string());
            }
            syn::Item::Type(t) => {
                names.insert(t.ident.to_string());
            }
            syn::Item::Use(_) => {}
            _ => bail!("unexpected item in packed operations"),
        }
    }
    Ok(names)
}

#[derive(Default)]
struct Syntax<'a> {
    imports: BTreeMap<usize, &'a syn::ItemUse>,
    features: BTreeMap<usize, Vec<&'a syn::Attribute>>,
}
impl<'a> Visit<'a> for Syntax<'a> {
    fn visit_item_use(&mut self, item: &'a syn::ItemUse) {
        self.imports.insert(item.span().byte_range().start, item);
    }
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        if f.sig.unsafety.is_some() && f.sig.abi.is_none() {
            let attrs = f.attrs.iter().filter(|a| a.path().is_ident("target_feature")).collect::<Vec<_>>();
            if let Some(first) = attrs.first() {
                self.features.insert(first.span().byte_range().start, attrs);
            }
        }
        syn::visit::visit_item_fn(self, f);
    }
}

fn syntax(file: &syn::File) -> Syntax<'_> {
    let mut s = Syntax::default();
    s.visit_file(file);
    s
}

fn validate_import(u: &syn::ItemUse, names: &BTreeSet<String>) -> Result<()> {
    ensure!(u.attrs.is_empty() && matches!(u.vis, syn::Visibility::Inherited), "public or conditional vector import");
    let mut tree = &u.tree;
    for name in ["core", "arch", "x86_64"] {
        let syn::UseTree::Path(p) = tree else { bail!("expected x86_64 architecture import") };
        ensure!(p.ident == name, "nonstandard register source");
        tree = &p.tree;
    }
    let syn::UseTree::Group(group) = tree else { bail!("expected grouped register imports") };
    let mut seen = BTreeSet::new();
    for item in &group.items {
        let syn::UseTree::Name(n) = item else { bail!("renamed or open vector import") };
        ensure!(seen.insert(n.ident.to_string()), "repeated arch name");
    }
    ensure!(seen == *names, "inactive or unresolved arch names");
    Ok(())
}

fn attributes(input: &str, lo: usize, hi: usize, expected: &str) -> Result<Vec<Range<usize>>> {
    let tree = syn::parse_file(input)?;
    let inventory = syntax(&tree);
    let attrs = inventory.features.get(&lo).context("missing direct target annotations on unsafe codec function")?;
    ensure!(attrs[0].span().byte_range().end == hi, "mismatched feature span");
    let mut enabled = vec![];
    let mut ranges = vec![];
    for a in attrs {
        a.parse_nested_meta(|m| {
            if !m.path.is_ident("enable") {
                return Err(m.error("unrecognized target feature syntax"));
            }
            enabled.push(m.value()?.parse::<syn::LitStr>()?.value());
            Ok(())
        })?;
        ranges.push(a.span().byte_range());
    }
    ensure!(
        matches!(expected, "avx2" | "avx2,bmi2,bmi1") && enabled.join(",") == expected,
        "target features outside the x86-64-v3 codec baseline"
    );
    Ok(ranges)
}

// Closed-application reduction can mask an unused, standalone Debug
// derive on the alignment wrapper. The validated reachability pass
// blanks that attribute in place. Always compile the *original* leaf.
fn original_fold(staged: &str, original: &str) -> Result<()> {
    if staged == original {
        return Ok(());
    }
    let tree = syn::parse_file(original)?;
    let mut expected = original.to_owned();
    let mut masked = 0;
    for item in &tree.items {
        let syn::Item::Struct(s) = item else { continue };
        if s.ident != "Align16" || !matches!(s.vis, syn::Visibility::Inherited) {
            continue;
        }
        for a in &s.attrs {
            let r = a.span().byte_range();
            if &original[r.clone()] == "#[derive(Debug)]" {
                expected.replace_range(r.clone(), &" ".repeat(r.len()));
                masked += 1;
            }
        }
    }
    ensure!(masked == 1 && staged == expected, "CRC leaf differs from the original dependency");
    Ok(())
}

// Only the register and scratch-buffer initializations may precede
// the guards. In particular, reject any new side effect before a trap.
// The Rust leaf is kept intact and still checks these conditions.
fn fold_checks<'a>(source: &'a str, implementation: &syn::ItemImpl) -> Result<&'a str> {
    let method = |name: &str| -> Result<&[syn::Stmt]> {
        let mut matches = implementation.items.iter().filter_map(|item| match item {
            syn::ImplItem::Fn(f) if f.sig.ident == name => Some(f.block.stmts.as_slice()),
            _ => None,
        });
        let stmts = matches.next().context("missing fold method")?;
        ensure!(matches.next().is_none(), "ambiguous fold method");
        Ok(stmts)
    };
    let span = |stmts: &[syn::Stmt]| -> Result<Range<usize>> {
        let start = stmts.first().context("empty fold body")?.span().byte_range().start;
        let end = stmts.last().context("empty fold body")?.span().byte_range().end;
        Ok(start..end)
    };
    for (name, expected) in [
        ("fold", "unsafe { self.fold_help::<false>(&mut [], src, start) }"),
        ("fold_copy", "unsafe { self.fold_help::<true>(dst, src, 0) }"),
    ] {
        ensure!(&source[span(method(name)?)?] == expected, "different fold arguments");
    }
    let body = method("fold_help")?;
    for (i, expected) in [
        "let mut xmm_crc_part = reg([0; 4]);",
        "let mut partial_buf = Align16([0u8; 16]);",
        "let first = init_crc != CRC32_INITIAL_VALUE;",
        "assert!(src.len() >= 31 || !first);",
        "assert!(src.len() >= 64 || !first);",
        r#"if COPY {
            assert_eq!(dst.len(), src.len(), "dst and src must be the same length")
        }"#,
    ]
    .iter()
    .enumerate()
    {
        let stmt = body.get(i).context("missing fold check")?;
        ensure!(&source[stmt.span().byte_range()] == *expected, "different fold check {i}");
    }
    Ok(&source[span(&body[2..6])?])
}

fn declaration(original: &str, host: &str) -> Result<String> {
    let tree = syn::parse_file(original)?;
    let (mut reg, mut state, mut new, mut checks) = (None, None, None, None);
    for item in &tree.items {
        match item {
            syn::Item::Use(_) => {}
            syn::Item::Struct(s) if s.ident == "Align16" => {}
            syn::Item::Fn(f) if f.sig.ident == "reg" && f.sig.constness.is_some() => {
                reg = Some(f.span().byte_range());
            }
            syn::Item::Struct(s) if s.ident == "Accumulator" => {
                let mut fields = s.fields.iter();
                let field = fields.next().context("missing register state")?;
                let syn::Type::Array(a) = &field.ty else { bail!("register state is not an array") };
                ensure!(
                    fields.next().is_none()
                        && field.ident.as_ref().is_some_and(|i| i == "fold")
                        && matches!(&*a.elem,syn::Type::Path(t) if t.path.is_ident("__m128i"))
                        && &original[a.len.span().byte_range()] == "4",
                    "wrong CRC register layout"
                );
                state = Some(s.span().byte_range());
            }
            syn::Item::Impl(i)
                if i.trait_.is_none() && matches!(&*i.self_ty,syn::Type::Path(t) if t.path.is_ident("Accumulator")) =>
            {
                ensure!(checks.replace(fold_checks(original, i)?).is_none(), "multiple CRC implementations");
                let mut methods = BTreeSet::new();
                for member in &i.items {
                    if let syn::ImplItem::Fn(f) = member
                        && matches!(f.vis, syn::Visibility::Public(_))
                    {
                        methods.insert(f.sig.ident.to_string());
                        if f.sig.ident == "new" && f.sig.constness.is_some() {
                            new = Some(f.span().byte_range());
                        } else {
                            ensure!(f.sig.unsafety.is_some(), "unexpected safe CRC method");
                        }
                    }
                }
                ensure!(
                    methods == ["new", "fold", "fold_copy", "finish"].map(str::to_owned).into(),
                    "unsupported CRC interface"
                );
            }
            _ => bail!("unexpected item in private carryless folding module"),
        }
    }
    Ok(IMPORT
        .replace("@host@", host)
        .replace("@checks@", checks.context("missing CRC fold checks")?)
        .replace("@register@", &original[reg.context("missing register constructor")?])
        .replace("@state@", &original[state.context("missing CRC state")?])
        .replace("@constructor@", &original[new.context("missing CRC constructor")?]))
}

fn cpu_query(input: &str) -> Result<String> {
    let m = syn::parse_str::<syn::ExprMacro>(input)?;
    let segments = m.mac.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>();
    ensure!(segments == ["std", "is_x86_feature_detected"] && m.attrs.is_empty(), "indirect feature detection");
    let feature = syn::parse2::<syn::LitStr>(m.mac.tokens)?.value();
    ensure!(
        matches!(feature.as_str(), "avx2" | "bmi1" | "bmi2" | "sse" | "sse4.1" | "sse4.2" | "avx512f" | "pclmulqdq"),
        "unreviewed codec feature {feature}"
    );
    Ok(feature)
}

fn rows(s: &str) -> Vec<&str> {
    let mut rows = s.lines().filter(|l| l.starts_with("cpu_") || l.starts_with("vector_")).collect::<Vec<_>>();
    rows.sort_unstable();
    rows
}

pub(super) fn stage(
    src: &Path,
    id: &str,
    p: &Package,
    normal: &str,
    tests: &str,
    factors: [&str; 2],
    edits: &mut Edits,
) -> Result<(String, String, Value)> {
    let evidence = rows(normal);
    ensure!(evidence == rows(tests), "test-only CPU or vector operations");
    for (bits, n, size) in [(128, 2, 16), (256, 4, 32)] {
        let record = format!("vector_type\t__m{bits}i\ti64\t{n}\t{size}\t{size}\tstd::arch::x86_64::__m{bits}i");
        ensure!(evidence.contains(&record.as_str()), "unexpected register definition");
    }
    let name = format!("checksum_host_{id}");
    let mut queries = Vec::new();
    let mut enabled = BTreeMap::new();
    let mut imports = BTreeMap::<(PathBuf, usize), BTreeSet<String>>::new();
    let mut folds = BTreeSet::new();
    let mut host = String::new();
    let mut declarations = format!("\n#[rust_path = \"{name}\"]\nunsafe extern \"Rust\" {{\n");
    for line in evidence {
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["cpu_detect", lo, hi, "true", "std::is_x86_feature_detected"] => {
                let (path, range) = span(src, lo, hi)?;
                let input = fs::read_to_string(&path)?;
                let call = input.get(range.clone()).context("feature span")?;
                let feature = cpu_query(call)?;
                let symbol = format!("__codec_detect_{}", queries.len());
                host.push_str(&format!("pub fn {symbol}() -> bool {{ {call} }}\n"));
                declarations.push_str(&format!("    fn {symbol}() -> bool;\n"));
                queries.push(feature);
                edits.entry(path).or_default().push((
                    range,
                    format!("(unsafe {{ crate::{symbol}() }})"),
                    "Rust CPU query",
                ));
            }
            ["cpu_features", lo, hi, "true", owner, features] => {
                let (path, range) = span(src, lo, hi)?;
                ensure!(enabled.insert(*owner, *features).is_none(), "duplicate codec target annotation");
                if *features == "pclmulqdq,sse2,sse4.1" {
                    folds.insert(path);
                    continue;
                }
                let input = fs::read_to_string(&path)?;
                for attr in attributes(&input, range.start, range.end, features)? {
                    let blank = " ".repeat(attr.len());
                    edits.entry(path.clone()).or_default().push((attr, blank, "x86-64-v3 target"));
                }
            }
            ["vector_import", loc, "direct", op] => {
                imports.entry(at(src, loc)?).or_default().insert(op.to_string());
            }
            ["vector_use" | "vector_type" | "vector_types_complete" | "vector_control" | "vector_legacy", ..] => {}
            _ => bail!("unsupported packed evidence {}", fields[0]),
        }
    }
    ensure!(
        queries.iter().any(|q| q == "pclmulqdq")
            && queries.iter().any(|q| q == "bmi2")
            && folds.len() == 1
            && imports.len() == 3,
        "incomplete packed codec"
    );
    declarations.push_str("}\n");
    let root = src.join("lib.rs");
    let lib = fs::read_to_string(&root)?;
    edits.entry(root).or_default().push((lib.len()..lib.len(), declarations, "detector imports"));
    let path = folds.pop_first().unwrap();
    let mut adler = Some(vocab(ADLER)?);
    let mut compare = Some(vocab(COMPARE)?);
    let mut fold = None;
    for ((file, pos), ops) in imports {
        let input = fs::read_to_string(&file)?;
        let tree = syn::parse_file(&input)?;
        let syntax = syntax(&tree);
        let item = syntax.imports.get(&pos).context("unresolved direct import")?;
        validate_import(item, &ops)?;
        let range = item.span().byte_range();
        if file == path {
            ensure!(
                ops.contains("_mm_clmulepi64_si128")
                    && ops.contains("__m128i")
                    && !edits.contains_key(&file)
                    && fold.is_none(),
                "overlapping CRC module"
            );
            let original = p.cargo_source.as_ref().unwrap_or(&p.src).join(file.strip_prefix(src)?);
            let original = fs::read_to_string(original)?;
            original_fold(&input, &original)?;
            edits.entry(file).or_default().push((0..input.len(), declaration(&input, &name)?, "CRC import"));
            fold = Some(original);
        } else if adler.as_ref() == Some(&ops) {
            adler = None;
            dots::specialize(src, &file, &tree, factors, edits)?;
            edits.entry(file).or_default().push((range, ADLER.to_owned(), "packed sums and weighted products"));
        } else if compare.as_ref() == Some(&ops) {
            compare = None;
            edits.entry(file).or_default().push((range, COMPARE.to_owned(), "packed byte comparison"));
        } else {
            bail!("unrecognized private vector vocabulary");
        }
    }
    ensure!(adler.is_none() && compare.is_none(), "missing packed operations");
    let fold = fold.context("missing carryless product implementation")?;
    let tree = syn::parse_file(&lib)?;
    let initial = tree
        .items
        .iter()
        .find_map(|item| match item {
            syn::Item::Const(c)
                if c.ident == "CRC32_INITIAL_VALUE"
                    && c.attrs.iter().all(|a| a.path().is_ident("doc"))
                    && matches!(&*c.ty,syn::Type::Path(t) if t.path.is_ident("u32"))
                    && matches!(&*c.expr, syn::Expr::Lit(_)) =>
            {
                Some(&lib[c.span().byte_range()])
            }
            _ => None,
        })
        .context("unresolved initial CRC")?;
    host.push_str(&format!("mod fold;\n{initial}\n{FOLD}"));
    let dir = src.parent().context("missing stage")?.join("checksum_host");
    fs::create_dir(&dir)?;
    fs::write(dir.join("lib.rs"), &host)?;
    fs::write(dir.join("fold.rs"), &fold)?;
    let temp = tempfile::tempdir()?;
    let mut rustc = Command::new("rustc");
    crate::resolve::configure_cargo(&mut rustc, p);
    let output = rustc
        .args([
            "--crate-name",
            &name,
            "--edition",
            &p.edition,
            "--crate-type=lib",
            "--target",
            crate::graph::TARGET,
            "--cap-lints=allow",
            "--emit=metadata",
            "-o",
        ])
        .arg(temp.path().join("host.rmeta"))
        .arg(dir.join("lib.rs"))
        .output()?;
    ensure!(output.status.success(), "checking CRC leaf: {}", String::from_utf8_lossy(&output.stderr));
    let report = json!({"crate":name,"features":p.features,"detectors":queries,"target_features":enabled,
        "guarded":["fold", "fold_copy"],"fold":path.strip_prefix(src)?,"fold_sha256":digest_bytes(fold.as_bytes()),"source_sha256":emit::hash(&dir)?});
    let rules = format!(
        r#"rust_library(
    name = "{name}",
    crate_name = "{name}",
    crate_root = "checksum_host/lib.rs",
    srcs = ["checksum_host/lib.rs", "checksum_host/fold.rs"],
    edition = "{}",
    crate_features = {},
    rustc_flags = ["--cap-lints=allow", "-Copt-level=3", "-Cdebug-assertions=no", "-Coverflow-checks=no"],
)
"#,
        p.edition,
        json!(p.features)
    );
    Ok((rules, format!("    rust_deps = [\":{name}\"],\n"), report))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fold_checks_are_an_exact_prefix_and_match_both_callers() -> Result<()> {
        let input = r#"impl Accumulator {
    unsafe fn fold(&mut self, src: &[u8], start: u32) {
        unsafe { self.fold_help::<false>(&mut [], src, start) }
    }
    unsafe fn fold_copy(&mut self, dst: &mut [u8], src: &[u8]) {
        unsafe { self.fold_help::<true>(dst, src, 0) }
    }
    unsafe fn fold_help<const COPY: bool>(&mut self, dst: &mut [u8], src: &[u8], init_crc: u32) {
        let mut xmm_crc_part = reg([0; 4]);
        let mut partial_buf = Align16([0u8; 16]);
        let first = init_crc != CRC32_INITIAL_VALUE;
        assert!(src.len() >= 31 || !first);
        // Keep the second guard, even at exactly 31 bytes.
        assert!(src.len() >= 64 || !first);
        if COPY {
            assert_eq!(dst.len(), src.len(), "dst and src must be the same length")
        }
        run();
    }
}"#;
        let parsed = syn::parse_str(input)?;
        let checks = fold_checks(input, &parsed)?;
        assert!(checks.starts_with("let first =") && checks.ends_with('}'));
        assert_eq!(checks.matches("assert!").count(), 2);
        assert!(checks.contains("assert_eq!") && !checks.contains("run();"));
        for bad in [
            input.replace("src, 0", "src, 1"),
            input.replace("src, start", "src, 0"),
            input.replace("let first", "write(); let first"),
            input.replace(">= 64", "> 64"),
            input.replace("if COPY", "if !COPY"),
            input.replace("dst.len()", "src.len()"),
        ] {
            assert!(fold_checks(&bad, &syn::parse_str(&bad)?).is_err());
        }
        Ok(())
    }

    #[test]
    fn only_a_blanked_private_debug_derive_may_differ_from_the_fold_leaf() -> Result<()> {
        let orig = "#[derive(Debug)]\n#[repr(C, align(16))]\nstruct Align16<T>(T);";
        let quiet = orig.replace("#[derive(Debug)]", &" ".repeat(16));
        original_fold(orig, orig)?;
        original_fold(&quiet, orig)?;
        for other in
            [quiet.replace("16))", "32))"), quiet.trim_start().to_owned(), quiet.replace("struct", "pub struct")]
        {
            assert!(original_fold(&other, orig).is_err());
        }
        assert!(original_fold(&quiet, &orig.replace("Debug", "Clone")).is_err());
        Ok(())
    }

    #[test]
    fn private_imports_and_stacked_features_are_closed() -> Result<()> {
        let ops = vocab(COMPARE)?;
        let names = ops.iter().cloned().collect::<Vec<_>>().join(",");
        let source = format!("use core::arch::x86_64::{{{names}}};");
        validate_import(&syn::parse_str(&source)?, &ops)?;
        for wrong in [
            format!("pub {source}"),
            source.replace("core::", "other::"),
            source.replace("__m256i", "__m256i as Bytes"),
            source.replace("__m256i", "__m128i"),
        ] {
            assert!(validate_import(&syn::parse_str(&wrong)?, &ops).is_err());
        }
        let first = "#[target_feature(enable=\"avx2\")]";
        let code =
            format!("{first}#[target_feature(enable=\"bmi2\")]#[target_feature(enable=\"bmi1\")]unsafe fn run(){{}}");
        assert_eq!(attributes(&code, 0, first.len(), "avx2,bmi2,bmi1")?.len(), 3);
        for wrong in [code.replace("unsafe ", ""), code.replace("bmi2", "avx512f"), code.replace("bmi1", "bmi2")] {
            assert!(attributes(&wrong, 0, first.len(), "avx2,bmi2,bmi1").is_err());
        }
        assert!(attributes(&code, 0, first.len(), "avx2").is_err());
        assert!(cpu_query("detected!(\"avx2\")").is_err());
        assert!(cpu_query("std::is_x86_feature_detected!(name)").is_err());
        assert!(cpu_query("std::is_x86_feature_detected!(\"avx512bw\")").is_err());
        Ok(())
    }
}
