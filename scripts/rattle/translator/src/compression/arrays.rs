//! Rattle doesn't support these generic associated array initializers.
//! Specialize the private impls for the widths rustc actually selected.
//! The larger array exceeds Rattle's default constant evaluation budget.
//! Read *data*, never execute a program supplied by the input library.
use super::*;
use object::{Object, ObjectSection, ObjectSymbol};

pub(super) struct Constants {
    path: PathBuf,
    probe: String,
    tables: BTreeMap<usize, Vec<u8>>,
    pub(super) report: Value,
}

struct Family {
    path: PathBuf,
    offset: usize,
    widths: BTreeSet<usize>,
}

fn family(src: &Path, rows: [&str; 2], tag: &str) -> Result<Family> {
    let mut sites = BTreeSet::new();
    let mut widths = BTreeSet::new();
    for text in rows {
        let mut found = false;
        for line in text.lines().filter(|l| l.split('\t').next() == Some(tag)) {
            let fields = line.split('\t').collect::<Vec<_>>();
            let [_, site, _name, _lo, _hi, n] = fields.as_slice() else { bail!("invalid codec array evidence") };
            sites.insert(at(src, site)?);
            if tag != "codec_table" {
                let width = n.parse::<usize>().context("open generic codec width")?;
                ensure!((1..=4096).contains(&width), "out of range codec width");
                widths.insert(width);
            }
            found = true;
        }
        ensure!(found, "missing {tag} evidence");
    }
    ensure!(sites.len() == 1 && widths.len() <= 16, "ambiguous or excessive array family");
    let (path, offset) = sites.pop_first().unwrap();
    Ok(Family { path, offset, widths })
}

fn parameter(g: &syn::Generics) -> Result<String> {
    let mut it = g.params.iter();
    let Some(syn::GenericParam::Const(n)) = it.next() else { bail!("expected a const parameter") };
    ensure!(
        it.next().is_none()
            && g.where_clause.is_none()
            && n.default.is_none()
            && matches!(&n.ty,syn::Type::Path(p) if p.path.is_ident("usize")),
        "expected one usize parameter"
    );
    Ok(n.ident.to_string())
}

struct Definition<'a> {
    range: Range<usize>,
    ty: String,
    parameter: String,
    name: &'a syn::Ident,
    initializer: &'a syn::Expr,
}

fn definition(tree: &syn::File, offset: usize) -> Result<Definition<'_>> {
    for item in &tree.items {
        let syn::Item::Impl(block) = item else { continue };
        let [syn::ImplItem::Const(c)] = block.items.as_slice() else { continue };
        if c.const_token.span.byte_range().start != offset {
            continue;
        }
        ensure!(
            block.attrs.is_empty()
                && c.attrs.is_empty()
                && block.trait_.is_none()
                && matches!(c.vis, syn::Visibility::Inherited),
            "conditional or public array definition"
        );
        let n = parameter(&block.generics)?;
        let syn::Type::Path(p) = &*block.self_ty else { bail!("expected a private array type") };
        let seg = p.path.segments.last().context("missing array type")?;
        let syn::PathArguments::AngleBracketed(args) = &seg.arguments else { bail!("missing array parameter") };
        ensure!(
            p.qself.is_none()
                && p.path.segments.len() == 1
                && args.args.len() == 1
                && matches!(&args.args[0],syn::GenericArgument::Type(syn::Type::Path(p)) if p.path.is_ident(&n))
                && tree.items.iter().any(|i| matches!(i,syn::Item::Struct(s) if s.ident==seg.ident
                   && !matches!(s.vis,syn::Visibility::Public(_)))),
            "unexpected private array owner"
        );
        return Ok(Definition {
            range: block.span().byte_range(),
            ty: seg.ident.to_string(),
            parameter: n,
            name: &c.ident,
            initializer: &c.expr,
        });
    }
    bail!("unresolved private array definition")
}

fn initializers(family: Family, edits: &mut Edits) -> Result<BTreeSet<usize>> {
    let input = fs::read_to_string(&family.path)?;
    let tree = syn::parse_file(&input)?;
    let Definition { range, ty, parameter, name, initializer } = definition(&tree, family.offset)?;
    let syn::Expr::Struct(s) = initializer else { bail!("array initializer is not a struct literal") };
    ensure!(s.path.is_ident("Self") && s.rest.is_none(), "unsupported array constructor");
    let mut sizes = s.fields.iter().filter_map(|f| match &f.expr {
        syn::Expr::Repeat(r) if matches!(&*r.len,syn::Expr::Path(p) if p.path.is_ident(&parameter)) => {
            Some(r.len.span().byte_range())
        }
        _ => None,
    });
    let size = sizes.next().context("no repeated const array")?;
    ensure!(sizes.next().is_none(), "ambiguous repeated array");
    let expr = initializer.span().byte_range();
    let mut text = format!("trait __CodecInit: Sized {{ const {name}: Self; }}\n");
    for n in &family.widths {
        let value = format!("{}{n}{}", &input[expr.start..size.start], &input[size.end..expr.end]);
        text.push_str(&format!("impl __CodecInit for {ty}<{n}> {{ const {name}: Self = {value}; }}\n"));
    }
    // Keep line numbers for tracked buffer methods used after this impl.
    ensure!(!text.contains(['!', '#', '"']) && !text.contains("//"), "opaque const initializer");
    let text = text.replace('\n', " ") + &"\n".repeat(input[range.clone()].matches('\n').count());
    edits.entry(family.path).or_default().push((range, text, "specialized private initializer"));
    Ok(family.widths)
}

fn object(src: &Path, id: &str, p: &Package, path: &Path, probe: &str) -> Result<Vec<u8>> {
    let tmp = tempfile::tempdir()?;
    let out = tmp.path().join("arrays.o");
    let original = fs::read_to_string(path)?;
    fs::write(path, format!("{original}\n{probe}"))?;
    let mut rustc = Command::new("rustc");
    crate::resolve::configure_cargo(&mut rustc, p);
    let result = rustc
        .args([
            "--crate-name",
            id,
            "--crate-type=lib",
            "--edition",
            &p.edition,
            "--target",
            crate::graph::TARGET,
            "--emit=obj",
            "-Ccodegen-units=1",
            "--cap-lints=allow",
        ])
        .arg(src.join("lib.rs"))
        .arg("-o")
        .arg(&out)
        .output();
    fs::write(path, original)?;
    let run = result?;
    ensure!(run.status.success(), "reading selected const arrays: {}", String::from_utf8_lossy(&run.stderr));
    Ok(fs::read(out)?)
}

fn data(bytes: &[u8], name: &str) -> Result<Vec<u8>> {
    let file = object::File::parse(bytes)?;
    ensure!(
        file.format() == object::BinaryFormat::Elf
            && file.architecture() == object::Architecture::X86_64
            && file.is_little_endian()
            && file.kind() == object::ObjectKind::Relocatable,
        "unexpected const object"
    );
    let mut symbols = file.symbols().filter(|s| s.name().ok() == Some(name));
    let symbol = symbols.next().context("missing checksum array")?;
    ensure!(
        symbols.next().is_none()
            && symbol.kind() == object::SymbolKind::Data
            && symbol.is_definition()
            && symbol.size() == 8 * 256 * 4,
        "invalid checksum symbol"
    );
    let section = file.section_by_index(symbol.section_index().context("missing constant section")?)?;
    ensure!(
        section.kind() == object::SectionKind::ReadOnlyData && section.relocations().next().is_none(),
        "constant table includes pointers or writable data"
    );
    Ok(section.data_range(symbol.address(), symbol.size())?.context("incomplete constant array")?.to_vec())
}

fn render(bytes: &[u8]) -> String {
    let rows = bytes
        .as_chunks::<{ 4 * 256 }>()
        .0
        .iter()
        .map(|row| {
            let words = row.as_chunks::<4>().0.iter().copied().map(u32::from_le_bytes).collect::<Vec<_>>();
            format!("{words:?}")
        })
        .collect::<Vec<_>>();
    format!("[{}]", rows.join(",\n"))
}

pub(super) fn prepare(src: &Path, id: &str, p: &Package, rows: [&str; 2], edits: &mut Edits) -> Result<Constants> {
    let sizes = initializers(family(src, rows, "codec_init")?, edits)?;
    let table = family(src, rows, "codec_table")?;
    let calls = family(src, rows, "codec_width")?;
    ensure!(calls.path == table.path && calls.widths.iter().all(|n| *n <= 16), "unrelated or large braid widths");
    let input = fs::read_to_string(&table.path)?;
    let tree = syn::parse_file(&input)?;
    let Definition { range, ty, parameter: n, name, initializer } = definition(&tree, table.offset)?;
    ensure!(matches!(initializer, syn::Expr::Call(_)), "expected a table builder");
    // Require both direct users of the table to be local functions taking
    // the same const parameter. The Rust recheck rejects a missed caller.
    let mut use_at = None;
    for line in rows[0].lines().filter(|l| l.starts_with("codec_table\t")) {
        let lo = line.split('\t').nth(3).context("missing table use")?;
        let (file, pos) = at(src, lo)?;
        ensure!(file == table.path && use_at.replace(pos).is_none(), "multiple checksum array consumers");
    }
    let mut found = 0;
    for item in &tree.items {
        let syn::Item::Fn(f) = item else { continue };
        let entry = f.sig.fn_token.span.byte_range().start;
        let start = f.vis.span().byte_range().start;
        let block = f.block.span().byte_range();
        if calls.offset == start || calls.offset == entry || block.contains(&use_at.context("unresolved table use")?) {
            ensure!(parameter(&f.sig.generics)? == n, "different array parameter");
            edits.entry(table.path.clone()).or_default().push((
                block.start..block.start,
                format!("where {ty}<{n}>: __CodecTable "),
                "closed set of widths",
            ));
            found += 1;
        }
    }
    ensure!(found == 2, "array family requires one entry point and one helper");
    let mut probe = String::new();
    let mut text = format!("trait __CodecTable {{ const {name}: [[u32;256];8]; }}\n");
    for w in &calls.widths {
        probe.push_str(&format!(
            "#[unsafe(no_mangle)] pub static __codec_table_{w}: [[u32;256];8] = {ty}::<{w}>::{name};\n"
        ));
    }
    let obj = object(src, id, p, &table.path, &probe)?;
    let mut tables = BTreeMap::new();
    let mut digests = BTreeMap::new();
    for w in calls.widths {
        let raw = data(&obj, &format!("__codec_table_{w}"))?;
        text.push_str(&format!(
            "impl __CodecTable for {ty}<{w}> {{ const {name}: [[u32;256];8] = {}; }}\n",
            render(&raw)
        ));
        digests.insert(w, digest_bytes(&raw));
        tables.insert(w, raw);
    }
    edits.entry(table.path.clone()).or_default().push((range, text, "rustc const table"));
    let report = json!({"initializer_widths":sizes,"table_sha256":digests,"table_shape":[8,256],
        "original_expression":&input[initializer.span().byte_range()],"rechecked":"relocation-free object data"});
    Ok(Constants { path: table.path, probe, tables, report })
}

pub(super) fn recheck(src: &Path, id: &str, p: &Package, c: &Constants) -> Result<()> {
    let obj = object(src, id, p, &c.path, &c.probe)?;
    for (w, expected) in &c.tables {
        ensure!(data(&obj, &format!("__codec_table_{w}"))? == *expected, "checksum array changed at width {w}");
    }
    Ok(())
}
