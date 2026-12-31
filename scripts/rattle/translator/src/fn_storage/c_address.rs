//! Rust permits a cast from a C function pointer to an address-sized
//! integer. Record the same path through a raw pointer first. The raw
//! conversion has a separate MIR comparison against the generated code.
use super::*;

#[derive(Debug, PartialEq, Eq)]
struct Conversion {
    owner: String,
    signature: String,
    target: String,
    word: bool,
    enclosed: bool,
    chained: bool,
}

type Sites = BTreeMap<PathBuf, BTreeMap<(usize, usize), Conversion>>;
#[derive(Default)]
struct Evidence {
    sites: Sites,
    owners: BTreeMap<(String, String), usize>,
}

pub(crate) fn candidate(records: &str) -> bool {
    records.lines().any(|r| r.starts_with("c_address"))
}

fn collect(src: &Path, records: &str) -> Result<Evidence> {
    let mut found = Evidence::default();
    for row in records.lines().filter(|r| r.starts_with("c_address")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        if let ["c_address_refuse", owner, why] = fields.as_slice() {
            bail!("C pointer conversion in {owner}: {why}");
        }
        let ["c_address", start, end, owner, signature, raw, word, enclosed, chained, key] = fields.as_slice() else {
            bail!("invalid C pointer evidence")
        };
        let (file, i) = at(src, start)?;
        let (other, j) = at(src, end)?;
        let value = Conversion {
            owner: owner.to_string(),
            signature: signature.to_string(),
            target: raw.to_string(),
            word: word.parse()?,
            enclosed: enclosed.parse()?,
            chained: chained.parse()?,
        };
        ensure!(
            i < j && file == other && found.sites.entry(file).or_default().insert((i, j), value).is_none(),
            "overlapping C pointer sites"
        );
        *found.owners.entry((key.to_string(), raw.to_string())).or_default() += 1;
    }
    ensure!(!found.sites.is_empty(), "missing C function pointer evidence");
    Ok(found)
}

type Words = BTreeMap<(String, String), usize>;

fn tokens(source: &str) -> Result<String> {
    source
        .parse::<proc_macro2::TokenStream>()
        .map_err(|_| anyhow::anyhow!("invalid conversion tokens"))
        .map(|s| s.to_string())
}

fn operand<'a>(expression: &'a syn::ExprCast, text: &'a str) -> Option<(&'a str, &'a str)> {
    let syn::Expr::Path(p) = &*expression.expr else { return None };
    if !expression.attrs.is_empty() || p.qself.is_some() || !p.attrs.is_empty() || p.path.get_ident().is_none() {
        return None;
    }
    Some((text.get(p.span().byte_range())?, text.get(expression.ty.span().byte_range())?))
}

// Check the exact change to the whole expanded crate. A string, a
// different type, a test-only use or extra matching cast cannot stand
// in for one of the actual compiler-selected inputs.
fn check_control(original: &str, control: &str, words: &Words) -> Result<()> {
    struct Change<'a> {
        text: &'a str,
        needed: &'a Words,
        seen: Words,
        positions: Vec<usize>,
    }
    impl<'ast> Visit<'ast> for Change<'_> {
        fn visit_expr_cast(&mut self, e: &'ast syn::ExprCast) {
            if matches!(&*e.ty, syn::Type::Path(_))
                && let Some((value, target)) = operand(e, self.text)
                && let Ok(name) = tokens(target)
            {
                let key = (value.to_string(), name);
                if self.needed.contains_key(&key) {
                    *self.seen.entry(key).or_default() += 1;
                    self.positions.push(e.as_token.span.byte_range().start);
                }
            }
            syn::visit::visit_expr_cast(self, e);
        }
    }
    let mut changes = Change { text: original, needed: words, seen: Words::new(), positions: vec![] };
    changes.visit_file(&syn::parse_file(original).context("C address expansion")?);
    ensure!(changes.seen == *words, "ambiguous C address in macro expansion");
    changes.positions.sort_unstable();
    let mut expected = original.to_owned();
    for i in changes.positions.into_iter().rev() {
        ensure!(expected.get(i..i + 2) == Some("as"), "bad expanded cast position");
        expected.insert_str(i, "as *const () ");
    }
    ensure!(tokens(&expected)? == tokens(control)?, "C address control changes expanded code");
    Ok(())
}

struct File {
    control: String,
    translated: String,
}

fn conversion(input: &str, site: &Conversion, words: &mut Words) -> Result<(String, String)> {
    let mut expr = syn::parse_str::<syn::Expr>(input)?;
    while let syn::Expr::Paren(p) = expr {
        ensure!(p.attrs.is_empty(), "attribute on a C address");
        expr = *p.expr;
    }
    let syn::Expr::Cast(c) = expr else { bail!("missing C pointer cast") };
    let (value, target) = operand(&c, input).context("expected a named C pointer")?;
    ensure!(!input.contains(['\n', '\r']) && !input.contains("/*") && !input.contains("//"), "complex C pointer cast");
    let (reference, raw, tail) = if site.word {
        ensure!(
            site.target == "*const ()"
                && matches!(&*c.ty,syn::Type::Path(p) if p.qself.is_none()
            &&p.path.segments.iter().all(|s|s.arguments.is_empty())),
            "unexpected integer target"
        );
        *words.entry((value.to_string(), tokens(target)?)).or_default() += 1;
        (format!("{value} as *const () as {target}"), "*const ()", format!(" as {target}"))
    } else {
        ensure!(matches!(&*c.ty,syn::Type::Ptr(p) if p.const_token.is_some()), "unsupported raw C address type");
        (input[c.span().byte_range()].to_owned(), target, String::new())
    };
    let raw = format!("::core::mem::transmute::<_, {raw}>({value})");
    let expr = if site.enclosed {
        raw
    } else if site.word || site.chained {
        format!("(unsafe {{ {raw} }})")
    } else {
        format!("unsafe {{ {raw} }}")
    };
    let replace = |body: &str| {
        let mut s = input.to_owned();
        s.replace_range(c.span().byte_range(), body);
        s
    };
    let emitted = replace(&format!("{expr}{tail}"));
    syn::parse_str::<syn::Expr>(&emitted)?;
    Ok((replace(&reference), emitted))
}

#[derive(Default)]
struct Changes {
    files: BTreeMap<PathBuf, File>,
    events: Vec<Value>,
    words: Words,
}

fn prepare(src: &Path, sites: &Sites) -> Result<Changes> {
    let mut edits = Changes::default();
    for (path, entries) in sites {
        let mut control = fs::read_to_string(path)?;
        let mut translated = control.clone();
        let mut last = control.len();
        for (&(i, j), site) in entries.iter().rev() {
            ensure!(j <= last, "overlapping C address casts");
            let raw = control.get(i..j).context("invalid C pointer span")?;
            let (reference, output) = conversion(raw, site, &mut edits.words)?;
            edits.events.push(json!({"file":path.strip_prefix(src)?,"byte":i,"end":j,"owner":site.owner,
                "signature":site.signature,"pointer":site.target,"integer":site.word,"inside_unsafe":site.enclosed,
                "before":raw,"control":reference,"after":output}));
            control.replace_range(i..j, &reference);
            translated.replace_range(i..j, &output);
            last = i;
        }
        edits.files.insert(path.clone(), File { control, translated });
    }
    Ok(edits)
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Value> {
    let first = collect(src, records)?;
    let second = collect(src, &r.discover_mode(id, p, src, !p.test)?)?;
    ensure!(first.sites == second.sites, "C callback address declarations differ between configurations");
    let changes = prepare(src, &first.sites)?;
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    if !changes.words.is_empty() {
        let before = [r.expansion(id, p, src, false, false)?, r.expansion(id, p, src, true, false)?];
        for (path, file) in &changes.files {
            fs::write(path, &file.control)?;
        }
        for (test, expanded) in [false, true].into_iter().zip(before) {
            check_control(&expanded, &r.expansion(id, p, src, test, false)?, &changes.words)
                .with_context(|| format!("checking integer exposure (test={test})"))?;
        }
    }
    let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    for (path, file) in &changes.files {
        fs::write(path, &file.translated)?;
    }
    let mut allocations = vec![];
    let mut after = vec![];
    for (test, control) in [false, true].into_iter().zip(before) {
        r.check_lints(id, p, src, test)?;
        let selected = if test == p.test { &first } else { &second };
        let expected = selected.owners.iter().map(|((owner, ty), &n)| ((owner.as_str(), ty.as_str()), n)).collect();
        let current = r.qualified_mir(id, p, src, test)?;
        allocations.push(
            mir::compare(&control, &current, expected)
                .with_context(|| format!("checking C pointer MIR (test={test})"))?,
        );
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(json!({"rule":"C callback addresses","classification":"experimental","sites":changes.events,
        "tracked_references":tracked,"integer_addresses":changes.words.values().sum::<usize>(),
        "checked":["library","test"],"renumbered_allocations":allocations,
        "verification":"Checked integer exposure via a raw pointer in the full Rust expansion. Compared qualified Rust MIR at each resolved raw conversion.",
        "limit":"x86-64 Linux, fixed non-unwinding C pointers only. Code and data pointers share a representation. No unique address or reverse conversion guarantee."}))
}

pub(crate) fn indirect(records: &str) -> Result<Option<Value>> {
    let mut calls = vec![];
    for line in records.lines().filter_map(|l| l.strip_prefix("indirect_c_call\t")) {
        let (owner, ty) = line.split_once('\t').context("incomplete C callback use")?;
        calls.push(json!({"owner":owner,"type":ty}));
    }
    Ok((!calls.is_empty()).then(||json!({"rule":"indirect C function calls","classification":"foreign","calls":calls,
        "limit":"Uses Rattle's foreign linkage for callback invocations. A proved client requires an explicit contract for its foreign calls."})))
}
