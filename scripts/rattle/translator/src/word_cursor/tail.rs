//! A scalar suffix scanner reached from a wider scan. Keep every
//! operation in the wide loop, including the pointer increments and
//! their original alignment, and convert only at direct call sites.
//! The proof is about the suffix from that position, even when the
//! prefix is already known to be clear for reasons outside this rule.
use super::*;
use crate::{
    byte_machine::same,
    reports::{digest, digest_bytes},
};
use syn::{Expr, Item, ItemFn, Stmt, spanned::Spanned, visit::Visit};

pub(super) const TAG: &str = "byte_tail\t";
const MODULE: &str = "rattle_byte_tail";
const DATA: &str = "__bald_tail_data";
const LOAD: &str = "__bald_tail_byte";

pub(super) struct Tail {
    pub parent: PathBuf,
    replaced: String,
    file: PathBuf,
    rust: String,
    dialect: String,
    scope: String,
    helper: String,
    distance: String,
    cursor: String,
    bound: u16,
    calls: [usize; 2],
}

impl Tail {
    pub fn report(&self) -> Value {
        json!({"file":self.file,"helper":self.helper,"distance":self.distance,
            "first_at_least":self.bound, "release_calls":self.calls[0],"test_calls":self.calls[1],
            "rust_sha256":digest_bytes(self.rust.as_bytes()),"dialect_sha256":digest_bytes(self.dialect.as_bytes()),
            "obligation":"Bounded end or first matching byte in the suffix. The prefix and the wide scan are separate proof obligations."})
    }
    pub fn write(&self, src: &Path) -> Result<()> {
        let file = src.join(&self.file);
        let dir = file.parent().context("missing byte tail module")?;
        fs::create_dir_all(dir)?;
        ensure!(
            dir.canonicalize()?.starts_with(src.canonicalize()?)
                && !file.try_exists()?
                && !file.with_extension("rt").try_exists()?
                && !dir.join(MODULE).try_exists()?,
            "conflicting byte tail module"
        );
        fs::write(file, &self.rust)?;
        fs::write(&self.parent, &self.replaced)?;
        Ok(())
    }
}

// Anchor the edit to a direct source expression. A function reached
// through macro input may also be stringified, or discarded under cfg.
#[derive(Default)]
struct Sites(BTreeSet<(usize, usize)>);
impl<'a> Visit<'a> for Sites {
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if e.attrs.is_empty() {
            let pos = e.span().byte_range();
            self.0.insert((pos.start, pos.end));
        }
        syn::visit::visit_expr_call(self, e);
    }
    fn visit_item(&mut self, _: &'a Item) {}
    fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
}

fn parameters<const N: usize>(f: &ItemFn) -> Option<[String; N]> {
    if !matches!(f.vis, syn::Visibility::Inherited)
        || !f.sig.generics.params.is_empty()
        || f.sig.generics.where_clause.is_some()
        || !windows::plain(&f.sig.ident.to_string())
    {
        return None;
    }
    f.sig.inputs.iter().map(windows::parameter).collect::<Option<Vec<_>>>()?.try_into().ok()
}

fn selected<'a>(ast: &'a syn::File, at: &Extent) -> Option<&'a ItemFn> {
    ast.items.iter().find_map(|item| match item {
        Item::Fn(f) if f.sig.ident.span().byte_range() == *at => Some(f),
        _ => None,
    })
}

fn replace(text: &str, base: usize, mut edits: Vec<(Extent, String)>) -> Result<String> {
    let mut copy = text.to_string();
    let mut end = base + text.len();
    edits.sort_by_key(|(e, _)| Reverse(e.start));
    for (span, with) in edits {
        ensure!(span.start >= base && span.start <= span.end && span.end <= end, "overlapping scalar tail edits");
        copy.replace_range(span.start - base..span.end - base, &with);
        end = span.start;
    }
    Ok(copy)
}

struct Names {
    start: String,
    end: String,
    cursor: String,
    helper: String,
    difference: String,
    left: String,
    right: String,
    bound: u16,
    read: Extent,
    advance: Extent,
}

fn recognize(source: &str, scan: &ItemFn, sub: &ItemFn) -> Result<Option<Names>> {
    let Some([start, end, cursor]) = parameters(scan) else { return Ok(None) };
    let Some([left, right]) = parameters(sub) else { return Ok(None) };
    let helper = scan.sig.ident.to_string();
    let difference = sub.sig.ident.to_string();
    let [_, _, Stmt::Expr(Expr::While(w), None), _] = scan.block.stmts.as_slice() else { return Ok(None) };
    let [Stmt::Expr(Expr::If(branch), None), Stmt::Expr(Expr::Assign(a), Some(_))] = w.body.stmts.as_slice() else {
        return Ok(None);
    };
    let Expr::Binary(predicate) = branch.cond.as_ref() else { return Ok(None) };
    let Expr::Lit(k) = predicate.right.as_ref() else { return Ok(None) };
    let syn::Lit::Int(literal) = &k.lit else { return Ok(None) };
    let Ok(last) = literal.base10_parse::<u8>() else { return Ok(None) };
    let sig = |f: &ItemFn, head: &str| -> Result<bool> {
        let t = &source[f.sig.span().byte_range()];
        Ok(same(t, &format!("{head}) -> usize"))? || same(t, &format!("{head},) -> usize"))?)
    };
    if !literal.suffix().is_empty()
        || !sig(scan, &format!("unsafe fn {helper}({start}: *const u8, {end}: *const u8, mut {cursor}: *const u8"))?
        || !sig(sub, &format!("fn {difference}({left}: *const u8, {right}: *const u8"))?
        || !same(
            &source[sub.block.span().byte_range()],
            &format!(
                "{{
            debug_assert!({left} >= {right});
            ({left} as usize) - ({right} as usize)
        }}"
            ),
        )?
        || !same(
            &source[scan.block.span().byte_range()],
            &format!(
                "{{
            debug_assert!({start} <= {cursor});
            debug_assert!({cursor} <= {end});
            while {cursor} < {end} {{
                if *{cursor} > {last} {{return {difference}({cursor},{start});}}
                {cursor} = {cursor}.offset(1);
            }}
            {difference}({end},{start})
        }}"
            ),
        )?
    {
        return Ok(None);
    }
    Ok(Some(Names {
        start,
        end,
        cursor,
        helper,
        difference,
        left,
        right,
        bound: u16::from(last) + 1,
        read: predicate.left.span().byte_range(),
        advance: a.right.span().byte_range(),
    }))
}

// Produce the Rust check and proof versions from the same source
// ranges. Do not manufacture the loop, exit branches or comparisons.
fn child(src: &str, scan: &ItemFn, sub: &ItemFn, n: &Names, ghost: bool) -> Result<String> {
    let Names { start, end, cursor, left, right, bound, .. } = n;
    let (mut pre, mut run, mut distance, mut load) = (String::new(), String::new(), String::new(), String::new());
    if ghost {
        pre = "#![dialect(Rust)]\nghost { from Prim.Native.Nat use ℕ };\nghost { from native.List use get_elem? };\n"
            .into();
        run = format!(
            r#"ensures {{
    (result ≤ length {DATA}.now)
    × ({cursor} ≤ length {DATA}.now → {cursor} ≤ result)
    × ((i b : ℕ) → {cursor} ≤ i → i < result → get_elem? {DATA}.now i ≡ Some b → b < {bound})
    × ((b : ℕ) → get_elem? {DATA}.now result ≡ Some b → ({cursor} ≤ result) × ({bound} ≤ b))
}}
"#
        );
        distance = format!("requires {{ {right} ≤ {left} }} ensures {{ result ≡ {left} - {right} }} ");
        load = "requires { pos < length octets.now } ensures { get_elem? octets.now pos ≡ Some result } ".into();
    }
    let inputs =
        |f: &ItemFn| f.sig.paren_token.span.open().byte_range().end..f.sig.paren_token.span.close().byte_range().start;
    let body = scan.block.brace_token.span.open().byte_range();
    let vis = scan.sig.span().byte_range().start;
    let tail = scan.span().byte_range();
    let projected = replace(
        &src[tail.clone()],
        tail.start,
        vec![
            (vis..vis, "pub(super) ".to_owned()),
            (inputs(scan), format!("{DATA}: &[u8], mut {cursor}: usize")),
            (body.start..body.start, run),
            (body.end..body.end, format!("\n    let {start} = 0usize;\n    let {end} = {DATA}.len();")),
            (n.read.clone(), format!("{LOAD}({DATA}, {cursor})")),
            (n.advance.clone(), format!("::core::primitive::usize::wrapping_add({cursor}, 1)")),
        ],
    )?;
    let d = sub.span().byte_range();
    let open = sub.block.brace_token.span.open().byte_range().start;
    let sub = replace(
        &src[d.clone()],
        d.start,
        vec![(inputs(sub), format!("{left}: usize, {right}: usize")), (open..open, distance)],
    )?;
    Ok(format!(
        "{pre}{projected}\n{sub}\n#[inline(always)]\nfn {LOAD}(octets: &[u8], pos:usize) -> u8\n{load}{{ octets[pos] }}\n"
    ))
}

fn project(src: &Path, file: &Path, normal: &[Step], test: &[Step], rows: &str) -> Result<Option<Tail>> {
    let source = fs::read_to_string(file)?;
    if [MODULE, DATA, LOAD].iter().any(|s| source.contains(s)) {
        return Ok(None);
    }
    let ast = syn::parse_file(&source)?;
    let mut helpers = normal.iter().filter(|s| s.op == "helper");
    let (Some(h), None) = (helpers.next(), helpers.next()) else { return Ok(None) };
    let [d] = h.args.as_slice() else { bail!("missing scalar difference") };
    let scan = function(&ast, &h.span)?;
    let sub = function(&ast, d)?;
    let Some(n) = recognize(&source, scan, sub)? else { return Ok(None) };
    let scope = h.scope.trim_start_matches("::").replace("::", "/");
    let dir = Path::new(&scope);
    let parent = file.strip_prefix(src)?;
    if (!scope.is_empty() && !scope.split('/').all(windows::plain))
        || !(parent == dir.join("mod.rs")
            || (!scope.is_empty() && parent == dir.with_extension("rs"))
            || (scope.is_empty() && parent == Path::new("lib.rs")))
    {
        return Ok(None);
    }
    ensure!(normal.len() > 1 && normal.iter().all(|s| test.contains(s)), "different scalar tail under cfg(test)");
    let mut edits = vec![];
    for site in test {
        if site == h {
            continue;
        }
        let ("site", [caller, input, a, b, c]) = (site.op.as_str(), site.args.as_slice()) else {
            bail!("invalid scalar tail call")
        };
        let f = selected(&ast, caller).context("missing suffix caller")?;
        if !normal.contains(site) {
            // A test-only caller is allowed. Never combine different
            // bindings from two versions of a single caller.
            let def = format!("def\t{}:{}", file.display(), caller.start);
            ensure!(
                f.attrs.iter().any(|a| a.path().is_ident("cfg")) && !rows.lines().any(|l| l == def),
                "different scalar tail caller under cfg(test)"
            );
        }
        let mut sites = Sites::default();
        sites.visit_block(&f.block);
        let span = site.span.clone();
        let (data, start, end, cursor) =
            (&source[input.clone()], &source[a.clone()], &source[b.clone()], &source[c.clone()]);
        if !sites.0.contains(&(span.start, span.end))
            || ![data, start, end, cursor].into_iter().all(windows::plain)
            || !same(&source[span.clone()], &format!("{}({start},{end},{cursor})", n.helper))?
        {
            return Ok(None);
        }
        let offset = format!(
            "::core::primitive::usize::wrapping_sub({cursor} as ::core::primitive::usize, {start} as ::core::primitive::usize)"
        );
        edits.push((span, format!("{}({data}, {offset})", n.helper)));
    }
    let area = scan.span().byte_range();
    let blank = "\n".repeat(source[area.clone()].matches('\n').count().saturating_sub(1));
    edits.push((area, format!("mod {MODULE};\nuse self::{MODULE}::{};{blank}", n.helper)));
    let replaced = replace(&source, 0, edits)?;
    let rust = child(&source, scan, sub, &n, false)?;
    let dialect = child(&source, scan, sub, &n, true)?;
    syn::parse_file(&rust)?;
    syn::parse_file(&replaced)?;
    Ok(Some(Tail {
        parent: file.into(),
        replaced,
        file: dir.join(format!("{MODULE}.rs")),
        rust,
        dialect,
        scope: dir.join(MODULE).to_string_lossy().replace('/', "-"),
        helper: n.helper,
        distance: n.difference,
        cursor: n.cursor,
        bound: n.bound,
        calls: [normal.len() - 1, test.len() - 1],
    }))
}

pub(super) fn prepare(src: &Path, normal: &str, test: &str, words: &Records) -> Result<Vec<Tail>> {
    let mut tails = vec![];
    let other = observations(src, test, TAG)?;
    for (path, steps) in observations(src, normal, TAG)? {
        ensure!(!words.contains_key(&path), "overlapping word and scalar scanner families");
        let tests = other.get(&path).context("missing scalar tail under cfg(test)")?;
        if let Some(item) = project(src, &path, &steps, tests, normal)? {
            tails.push(item);
        }
    }
    Ok(tails)
}

pub(super) fn publish(items: &[Tail], src: &Path, id: &str) -> Result<()> {
    if items.is_empty() {
        return Ok(());
    }
    let proof = src.parent().context("missing scalar tail stage")?.join("proofs");
    fs::create_dir_all(&proof)?;
    let tactics = proof.join("ByteTails.antt");
    ensure!(!tactics.try_exists()?, "conflicting byte tail proof");
    let mut answers = "from RattleGenerated.Prelude use ThisTarget\nmod ByteTails ⦃this_target : ThisTarget⦄ where\n\
                     from Rattle.core.specs.Lemmas.Auto use auto\nfrom native.List use get_elem?-eq-none\n"
        .to_owned();
    const HEADER: &str =
        "from RattleGenerated.Prelude use ThisTarget\nmod invariants ⦃this_target : ThisTarget⦄ where\n";
    let path = proof.join("Invariants.antt");
    let mut inv = if path.try_exists()? { fs::read_to_string(&path)? } else { HEADER.to_owned() };
    ensure!(inv.starts_with(HEADER), "unrecognized byte tail invariants");
    let mut imports = String::new();
    for (module, item) in [
        ("Prim.Native.Nat", "ℕ"),
        ("Prim.Native.Nat", "◌≤◌"),
        ("Prim.Native.Nat", "◌<◌"),
        ("native.List", "get_elem?"),
        ("std.Option", "some"),
        ("std.Path", "◌≡◌"),
    ] {
        let prefix = format!("from {module} use ");
        if !inv.lines().filter_map(|l| l.strip_prefix(&prefix)).any(|s| s.split(", ").any(|v| v == item)) {
            imports.push_str(&format!("{prefix}{item}\n"));
        }
    }
    let mut rules = String::new();
    for t in items {
        let file = src.join(&t.file);
        ensure!(
            digest(&file)? == digest_bytes(t.rust.as_bytes()) && !file.with_extension("rt").try_exists()?,
            "stale scalar tail proof input"
        );
        let name = format!("{}-{}", t.scope, t.helper);
        ensure!(!inv.contains(&format!("abbrev pub {name} ")), "conflicting scalar tail invariant");
        let cur = &t.cursor;
        let bound = t.bound;
        imports.push_str(&format!("from Rattle.{id}.crate.given use {name}-given\n"));
        inv.push_str(&format!(r#"
abbrev pub {name} {{𝓁}} : {name}-given {{𝓁, _}}
{name} = record {{
    loop-{cur} = λ s. (s.args.{cur} ≤ s.{cur}) × ((i b : ℕ) → s.args.{cur} ≤ i → i < s.{cur} → get_elem? s.{DATA}.now i ≡ some b → b < {bound});
}}
"#));
        rules.push_str(&format!("pub ruleset {name}-default_tactic = (auto, get_elem?-eq-none)\n"));
        for simple in [&*t.distance, LOAD] {
            answers.push_str(&format!(
                "pub from Rattle.core.specs.Lemmas.Auto use auto as {}-{simple}-default_tactic\n",
                t.scope
            ));
        }
    }
    inv.insert_str(HEADER.len(), &imports);
    answers.push_str(&rules);
    fs::write(path, inv)?;
    fs::write(tactics, answers)?;
    for t in items {
        let file = src.join(&t.file);
        fs::write(file.with_extension("rt"), &t.dialect)?;
        fs::remove_file(file)?;
    }
    Ok(())
}
