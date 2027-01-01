//! Put the already lowered reads behind the same checked operations
//! in the word loop and the scalar tail. Require a single private
//! native reader, a byte tail on the same interval and a direct
//! pointer difference. No recognition by crate, module or item name.
use super::*;
use syn::{BinOp, Expr, FnArg, ItemFn, Pat, Stmt, spanned::Spanned, visit::Visit};

pub(super) const BYTE: &str = "__bald_read_byte";

#[derive(Default)]
pub(super) struct Scan {
    pub reader: String,
    pub difference: BTreeSet<usize>,
    pub extra: Vec<Piece>,
    pub clauses: BTreeMap<String, String>,
    pub claims: Vec<String>,
    pub invariants: Vec<Invariant>,
}

#[derive(Clone)]
pub(super) struct Invariant {
    pub function: String,
    pub generic: bool,
    pub guard: String,
    pub cursor: String,
    pub bytes: String,
}

pub(super) fn plain(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

pub(super) fn parameter(arg: &FnArg) -> Option<String> {
    let FnArg::Typed(arg) = arg else { return None };
    let Pat::Ident(p) = &*arg.pat else { return None };
    let name = p.ident.to_string();
    (p.by_ref.is_none() && p.subpat.is_none() && plain(&name)).then_some(name)
}

fn cursors_first(f: &ItemFn, ops: &[&Step], count: usize) -> bool {
    let pointers = ops.iter().filter(|s| s.op == "pointer").map(|s| s.span.clone());
    let params = f.sig.inputs.iter().take(count).filter_map(|arg| match arg {
        FnArg::Typed(p) => Some(p.ty.span().byte_range()),
        FnArg::Receiver(_) => None,
    });
    f.sig.inputs.len() >= count && pointers.eq(params)
}

fn local(e: &Expr) -> Option<String> {
    let Expr::Path(p) = e else { return None };
    let name = p.path.get_ident()?.to_string();
    plain(&name).then_some(name)
}

// Keep the identity and all bounds of each original loop in the
// program. We only need its first tested local (Rattle's loop name)
// and the cursor to attach the upper bound that Rattle must establish.
#[derive(Default)]
struct Loops<'a>(Vec<&'a syn::ExprWhile>);
impl<'a> Visit<'a> for Loops<'a> {
    fn visit_expr_while(&mut self, e: &'a syn::ExprWhile) {
        self.0.push(e);
        syn::visit::visit_expr_while(self, e);
    }
    fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
    fn visit_item(&mut self, _: &'a syn::Item) {}
}

fn interval(bytes: &str) -> String {
    format!(" ensures {{ (i : _) → result ≡ Some i → i < length {bytes}.now }} ")
}

fn loop_parts(e: &syn::ExprWhile, words: bool) -> Option<(String, String)> {
    if !e.attrs.is_empty() || e.label.is_some() {
        return None;
    }
    let Expr::Binary(b) = e.cond.as_ref() else { return None };
    if !words && matches!(b.op, BinOp::Lt(_) | BinOp::Gt(_)) {
        return Some((local(&b.left)?, local(&b.left)?));
    }
    if words
        && matches!(b.op, BinOp::And(_))
        && let (Expr::Binary(check), Expr::Binary(bound)) = (&*b.left, &*b.right)
        && matches!(check.op, BinOp::Eq(_))
        && matches!(bound.op, BinOp::Ge(_) | BinOp::Le(_))
    {
        return Some((local(&check.left)?, local(&bound.left)?));
    }
    None
}

impl Scan {
    fn change(&mut self, span: Extent, text: String) {
        self.extra.push(Piece { span, text, outer: 0 });
    }

    // A defined difference of two addresses in the one selected
    // allocation equals the difference of its offsets. Keep the
    // exposure of the allocation even if this path has no align step.
    fn distance(&mut self, f: &ItemFn, ops: &[&Step], source: &str) -> Option<String> {
        let Some(Stmt::Expr(Expr::Binary(b), None)) = f.block.stmts.last() else { return None };
        let args = f.sig.inputs.iter().map(parameter).collect::<Option<Vec<_>>>()?;
        let [left, right] = args.as_slice() else { return None };
        if !matches!(b.op, BinOp::Sub(_)) || !self.difference.is_empty() || !cursors_first(f, ops, 2) {
            return None;
        }
        for (var, operand) in [(left, &b.left), (right, &b.right)] {
            let span = operand.span().byte_range();
            let cast = ops.iter().find(|s| s.op == "address" && s.span == span)?;
            let [path] = cast.args.as_slice() else { return None };
            if source.get(path.clone())? != var {
                return None;
            }
            self.difference.insert(span.start);
        }
        let at = b.span().byte_range().start;
        self.change(at..at, format!("let _ = {BYTES}.as_ptr() as ::core::primitive::usize;\n    "));
        Some(format!(" requires {{ {right} ≤ {left} }} ensures {{ result ≡ {left} - {right} }} "))
    }

    fn classify(&mut self, f: &ItemFn, tag: &Step, ops: &[&Step], source: &str) -> Option<()> {
        let name = f.sig.ident.to_string();
        if !plain(&name) {
            return None;
        }
        if name == self.reader {
            if f.attrs.iter().any(|a| a.path().is_ident("cold") || a.path().is_ident("inline")) {
                return None;
            }
            let at = f.sig.span().byte_range().start;
            self.change(at..at, "#[inline(always)]\n".into());
            return Some(());
        }
        let mut loops = Loops::default();
        loops.visit_block(&f.block);
        let words = ops.iter().copied().filter(|s| s.op == "word").collect::<Vec<_>>();
        let reads = ops.iter().filter(|s| s.op == "read").count();
        let minima = ops.iter().filter(|s| s.op == "minimum").count();
        let generic = !f.sig.generics.params.is_empty();
        let clause = if loops.0.is_empty() {
            if !words.is_empty() || reads != 0 || minima != 0 {
                return None;
            }
            if tag.op == "input" {
                interval(source.get(tag.args.first()?.clone())?)
            } else {
                self.distance(f, ops, source)?
            }
        } else {
            let [body] = loops.0.as_slice() else { return None };
            let entry = tag.op == "input";
            let (guard, cursor) = loop_parts(body, entry)?;
            let (bytes, requires) = if entry {
                if generic || words.is_empty() || reads != 0 || minima != 1 {
                    return None;
                }
                for step in words {
                    let binding = proof::binding(f, &step.span)?;
                    if !plain(&binding) {
                        return None;
                    }
                    self.claims.push(format!("{name}-{}-{binding}-requires", self.reader));
                }
                (source.get(tag.args.first()?.clone())?.to_owned(), String::new())
            } else {
                if !words.is_empty() || reads != 1 || minima != 0 {
                    return None;
                }
                let args = f.sig.inputs.iter().map(parameter).collect::<Option<Vec<_>>>()?;
                let [start, end, ptr, ..] = args.as_slice() else { return None };
                if ptr != &cursor || !cursors_first(f, ops, 3) {
                    return None;
                }
                self.claims.push(format!("{name}-{BYTE}-requires"));
                (BYTES.to_owned(), format!(" requires {{ {start} ≡ 0 × {end} ≡ length {BYTES}.now × {ptr} ≤ {end} }} "))
            };
            if !plain(&bytes) {
                return None;
            }
            let clause = requires + &interval(&bytes);
            self.invariants.push(Invariant { function: name.clone(), generic, guard, cursor, bytes });
            clause
        };
        self.clauses.insert(name, clause).is_none().then_some(())
    }
}

// Change only direct, type-checked minima. A private module import
// can disappear only when every use of it is accounted for, including
// identifiers in macro input.
fn minima(scan: &mut Scan, file: &syn::File, source: &str, steps: &[Step]) -> Option<()> {
    fn count(stream: proc_macro2::TokenStream) -> usize {
        stream
            .into_iter()
            .map(|t| match t {
                proc_macro2::TokenTree::Group(g) => count(g.stream()),
                proc_macro2::TokenTree::Ident(i) if i == "cmp" => 1,
                _ => 0,
            })
            .sum()
    }
    let mut uses = 0;
    for m in steps.iter().filter(|s| s.op == "minimum") {
        match source.get(m.span.clone())? {
            "cmp::min" => uses += 1,
            "core::cmp::min" | "::core::cmp::min" | "std::cmp::min" | "::std::cmp::min" => (),
            _ => return None,
        }
    }
    if uses > 0 {
        let item = file.items.iter().find(|i| {
            matches!(i,syn::Item::Use(u)
            if matches!(u.vis,syn::Visibility::Inherited) && u.attrs.is_empty()
            && matches!(&source[u.span().byte_range()],"use core::cmp;"|"use std::cmp;"))
        })?;
        if count(source.parse().ok()?) != uses + 1 {
            return None;
        }
        scan.change(item.span().byte_range(), String::new());
    }
    Some(())
}

pub(super) fn plan(source: &str, file: &syn::File, steps: &[Step]) -> Option<Scan> {
    let mut loads = steps.iter().filter(|s| s.op == "unaligned");
    let (Some(load), None) = (loads.next(), loads.next()) else { return None };
    if !steps.iter().any(|s| s.op == "minimum") || source.contains(BYTE) {
        return None;
    }
    let (reader, _, _) = proof::names(file, steps, load)?;
    let mut scan = Scan { reader, ..Scan::default() };
    minima(&mut scan, file, source, steps)?;
    let mut seen = 0;
    for tag in steps.iter().filter(|s| matches!(s.op.as_str(), "input" | "helper")) {
        let f = function(file, &tag.span).ok()?;
        let bounds = f.span().byte_range();
        let ops = steps.iter().filter(|s| bounds.start <= s.span.start && s.span.end <= bounds.end).collect::<Vec<_>>();
        seen += ops.iter().filter(|s| matches!(s.op.as_str(), "read" | "word" | "minimum")).count();
        scan.classify(f, tag, &ops, source)?;
    }
    if seen != steps.iter().filter(|s| matches!(s.op.as_str(), "read" | "word" | "minimum")).count()
        || scan.difference.len() != 2
        || !scan.invariants.iter().any(|v| v.bytes == BYTES)
        || !scan.invariants.iter().any(|v| v.bytes != BYTES)
    {
        return None;
    }

    // Lift the very same indexed u8 load. Its result and the two
    // sides of its calling contract are independently checked.
    scan.change(source.len()..source.len(),format!(
        "\n#[inline(always)]\nfn {BYTE}(octets: &[::core::primitive::u8], pos: ::core::primitive::usize) -> ::core::primitive::u8 {{ octets[pos] }}\n"
    ));
    scan.clauses.insert(
        BYTE.to_owned(),
        " requires { pos < length octets.now } ensures { get_elem? octets.now pos ≡ Some result } ".into(),
    );
    scan.claims.push(format!("{BYTE}-returns"));
    Some(scan)
}

// Rattle has a single invariants module. Preserve the decoder's
// bindings and imports when both analyses select code in one crate.
pub(super) fn publish(root: &Path, id: &str, loops: &[&Invariant]) -> Result<()> {
    const HEADER: &str =
        "from RattleGenerated.Prelude use ThisTarget\nmod invariants ⦃this_target : ThisTarget⦄ where\n";
    let file = root.join("Invariants.antt");
    let mut code = if file.try_exists()? { fs::read_to_string(&file)? } else { HEADER.to_owned() };
    ensure!(code.starts_with(HEADER), "unrecognized byte cursor invariants");
    let mut imports = String::new();
    if !code.contains("from Prim.Native.Nat use ◌≤◌") {
        imports.push_str("from Prim.Native.Nat use ◌≤◌\n");
    }
    if !code.contains("from native.List use length") {
        imports.push_str("from native.List use length\n");
    }
    for v in loops {
        let name = &v.function;
        ensure!(!code.contains(&format!("abbrev pub {name} ")), "conflicting byte cursor invariant");
        imports.push_str(&format!("from Rattle.{id}.crate.given use {name}-given\n"));
        let (ty, arg) = if v.generic { ("(generics : _) → ", " generics") } else { ("", "") };
        code.push_str(&format!("\nabbrev pub {name} {{𝓁}} : {ty}{name}-given {{𝓁, _}}{arg}\n{name}{arg} = record {{ loop-{} = λ s. s.{} ≤ length s.{}.now; }}\n",v.guard,v.cursor,v.bytes));
    }
    code.insert_str(HEADER.len(), &imports);
    fs::write(file, code)?;
    Ok(())
}
