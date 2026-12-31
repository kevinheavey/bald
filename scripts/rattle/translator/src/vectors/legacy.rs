//! Canonicalize legacy stdarch calls after rustc has identified the
//! synthetic const argument. Never infer the control from a function name.
use super::*;
use crate::test_scope::modules::{self, Sites};
use syn::{Expr, ExprCall, Lit, spanned::Spanned};

#[derive(Eq, PartialEq)]
pub(super) struct Call {
    name: String,
    end: usize,
    arity: usize,
    token: String,
}

pub(super) fn record(
    sites: &mut Sites<Call>,
    src: &Path,
    name: &str,
    start: &str,
    end: &str,
    arity: &str,
    token: &str,
) -> Result<()> {
    let (file, start) = crate::storage::at(src, start).context("legacy SIMD call needs a direct source location")?;
    let (other, end) = crate::storage::at(src, end)?;
    let arity: usize = arity.parse()?;
    ensure!(file == other && start < end && arity > 0, "invalid legacy SIMD call");
    let call = Call { name: name.into(), end, arity, token: token.into() };
    ensure!(sites.entry(file).or_default().insert(start, call).is_none(), "ambiguous legacy SIMD call");
    Ok(())
}

#[derive(Default)]
struct Calls<'a>(BTreeMap<(usize, usize), &'a ExprCall>);

impl<'ast> Visit<'ast> for Calls<'ast> {
    fn visit_expr_call(&mut self, call: &'ast ExprCall) {
        let span = call.span().byte_range();
        self.0.insert((span.start, span.end), call);
        syn::visit::visit_expr_call(self, call);
    }
}

impl Call {
    fn edits(&self, code: &str, call: &ExprCall) -> Result<[(Range<usize>, String); 2]> {
        let Expr::Path(path) = &*call.func else { bail!("expected a direct SIMD callee") };
        ensure!(
            path.qself.is_none()
                && path.path.segments.iter().all(|s| s.arguments.is_none())
                && path.attrs.is_empty()
                && call.attrs.is_empty()
                && call.args.len() == self.arity + 1,
            "unexpected legacy SIMD syntax"
        );
        let argument = &call.args[self.arity];
        match argument {
            Expr::Lit(lit) if let Lit::Int(value) = &lit.lit => {
                ensure!(
                    lit.attrs.is_empty()
                        && matches!(value.suffix(), "" | "i32")
                        && value.base10_parse::<u8>()?.to_string() == self.token,
                    "SIMD literal disagrees with rustc"
                );
            }
            Expr::Path(param)
                if param.attrs.is_empty() && param.qself.is_none() && param.path.is_ident(&self.token) => {}
            Expr::Path(named)
                if self.token.parse::<u8>().is_ok()
                    && named.attrs.is_empty()
                    && named.qself.is_none()
                    && named.path.segments.iter().all(|s| s.arguments.is_none()) => {}
            // A legacy const argument is still a const context. Retain
            // the entire call, then check both evaluations and MIR just
            // as for a literal. Never implement the caller's const fn here.
            Expr::Call(c)
                if self.token.parse::<u8>().is_ok()
                    && c.attrs.is_empty()
                    && matches!(&*c.func,Expr::Path(f) if f.attrs.is_empty() && f.qself.is_none()
                    && f.path.segments.iter().all(|s|s.arguments.is_none()))
                    && c.args
                        .iter()
                        .all(|x| matches!(x, Expr::Lit(l) if l.attrs.is_empty() && matches!(l.lit,Lit::Int(_)))) => {}
            _ => {
                bail!(
                    "legacy SIMD control must be an integer literal, checked const path or call, or resolved const parameter"
                )
            }
        }
        let pos = path.span().byte_range().end;
        let comma =
            call.args.pairs().nth(self.arity - 1).unwrap().punct().context("missing SIMD separator")?.span.byte_range();
        let end = call.paren_token.span.close().byte_range().start;
        let tail = code.get(comma.start..end).context("invalid legacy SIMD argument")?;
        ensure!(!tail.contains("//") && !tail.contains("/*"), "comment inside legacy SIMD control");
        let token = code.get(argument.span().byte_range()).context("invalid SIMD control span")?;
        // Keep the original name in a const expression even when a type
        // in the same scope has that name. rustc checks the evaluation
        // and the full MIR on both sides of the move.
        let token = if matches!(argument, Expr::Call(_) | Expr::Path(_)) && self.token.parse::<u8>().is_ok() {
            ensure!(!token.contains(['\r', '\n']), "multiline legacy SIMD const argument");
            format!("{{{token}}}")
        } else {
            token.to_owned()
        };
        // Keep calls nested in the value arguments independent. Preserve
        // every newline and let the location audit guard column observers.
        let spaces = tail.chars().filter(|c| matches!(c, '\r' | '\n')).collect();
        Ok([(pos..pos, format!("::<{token}>")), (comma.start..end, spaces)])
    }
}

pub(super) struct Plan {
    pub edits: Sites<Call>,
    pub separate: Vec<Value>,
    pub inputs: Option<modules::Files>,
}

pub(super) fn prepare(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    library: Sites<Call>,
    tests: Sites<Call>,
) -> Result<Plan> {
    let merged = modules::merge(src, id, p, r, library, tests, "legacy SIMD calls")?;
    if !merged.sites.is_empty() {
        crate::script::check_staged_locations(src, id, p, r)?;
    }
    Ok(Plan { edits: merged.sites, separate: merged.separate, inputs: merged.inputs })
}

impl Plan {
    pub fn rewrite(&self, src: &Path, available: &Intrinsics) -> Result<Vec<Value>> {
        let mut report = vec![];
        for (file, sites) in &self.edits {
            let mut code = fs::read_to_string(file)?;
            let syntax = syn::parse_file(&code)?;
            let mut calls = Calls::default();
            calls.visit_file(&syntax);
            let mut edits = vec![];
            for (&start, site) in sites {
                ensure!(available.limits.contains_key(&site.name), "unknown legacy SIMD operation {}", site.name);
                let call = calls.0.get(&(start, site.end)).context("legacy SIMD call must be a direct expression")?;
                edits.extend(site.edits(&code, call)?);
                report.push(json!({"file":file.strip_prefix(src)?, "byte":start, "function":site.name,
                    "control":site.token, "value_arguments":site.arity}));
            }
            edits.sort_by_key(|(range, _)| range.start);
            let mut previous = code.len();
            for (range, replacement) in edits.into_iter().rev() {
                ensure!(range.end <= previous, "overlapping SIMD control edits");
                previous = range.start;
                code.replace_range(range, &replacement);
            }
            fs::write(file, code)?;
        }
        Ok(report)
    }
}

// An explicit turbofish and a legacy immediate in the same body can
// exchange rustc's anonymous literal numbers. Allow only a permutation of
// otherwise unused names within the same parent. Preserve declaration
// order, values, types, calls, promoted bodies and every other byte.
fn literal(line: &str) -> Option<(&str, &str, u8)> {
    let text = line.strip_suffix('\n').unwrap_or(line);
    let (path, value) = text.strip_prefix("const ")?.split_once(": i32 = const ")?;
    let (parent, n) = path.rsplit_once("::{constant#")?;
    let n = n.strip_suffix('}')?.parse::<u32>().ok()?;
    let value = value.strip_suffix("_i32;")?.parse::<u8>().ok()?;
    if parent.is_empty() || text != format!("const {parent}::{{constant#{n}}}: i32 = const {value}_i32;") {
        return None;
    }
    Some((path, parent, value))
}

pub(super) fn compare(before: &str, after: &str) -> Result<usize> {
    ensure!(!before.is_empty() && before.ends_with('\n') == after.ends_with('\n'), "incomplete SIMD MIR");
    if before == after {
        return Ok(0);
    }
    let mut old = BTreeSet::new();
    let mut new = BTreeSet::new();
    let mut right = after.split_inclusive('\n');
    for (i, a) in before.split_inclusive('\n').enumerate() {
        let b = right.next().context("lost SIMD MIR statement")?;
        if a == b {
            continue;
        }
        let (Some((from, owner, x)), Some((to, parent, y))) = (literal(a), literal(b)) else {
            bail!("moving SIMD controls changed Rust MIR at line {}", i + 1);
        };
        ensure!(owner == parent && x == y && old.insert(from) && new.insert(to), "changed SIMD constant");
    }
    ensure!(right.next().is_none() && old == new, "changed SIMD constant inventory");
    for name in &old {
        ensure!(
            before.matches(name).count() == 1 && after.matches(name).count() == 1,
            "renumbered SIMD constant has other uses"
        );
    }
    Ok(old.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_unreferenced_literal_ordinals_can_move() -> Result<()> {
        let a = "const f::{constant#1}: i32 = const 13_i32;\nconst f::{constant#0}: i32 = const 3_i32;\n";
        let b = "const f::{constant#0}: i32 = const 13_i32;\nconst f::{constant#1}: i32 = const 3_i32;\n";
        assert_eq!(compare(a, b)?, 2);
        for bad in [
            b.replace("13_i32", "14_i32"),
            b.replace("f::", "g::"),
            b.replace("#1", "#0"),
            b.replace("#1", "#2"),
            b.replace("i32", "u32"),
            b.replace("13_i32", "300_i32"),
            b.replace('\n', ""),
            format!("{b}extra\n"),
        ] {
            assert!(compare(a, &bad).is_err(), "{bad}");
        }
        let use_site = "let _1 = const f::{constant#1};\n";
        assert!(compare(&format!("{a}{use_site}"), &format!("{b}{use_site}")).is_err());
        Ok(())
    }
}
