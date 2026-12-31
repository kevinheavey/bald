//! Keep the receiver as a method call. In particular dst.write_copy_of_slice(
//! &source[..dst.len()]) relies on Rust's two-phase mutable borrow.
use super::*;
use std::collections::BTreeSet;

#[cfg(test)]
mod tests;

const ORIGINAL: &str = "write_copy_of_slice";
const METHOD: &str = "__rt_write_copy";
const TRAIT: &str = "__RtWriteCopy";
const IMPORT: &str = " use crate::__RtWriteCopy as _; ";
const HELPER: &str = r#"
pub(crate) trait __RtWriteCopy<T: ::core::marker::Copy> {
    fn __rt_write_copy(&mut self, src: &[T]) -> &mut [T];
}

impl<T: ::core::marker::Copy> __RtWriteCopy<T> for [::core::mem::MaybeUninit<T>] {
    #[inline(always)]
    fn __rt_write_copy(&mut self, src: &[T]) -> &mut [T] {
        // SAFETY: MaybeUninit<T> preserves layout. Every source element
        // already holds a valid T and the borrowed view is read only.
        let view = unsafe {
            ::core::slice::from_raw_parts(src.as_ptr().cast::<::core::mem::MaybeUninit<T>>(), src.len())
        };
        self.copy_from_slice(view);
        // SAFETY: the length-checked copy filled the entire destination.
        // Only this borrow of the original destination reaches the caller.
        unsafe { ::core::slice::from_raw_parts_mut(self.as_mut_ptr().cast::<T>(), self.len()) }
    }
}
"#;

type Calls = BTreeMap<(PathBuf, usize), String>;
fn sites(src: &Path, rows: &str, state: &str) -> Result<Calls> {
    let mut calls = Calls::new();
    for row in rows.lines().filter_map(|row| row.strip_prefix("write_copy\t")) {
        let mut f = row.splitn(3, '\t');
        ensure!(f.next() == Some(state), "unexpected write_copy_of_slice resolution");
        let loc = at(src, f.next().context("missing write_copy_of_slice position")?)?;
        let witness = f.next().context("missing write_copy_of_slice types")?;
        ensure!(calls.insert(loc, witness.into()).is_none(), "duplicate write_copy_of_slice call");
    }
    Ok(calls)
}

// Require rustc to select the actual core operations for the entire helper.
// A dependency aliased to core can provide constructors with any signature.
fn verify_helper(src: &Path, rows: &str) -> Result<()> {
    let root = src.join("lib.rs");
    let code = fs::read_to_string(&root)?;
    let base = code.strip_suffix(HELPER).context("changed slice writer")?.len();
    let mut required = BTreeMap::new();
    let mut offset = 0;
    for (text, name) in [
        ("::core::slice::from_raw_parts(", "from_raw_parts"),
        ("as_ptr()", "as_ptr"),
        ("cast::<", "cast"),
        ("len()", "len"),
        ("copy_from_slice(", "copy_from_slice"),
        ("::core::slice::from_raw_parts_mut(", "from_raw_parts_mut"),
        ("as_mut_ptr()", "as_mut_ptr"),
        ("cast::<", "cast"),
        ("len()", "len"),
    ] {
        offset += HELPER[offset..].find(text).context("unknown slice writer source")?;
        required.insert(base + offset, name);
        offset += text.len();
    }
    for row in rows.lines().filter_map(|row| row.strip_prefix("write_copy_helper\t")) {
        let (pos, name) = row.split_once('\t').context("invalid slice writer evidence")?;
        let (file, start) = at(src, pos)?;
        ensure!(file == root && required.remove(&start) == Some(name), "changed slice writer operation");
    }
    ensure!(required.is_empty(), "unresolved slice writer operations {required:?}");
    Ok(())
}

#[derive(Default)]
struct Methods {
    at: BTreeSet<usize>,
    modules: Vec<Range<usize>>,
}
impl<'a> Visit<'a> for Methods {
    fn visit_expr_method_call(&mut self, call: &'a syn::ExprMethodCall) {
        if call.method == ORIGINAL && call.args.len() == 1 && call.turbofish.is_none() {
            self.at.insert(call.method.span().byte_range().start);
        }
        syn::visit::visit_expr_method_call(self, call)
    }
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        if let Some((brace, _)) = &m.content {
            self.modules.push(brace.span.open().byte_range().end..brace.span.close().byte_range().start)
        }
        syn::visit::visit_item_mod(self, m)
    }
}

fn rewrite(src: &Path, calls: &Calls) -> Result<(Calls, Vec<Value>)> {
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        let code = fs::read_to_string(file)?;
        ensure!(!code.contains(TRAIT) && !code.contains(METHOD), "slice writer name collision");
    }
    let mut inputs = BTreeMap::<_, Vec<_>>::new();
    for ((file, n), types) in calls {
        inputs.entry(file).or_default().push((*n, types));
    }
    let mut expected = Calls::new();
    let mut records = vec![];
    let root = src.join("lib.rs");
    for (file, sites) in inputs {
        let mut input = fs::read_to_string(file)?;
        let mut methods = Methods::default();
        methods.visit_file(&syn::parse_file(&input)?);
        let mut imports = BTreeSet::new();
        for (pos, types) in sites {
            let range = pos..pos + ORIGINAL.len();
            ensure!(
                methods.at.contains(&pos) && input.get(range.clone()) == Some(ORIGINAL),
                "slice writer requires a direct method call outside a macro"
            );
            let end = methods.modules.iter().filter(|r| r.contains(&pos)).map(|r| r.end).min();
            if let Some(end) = end {
                imports.insert(end);
            } else if file != &root {
                imports.insert(input.len());
            }
            let start = pos + imports.range(..pos).count() * IMPORT.len();
            expected.insert((file.to_owned(), start), types.clone());
            input.replace_range(range, &format!("{METHOD:width$}", width = ORIGINAL.len()));
            records.push(json!({"file":file.strip_prefix(src)?,"byte":pos,
                "element":types.split('\t').next(),"after":start}));
        }
        for end in imports.into_iter().rev() {
            let prefix = if end == input.len() { "\n" } else { "" };
            input.insert_str(end, &format!("{prefix}{IMPORT}"));
        }
        syn::parse_file(&input)?;
        fs::write(file, input)?;
    }
    fs::write(&root, fs::read_to_string(&root)? + HELPER)?;
    Ok((expected, records))
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let original = sites(src, rows, "original")?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("slice writer needs library and test inputs")?;
    ensure!(
        !original.is_empty() && original == sites(src, &other, "original")?,
        "slice writer differs under cfg(test)"
    );
    let before = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let (expected, edits) = rewrite(src, &original)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let result = r.discover_mode(id, p, src, test)?;
        ensure!(sites(src, &result, "translated")? == expected, "slice writer receiver, argument or borrow changed");
        verify_helper(src, &result)?;
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &before[0], Some(&before[1]), &after)?;
    Ok(json!({"rule":"initialize slice by copy","classification":"experimental","sites":edits,
        "tracked_references":tracked,"helper_sha256":digest_bytes(HELPER.as_bytes()),
        "verification":"Checked core identity, receiver and argument adjustments, element and result types, and every operation of the private extension in both Rust builds.",
        "limit":"Direct write_copy_of_slice calls only. Length mismatch panics inside copy_from_slice. Rattle aborts on panic."}))
}
