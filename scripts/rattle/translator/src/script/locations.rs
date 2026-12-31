//! Keep source-dependent behavior explicit when changing Rust code.
use super::{BTreeMap, BTreeSet, Package, Path, Range, Result, bail, ensure, fs};
use syn::spanned::Spanned;

pub(super) fn location_dependent(stream: proc_macro2::TokenStream, generated: bool) -> bool {
    use proc_macro2::TokenTree as T;
    use syn::ext::IdentExt;
    let mut tokens = stream.into_iter().peekable();
    while let Some(token) = tokens.next() {
        match &token {
            T::Group(g) if location_dependent(g.stream(), generated) => return true,
            T::Ident(n) => {
                let name = n.unraw().to_string();
                if matches!(name.as_str(), "track_caller" | "caller") {
                    return true;
                }
                let sensitive = matches!(name.as_str(), "file" | "line" | "column" | "include")
                    || generated && matches!(name.as_str(), "include_bytes" | "include_str");
                if sensitive
                    && (matches!(tokens.peek(),Some(T::Punct(p)) if p.as_char()=='!')
                        || matches!(tokens.peek(),Some(T::Ident(i)) if i=="as"))
                {
                    return true;
                }
            }
            T::Literal(v)
                if generated && syn::parse_str::<syn::LitStr>(&v.to_string()).is_ok_and(|s| s.value() == "OUT_DIR") =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

// "file as" can import a macro or cast an integer. The first punctuation
// of "column !=" also resembles a macro. Only exempt operands of parsed
// expressions. Never interpret macro input here.
fn source_dependent(text: &str, path: &Path) -> Result<bool> {
    use syn::{BinOp, Expr, ExprBinary, ExprCast, Member, ext::IdentExt, visit::Visit};
    let parse = |s: &str| s.parse().map_err(|_| anyhow::anyhow!("invalid source {}", path.display()));
    if !location_dependent(parse(text)?, false) {
        return Ok(false);
    }
    if !text.contains("as") && !text.contains("!=") {
        return Ok(true);
    }
    struct Operands(Vec<Range<usize>>);
    impl Operands {
        fn record(&mut self, expr: &Expr) {
            let ident = match expr {
                Expr::Path(p) => p.path.segments.last().map(|s| &s.ident),
                Expr::Field(f) if let Member::Named(id) = &f.member => Some(id),
                _ => None,
            };
            if let Some(id) = ident
                && matches!(id.unraw().to_string().as_str(), "file" | "line" | "column" | "include")
            {
                self.0.push(id.span().byte_range());
            }
        }
    }
    impl<'ast> Visit<'ast> for Operands {
        fn visit_expr_binary(&mut self, expr: &'ast ExprBinary) {
            if matches!(expr.op, BinOp::Ne(_)) {
                self.record(&expr.left);
            }
            syn::visit::visit_expr_binary(self, expr);
        }
        fn visit_expr_cast(&mut self, c: &'ast ExprCast) {
            self.record(&c.expr);
            syn::visit::visit_expr_cast(self, c);
        }
    }
    let Ok(file) = syn::parse_file(text) else { return Ok(true) };
    let mut operands = Operands(vec![]);
    operands.visit_file(&file);
    if operands.0.is_empty() {
        return Ok(true);
    }
    let mut scrubbed = text.to_string();
    for range in operands.0 {
        let token = scrubbed.get_mut(range).ok_or_else(|| anyhow::anyhow!("invalid cast range"))?;
        let offset = if token.starts_with("r#") { 2 } else { 0 };
        token[offset..].make_ascii_uppercase();
    }
    Ok(location_dependent(parse(&scrubbed)?, false))
}

fn mask(text: &mut str, path: &Path, locals: &BTreeSet<String>) -> Result<()> {
    let prefix = format!("{}:", path.display());
    for site in locals {
        if let Some(pos) = site.strip_prefix(&prefix) {
            let start: usize = pos.parse()?;
            let Some(tail) = text.get(start..) else { bail!("invalid caller span") };
            let width = if tail.starts_with("r#caller") { 8 } else { 6 };
            ensure!(matches!(tail.get(..width), Some("caller" | "r#caller")), "caller binding changed");
            text[start + width - 6..start + width].make_ascii_uppercase();
        }
    }
    Ok(())
}

fn observations<'a>(output: &'a str, locals: &mut BTreeSet<String>) -> Result<Vec<&'a str>> {
    let mut calls = vec![];
    ensure!(output.lines().any(|l| l == "locations-complete"), "missing location inventory");
    for line in output.lines() {
        ensure!(!line.starts_with("caller_function\t"), "location-dependent caller function");
        if let Some(site) = line.strip_prefix("caller_local\t") {
            locals.insert(site.to_owned());
        }
        if line.starts_with("tracked_reference\t") {
            calls.push(line);
        }
    }
    calls.sort_unstable();
    Ok(calls)
}

pub(crate) fn check_forward_locations(
    original: &Path,
    src: &Path,
    library: &str,
    tests: Option<&str>,
    after: &[String],
) -> Result<usize> {
    let (count, locals) = check_calls(library, tests, after)?;
    declarations(original, src, &locals, tests.is_some(), None, false, None)?;
    Ok(count)
}

// Forwarding collects both the resolved calls and the concrete instantiations.
// An unchanged module may be skipped only when neither configuration opened
// it during any of the compiler runs, including test discovery. A missing
// dev dependency leaves the old, strict scan in force for every source.
pub(crate) fn check_dispatch_locations(
    original: &Path,
    src: &Path,
    before: &[String],
    after: &[String],
    discovery: Option<(&str, Option<&str>)>,
    rows: Option<&crate::slice_output::Verified>,
) -> Result<(usize, Vec<String>)> {
    ensure!(matches!(before.len(), 1 | 2), "incomplete dispatch inputs");
    let tests = before.get(1).map(String::as_str);
    let (count, locals) = check_calls(&before[0], tests, after)?;
    if let Some((lib, test)) = discovery {
        ensure!(check_calls(lib, test, after)?.0 == count, "changed discovery references");
    }
    let active = if tests.is_some() {
        let mut files = checked_files(src, before, after)?;
        if let Some((lib, test)) = discovery {
            files.extend(checked_files(
                src,
                &[lib, test.ok_or_else(|| anyhow::anyhow!("missing test inputs"))?],
                after,
            )?);
        }
        Some(files)
    } else {
        None
    };
    let unread = declarations(original, src, &locals, tests.is_some(), rows, false, active.as_ref())?;
    Ok((count, unread))
}

fn check_calls(library: &str, tests: Option<&str>, after: &[String]) -> Result<(usize, BTreeSet<String>)> {
    let mut locals = BTreeSet::new();
    let mut count = 0;
    ensure!(after.len() == 1 + usize::from(tests.is_some()), "incomplete forwarding location evidence");
    for (before, now) in std::iter::once(library).chain(tests).zip(after) {
        let old = observations(before, &mut BTreeSet::new())?;
        let new = observations(now, &mut locals)?;
        if old != new {
            let i = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
            bail!(
                "moved or changed a local #[track_caller] reference. Before {:?}, after {:?}",
                old.get(i),
                new.get(i)
            );
        }
        count += new.len();
    }
    Ok((count, locals))
}

// Both compiler invocations use the same input-tracking file loader,
// including binary includes and successful module lookups. An unchanged
// file must be absent in both modes before we can skip its token scan.
pub(crate) fn check_read_locations(
    original: &Path,
    src: &Path,
    before: &[String; 2],
    after: &[String],
) -> Result<(usize, Vec<String>)> {
    let (count, locals) = check_calls(&before[0], Some(&before[1]), after)?;
    let active = checked_files(src, before, after)?;
    let skipped = declarations(original, src, &locals, true, None, false, Some(&active))?;
    Ok((count, skipped))
}

fn checked_files(src: &Path, before: &[impl AsRef<str>], after: &[String]) -> Result<BTreeSet<String>> {
    ensure!(before.len() == 2 && after.len() == 2, "incomplete tracked compiler inputs");
    let root = format!("{:?}", src.join("lib.rs").canonicalize()?);
    let files = |text: &str| -> Result<BTreeSet<String>> {
        let inputs = text.lines().filter_map(|s| s.strip_prefix("input\t").map(str::to_owned)).collect::<BTreeSet<_>>();
        ensure!(
            inputs.contains(&root) && text.lines().filter(|s| *s == "inputs-complete").count() == 1,
            "missing tracked compiler inputs"
        );
        Ok(inputs)
    };
    let mut active = BTreeSet::new();
    for (old, new) in before.iter().zip(after) {
        let used = files(old.as_ref())?;
        ensure!(used == files(new)?, "compiler inputs changed during location check");
        active.extend(used);
    }
    Ok(active)
}

/// Relocating a literal include can change the column of the next
/// expression. Compare the compiler's actual calls and references,
/// stripping only the package directory from each position.
pub(crate) fn check_input_locations(
    src: &Path,
    id: &str,
    p: &Package,
    r: &crate::resolve::Resolver<'_>,
) -> Result<usize> {
    let original = p.src.canonicalize()?;
    let mut library = vec![];
    let mut staged = vec![];
    for test in [false, true] {
        library.push(r.forward(id, p, &original, test)?);
        staged.push(r.forward(id, p, src, test)?);
    }
    check_projected_locations(&original, src, &library, &staged)
}

// Compare separate roots only where the resolver actually analyzed the
// original and the snapshot under their respective absolute paths.
pub(crate) fn check_projected_locations(
    original: &Path,
    src: &Path,
    library: &[String],
    staged: &[String],
) -> Result<usize> {
    fn relative(calls: Vec<&str>, base: &Path) -> Result<Vec<String>> {
        let root = format!("{}/", base.display());
        calls
            .into_iter()
            .map(|line| {
                let mut fields = line.split('\t').collect::<Vec<_>>();
                ensure!(matches!(fields.len(), 6 | 7), "unexpected tracked call evidence");
                for field in &mut fields[4..6] {
                    *field =
                        field.strip_prefix(&root).ok_or_else(|| anyhow::anyhow!("tracked call outside source tree"))?;
                    ensure!(
                        !field.is_empty()
                            && Path::new(field).components().all(|c| matches!(c, std::path::Component::Normal(_))),
                        "invalid tracked source path"
                    );
                }
                Ok(fields.join("\t"))
            })
            .collect()
    }
    ensure!(library.len() == 2 && staged.len() == 2, "incomplete projected location evidence");
    let mut locals = BTreeSet::new();
    let mut count = 0;
    for ((old, now), test) in library.iter().zip(staged).zip([false, true]) {
        let before = relative(observations(old, &mut BTreeSet::new())?, original)?;
        let after = relative(observations(now, &mut locals)?, src)?;
        ensure!(before == after, "relocating an input moved a #[track_caller] reference in test={test}");
        count += after.len();
    }
    declarations(original, src, &locals, true, None, true, None)?;
    Ok(count)
}

// An attribute in an unchanged module does not by itself make an
// unrelated change to another file location-dependent. Require unchanged
// declarations. If the dev graph is missing, conservatively reject even
// same-name tokens in edited files, including macro arguments.
fn declarations(
    original: &Path,
    src: &Path,
    locals: &BTreeSet<String>,
    both: bool,
    rows: Option<&crate::slice_output::Verified>,
    check_positions: bool,
    active: Option<&BTreeSet<String>>,
) -> Result<Vec<String>> {
    use proc_macro2::{TokenStream, TokenTree};
    use syn::{ext::IdentExt, visit::Visit};
    fn count(ts: TokenStream, names: &mut BTreeMap<String, usize>) {
        for token in ts {
            match token {
                TokenTree::Group(g) => count(g.stream(), names),
                TokenTree::Ident(n) => *names.entry(n.unraw().to_string()).or_default() += 1,
                _ => (),
            }
        }
    }
    #[derive(Default)]
    struct Tracked(Vec<(String, Range<usize>, Range<usize>)>);
    impl Tracked {
        fn record(&mut self, item: &impl Spanned, attrs: &[syn::Attribute], sig: &syn::Signature) {
            for attr in attrs {
                let span = if attr.path().is_ident("track_caller") {
                    attr.span()
                } else if attr.path().is_ident("cfg_attr")
                    && let Ok(args) =
                        attr.parse_args_with(syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
                    && args.len() == 2
                    && let syn::Meta::Path(flag) = &args[1]
                    && flag.is_ident("track_caller")
                {
                    // Leave the condition visible to the token scan.
                    // Rustc determines which configurations observe it.
                    flag.span()
                } else {
                    continue;
                };
                self.0.push((sig.ident.unraw().to_string(), item.span().byte_range(), span.byte_range()));
            }
        }
    }
    impl<'a> Visit<'a> for Tracked {
        fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
            self.record(f, &f.attrs, &f.sig);
            syn::visit::visit_impl_item_fn(self, f)
        }
        fn visit_trait_item_fn(&mut self, f: &'a syn::TraitItemFn) {
            self.record(f, &f.attrs, &f.sig);
            syn::visit::visit_trait_item_fn(self, f)
        }
        fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
            self.record(f, &f.attrs, &f.sig);
            syn::visit::visit_item_fn(self, f)
        }
    }
    let mut paths = vec![];
    crate::specialize::files(src, &mut paths)?;
    let mut skipped = vec![];
    let mut allowed = BTreeMap::new();
    let mut counts = BTreeMap::new();
    for path in paths {
        let mut text = fs::read_to_string(&path)?;
        let old = fs::read_to_string(original.join(path.strip_prefix(src)?))?;
        if let Some(files) = active
            && text == old
            && !files.contains(&format!("{:?}", path.canonicalize()?))
        {
            skipped.push(path.strip_prefix(src)?.to_string_lossy().into_owned());
            continue;
        }
        let parse = |s: &str| s.parse().map_err(|_| anyhow::anyhow!("invalid source {}", path.display()));
        // Appending a separate generated module leaves all the
        // original call locations intact. Check just its new tokens.
        let suffix = text.strip_prefix(&old);
        let changed = suffix.is_none();
        count(parse(suffix.unwrap_or(&text))?, &mut counts);
        mask(&mut text, &path, locals)?;
        if let Some(verified) = rows {
            verified.mask_declarations(&path, &mut text)?;
        }
        if old.contains("track_caller") {
            let mut tracked = Tracked::default();
            tracked.visit_file(&syn::parse_file(&old)?);
            let mut remove = vec![];
            for (name, range, attr) in tracked.0 {
                let start = if changed {
                    let mut find = text.match_indices(&old[range.clone()]);
                    let Some((at, _)) = find.next() else { bail!("changed tracked method {name}") };
                    ensure!(find.next().is_none(), "ambiguous tracked declaration");
                    at
                } else {
                    range.start
                };
                if check_positions && changed {
                    let position = |prefix: &str| {
                        (
                            prefix.bytes().filter(|&b| b == b'\n').count(),
                            prefix.rsplit('\n').next().unwrap().chars().count(),
                        )
                    };
                    ensure!(
                        position(&old[..range.start]) == position(&text[..start]),
                        "location-dependent source moved the declaration of {name}"
                    );
                }
                remove.push(start + (attr.start - range.start)..start + (attr.end - range.start));
                *allowed.entry(name).or_insert(0usize) += usize::from(changed);
            }
            remove.sort_by_key(|r| r.start);
            for range in remove.into_iter().rev() {
                text.replace_range(range, "");
            }
        }
        ensure!(
            !source_dependent(&text, &path)?,
            "location-dependent source or unresolved include in {}",
            path.display()
        );
    }
    for (name, defs) in allowed {
        ensure!(
            both || counts.get(&name).copied().unwrap_or_default() == defs,
            "possible call to location-dependent method {name}"
        );
    }
    skipped.sort();
    Ok(skipped)
}
pub fn check_locations(src: &Path) -> Result<()> {
    check_sources(src, None)
}

// A variable called "caller" has no connection to Location::caller.
// Mask just the identifier spans proven to be local bindings or uses by
// rustc. Every other token is still subject to the original location check.
pub fn check_staged_locations(src: &Path, id: &str, p: &Package, r: &crate::resolve::Resolver<'_>) -> Result<()> {
    check_sources(src, Some((id, p, r)))
}

fn check_sources(src: &Path, staged: Option<(&str, &Package, &crate::resolve::Resolver<'_>)>) -> Result<()> {
    let mut paths = vec![];
    crate::specialize::files(src, &mut paths)?;
    paths.sort();
    let mut locals = None;
    for path in paths {
        let mut text = fs::read_to_string(&path)?;
        if crate::slice_output::element_traits(src, &path, &text) {
            continue;
        }
        if let Some((id, p, r)) = staged
            && text.contains("caller")
            && location_dependent(
                text.parse().map_err(|_| anyhow::anyhow!("invalid source {}", path.display()))?,
                false,
            )
        {
            if locals.is_none() {
                let mut found = BTreeSet::new();
                for test in [false, true] {
                    observations(&r.forward(id, p, src, test)?, &mut found)?;
                }
                locals = Some(found);
            }
            mask(&mut text, &path, locals.as_ref().unwrap())?;
        }
        ensure!(
            !source_dependent(&text, &path)?,
            "location-dependent source or unresolved include in {}",
            path.strip_prefix(src)?.display()
        );
    }
    Ok(())
}

#[test]
fn separate_trees_only_change_the_tracked_root() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let original = dir.path().join("a");
    let copy = dir.path().join("b");
    for input in [&original, &copy] {
        fs::create_dir(input)?;
        fs::write(input.join("lib.rs"), "pub fn sample() {}")?;
    }
    let record = |p: &Path| {
        format!(
            "tracked_reference\tmethod\tcaller\tvalue\t{0}/lib.rs:1:2\t{0}/app.rs:12:9\nlocations-complete\n",
            p.display()
        )
    };
    let old = [record(&original), record(&original)];
    let new = [record(&copy), record(&copy)];
    let check = |after: &[String]| check_projected_locations(&original, &copy, &old, after);
    assert_eq!(check(&new)?, 2);
    for (from, to) in
        [("1:2", "1:3"), ("12:9", "13:9"), ("app.rs", "lib.rs"), ("value", "other"), ("app.rs", "../app.rs")]
    {
        let altered = [new[0].clone(), new[1].replace(from, to)];
        assert!(check(&altered).is_err());
    }
    assert!(check(&old).is_err());
    assert!(check(&new[..1]).is_err());
    Ok(())
}

#[test]
fn a_cast_cannot_hide_a_location_macro() -> Result<()> {
    let case = |s: &str| source_dependent(s, Path::new("input.rs"));
    let casts = "fn value(file:u32,row:Row)->usize{file as usize + row.line as usize}";
    assert!(!case(casts)?);
    let comparisons = "fn any(file:u32,row:Row)->bool{file!=0 || row.column != 0 || row.r#line!=0}";
    assert!(!case(comparisons)?);
    for sensitive in [
        "use std::file as path;",
        "const AT:u32=line!();",
        "m!(column as import);",
        "use core::{file as renamed};",
        "const AT:usize=column!() as usize;",
        "const AT:bool=column!()!=0;",
        "m!(file!=0);",
    ] {
        assert!(case(&format!("{casts}{sensitive}"))?, "{sensitive}");
        assert!(case(&format!("{comparisons}{sensitive}"))?, "{sensitive}");
    }
    Ok(())
}
