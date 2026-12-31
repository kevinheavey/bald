//! Spell the standard str -> Path view as Path::new. Both orientations
//! borrow the original UTF-8 bytes for precisely the input lifetime.
use super::*;

const CONSTRUCTOR: &str = "::std::path::Path::new";
const AS_REF: &str = "<str as core::convert::AsRef<std::path::Path>>::as_ref";
const NEW: &str = "std::path::Path::new::<str>";

#[derive(PartialEq, Eq, Debug, Clone)]
struct Borrow {
    end: usize,
    map: bool,
    path: String,
}
type Borrows = BTreeMap<(PathBuf, usize), Borrow>;

pub(crate) fn candidate(rows: &str) -> bool {
    rows.lines().any(|line| line.starts_with("path_view\toriginal\t"))
}

fn parse_at(src: &Path, rows: &str, state: &str) -> Result<Borrows> {
    let mut result = Borrows::new();
    for row in rows.lines().filter(|line| line.starts_with("path_view\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["path_view", actual, lo, hi, mode, id] = fields.as_slice() else {
            bail!("invalid path conversion record")
        };
        if *actual != state {
            continue;
        }
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        ensure!(file == other && start < end && matches!(*mode, "local" | "map"), "unexpected path conversion");
        let site = Borrow { end, map: *mode == "map", path: (*id).into() };
        ensure!(result.insert((file, start), site).is_none(), "duplicate path conversion");
    }
    Ok(result)
}

fn edit(text: &str, map: bool) -> Result<String> {
    if map {
        let p = syn::parse_str::<syn::ExprPath>(text)?;
        ensure!(
            p.qself.is_none() && p.attrs.is_empty() && p.path.segments.last().is_some_and(|s| s.ident == "as_ref"),
            "expected direct AsRef::as_ref"
        );
        return Ok(CONSTRUCTOR.into());
    }
    let method = syn::parse_str::<syn::ExprMethodCall>(text)?;
    let syn::Expr::Path(local) = &*method.receiver else { bail!("expected a str binding") };
    ensure!(
        method.attrs.is_empty()
            && method.args.is_empty()
            && method.turbofish.is_none()
            && local.attrs.is_empty()
            && local.qself.is_none()
            && method.method == "as_ref",
        "unsupported path conversion"
    );
    let name = local.path.get_ident().context("missing str binding")?;
    Ok(format!("{CONSTRUCTOR}({name})"))
}

// At MIR level zero the argument, borrowing, destination, generic
// instantiation and control flow must agree. In Result::map the exact
// function item occurs in both the type and the operand.
fn compare(before: &str, after: &str, sites: &Borrows) -> Result<()> {
    let mut changed = after.split_inclusive('\n');
    let mut counts = [0; 2];
    for old in before.split_inclusive('\n') {
        let new = changed.next().context("missing MIR after Path::new")?;
        if old == new {
            continue;
        }
        let (_, rhs) = old.trim_start().split_once(" = ").context("unexpected MIR change")?;
        let map = rhs.starts_with("core::result::Result::<&str, ")
            && rhs.contains(">::map::<&std::path::Path, ")
            && rhs.contains(&format!("{{{AS_REF}}}>("))
            && rhs.contains(&format!(", {AS_REF}) -> ["));
        ensure!(
            (map || rhs.strip_prefix(AS_REF).is_some_and(|s| s.starts_with('(') && s.contains(") -> [")))
                && old.matches(AS_REF).count() == 1 + usize::from(map)
                && old.replace(AS_REF, NEW) == new,
            "changing the borrowed path altered an operand, type or control flow"
        );
        counts[usize::from(map)] += 1;
    }
    let maps = sites.values().filter(|v| v.map).count();
    ensure!(changed.next().is_none() && counts == [sites.len() - maps, maps], "unmatched Path::new calls");
    Ok(())
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let sites = parse_at(src, rows, "original")?;
    let alternate = parse_at(src, &r.discover_mode(id, p, src, !p.test)?, "original")?;
    ensure!(!sites.is_empty() && sites == alternate, "inconsistent test and library Path conversions");
    let before = [r.staged_mir(id, p, src, false)?, r.staged_mir(id, p, src, true)?];
    let mut required = Borrows::new();
    let mut changes = vec![];
    for file in sites.keys().map(|(file, _)| file).collect::<std::collections::BTreeSet<_>>() {
        let old = fs::read_to_string(file)?;
        let mut cursor = 0;
        let mut output = String::new();
        for ((_, start), item) in sites.range((file.clone(), 0)..=(file.clone(), usize::MAX)) {
            output.push_str(old.get(cursor..*start).context("invalid path edit")?);
            let source = old.get(*start..item.end).context("missing path expression")?;
            let replacement = edit(source, item.map)?;
            let pos = output.len();
            output.push_str(&replacement);
            required.insert((file.clone(), pos), Borrow { end: output.len(), ..item.clone() });
            changes.push(json!({"file":file.strip_prefix(src)?,"byte":start,"source":source,
                "replacement":replacement,"result_map":item.map}));
            cursor = item.end;
        }
        output.push_str(&old[cursor..]);
        syn::parse_file(&output)?;
        fs::write(file, output)?;
    }
    for (test, prior) in [false, true].into_iter().zip(before) {
        r.check_lints(id, p, src, test)?;
        let rows = r.discover_mode(id, p, src, test)?;
        let found = parse_at(src, &rows, "constructor")?;
        ensure!(
            !candidate(&rows) && required.iter().all(|(k, s)| found.get(k) == Some(s)),
            "unexpected Path constructor"
        );
        compare(&prior, &r.staged_mir(id, p, src, test)?, &sites)?;
    }
    Ok(json!({"rule":"borrow a path from str","classification":"experimental","sites":changes,
        "verification":"Resolved standard paths and compared qualified MIR in both Rust modes. Only the function item can change.",
        "limit":"Direct &str bindings and function items passed to the standard Result::map."}))
}

#[test]
fn check_arguments_and_both_map_types_in_the_mir_comparison() {
    let mut sites = Borrows::new();
    sites.insert((PathBuf::from("src/lib.rs"), 1), Borrow { end: 2, map: false, path: "std".into() });
    let direct = format!("   _0 = {AS_REF}(move _1) -> [return: bb2, unwind continue];\n");
    let constructor = direct.replace(AS_REF, NEW);
    assert!(compare(&direct, &constructor, &sites).is_ok());
    assert!(compare(&direct, &constructor.replace("_1", "_2"), &sites).is_err());
    assert!(compare(&direct, &constructor.replace("bb2", "bb3"), &sites).is_err());
    let literal = format!("   _0 = const \"{AS_REF}(move _1) -> [\";\n");
    assert!(compare(&literal, &literal.replace(AS_REF, NEW), &sites).is_err());
    sites.values_mut().next().unwrap().map = true;
    let map = format!(
        "   _0 = core::result::Result::<&str, E>::map::<&std::path::Path, for<'a> fn(&'a str) -> &'a std::path::Path {{{AS_REF}}}>(move _1, {AS_REF}) -> [return: bb2, unwind continue];\n"
    );
    assert!(compare(&map, &map.replace(AS_REF, NEW), &sites).is_ok());
    assert!(compare(&map, &map.replacen(AS_REF, NEW, 1), &sites).is_err());
    assert!(compare(&map, &map.replace(AS_REF, NEW).replace(" E>", " F>"), &sites).is_err());
}
