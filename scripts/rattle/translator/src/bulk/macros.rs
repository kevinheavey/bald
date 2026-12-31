//! A method token in a macro can name several different Extend impls.
//! Ask rustc for just the selected invocations, then re-resolve the calls.
use super::*;

fn blocks(src: &Path, rows: &str, needed: &BTreeSet<&Site>) -> Result<Edits> {
    let mut edits = Edits::new();
    for row in rows.lines() {
        let parts = row.split('\t').collect::<Vec<_>>();
        let ["bulk_block", lo, hi, braces, close, expanded] = parts.as_slice() else {
            bail!("invalid collection expansion")
        };
        let call = Site::new(src, lo, hi)?;
        if !needed.contains(&call) {
            continue;
        }
        let owner = Site::new(src, braces, close)?;
        ensure!(
            owner.file == call.file && owner.start < call.start && call.end < owner.end,
            "collection block outside macro owner"
        );
        let text = fs::read_to_string(src.join(&call.file))?;
        let raw = text.get(owner.start..owner.end).context("missing collection block")?;
        let block = syn::parse_str::<syn::Block>(raw)?;
        let [syn::Stmt::Macro(m)] = block.stmts.as_slice() else { bail!("expected a standalone statement macro") };
        let r = m.mac.span().byte_range();
        let end = owner.start + m.semi_token.context("expected a statement terminator")?.span.byte_range().end;
        ensure!(
            m.attrs.is_empty()
                && call.start == owner.start + r.start
                && call.end == owner.start + r.end
                && !text[call.start..end].contains(['\n', '\r', '/'])
                && expanded.ends_with(';'),
            "unsupported collection statement syntax"
        );
        ensure!(edits.insert(Site { end, ..call }, expanded.to_string()).is_none(), "duplicated collection macro");
    }
    ensure!(edits.len() == needed.len(), "missing standalone collection macro expansion");
    Ok(edits)
}

pub(super) fn expose(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    initial: &Plan,
) -> Result<(Option<Plan>, Vec<Value>)> {
    let needed = initial.iter().filter_map(|(k, v)| v.iter().any(|c| c.expanded).then_some(k)).collect::<BTreeSet<_>>();
    if needed.is_empty() {
        return Ok((None, vec![]));
    }
    let edits = |test| blocks(src, &r.bulk_blocks(id, p, src, test)?, &needed);
    let first = edits(false)?;
    ensure!(first == edits(true)?, "collection macro changes under cfg(test)");
    let rendered = first
        .iter()
        .map(|(site, text)| {
            json!({"file":site.file,"start":site.start,"end":site.end,
        "expansion_sha256":crate::reports::digest_bytes(text.as_bytes())})
        })
        .collect();
    let expansion = |test| r.expansion(id, p, src, test, false);
    let before = [expansion(false)?, expansion(true)?];
    write(src, first)?;
    let mut concrete = None;
    for (test, old) in [false, true].into_iter().zip(before) {
        ensure!(old == expansion(test)?, "materializing a collection macro changed expanded Rust");
        let now = plan(src, &r.discover_mode(id, p, src, test)?, "standard")?;
        ensure!(
            inventory(initial, true) == inventory(&now, true) && concrete.as_ref().is_none_or(|v| v == &now),
            "materializing the macro changed collection dispatch"
        );
        concrete = Some(now);
    }
    Ok((concrete, rendered))
}
