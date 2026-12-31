//! In addition to the fresh Cargo check, compare ordered definitions,
//! expressions, targets, generic arguments and their mapped source bytes.
use super::*;

fn inside(site: &str, path: &Path, range: &Option<Range<usize>>) -> bool {
    location(site)
        .is_some_and(|(file, byte)| Path::new(file) == path && range.as_ref().is_some_and(|r| r.contains(&byte)))
}
fn display(key: &str) -> Result<&str> {
    key.split_once(")):").map(|(_, path)| path).context("missing resolved definition")
}
fn from_core(key: &str, tail: &str) -> bool {
    key.starts_with("core:") && key.ends_with(tail)
}

fn constant(rows: &[String], param: &str) -> Result<String> {
    let [head, expect, new, value] = rows else { bail!("unexpected original width constant") };
    let head = head.split('\t').collect::<Vec<_>>();
    let [_, site, owner] = head[..] else { bail!("unexpected constant definition") };
    let prefix = display(owner)?.strip_suffix("::{constant#0}").context("unexpected constant owner")?;
    for (i, row) in [expect, new, value].iter().enumerate() {
        let parts = row.split('\t').collect::<Vec<_>>();
        let ["R", at, source, _, target, args] = parts[..] else { bail!("expected a constant reference") };
        ensure!(
            site == at
                && source == owner
                && match i {
                    0 => from_core(target, "::option::Option::<T>::expect") && args.ends_with("::num::NonZero<usize>"),
                    1 => from_core(target, "::num::NonZero::<T>::new") && args == "usize",
                    _ => display(target)? == format!("{prefix}::{param}") && args.split(',').next_back() == Some(param),
                },
            "unexpected binding in original constant"
        );
    }
    Ok(prefix.into())
}

fn predecessor(rows: &[String], param: &str) -> Result<String> {
    let [head, sub] = rows else { bail!("unexpected predecessor bindings") };
    let parts = head.split('\t').collect::<Vec<_>>();
    let ["D", _, body] = parts[..] else { bail!("expected original predecessor constant") };
    let method = display(body)?.strip_suffix("::{constant#0}").context("unexpected predecessor owner")?;
    let (imp, _) = method.rsplit_once("::").context("missing predecessor impl")?;
    let fields = sub.split('\t').collect::<Vec<_>>();
    let ["R", _, source, _, target, args] = fields[..] else { bail!("expected parameter read") };
    ensure!(
        source == body && display(target)? == format!("{imp}::{param}") && args.split(',').next_back() == Some(param),
        "changed predecessor parameter"
    );
    Ok(method.to_owned())
}

fn generated(rows: &[String], marker: &str, witness: &Witness) -> Result<()> {
    let widths = &witness.values;
    if matches!(witness.kind, Kind::Predecessor) {
        let (groups, extra) = rows.as_chunks::<2>();
        ensure!(extra.is_empty() && groups.len() == widths.len(), "unexpected predecessor witnesses");
        for (n, group) in widths.iter().zip(groups) {
            let prefix = format!("<{marker}<{n}> as {marker}Bound>");
            for (row, suffix) in group.iter().zip(["{constant#0}", "VALUE"]) {
                let parts = row.split('\t').collect::<Vec<_>>();
                let ["D", _, owner] = parts[..] else { bail!("expected a literal predecessor") };
                ensure!(display(owner)? == format!("{prefix}::{suffix}"), "unexpected predecessor implementation");
            }
        }
        return Ok(());
    }
    let (groups, extra) = rows.as_chunks::<4>();
    ensure!(extra.is_empty() && groups.len() == widths.len(), "unexpected number of generated bindings");
    for (n, group) in widths.iter().zip(groups) {
        let prefix = format!("<{marker}<{n}> as {marker}Bound>");
        let parts = group.iter().map(|s| s.split('\t').collect::<Vec<_>>()).collect::<Vec<_>>();
        let ["D", _, owner] = parts[0][..] else { bail!("expected a concrete width") };
        let ["D", at, body] = parts[1][..] else { bail!("expected a checked width") };
        ensure!(
            display(owner)? == format!("{prefix}::{{constant#0}}") && display(body)? == format!("{prefix}::VALUE"),
            "changed width implementation"
        );
        for (i, row) in parts[2..].iter().enumerate() {
            let ["R", pos, source, _, target, args] = row[..] else { bail!("missing constructor or panic") };
            ensure!(
                source == body
                    && pos == at
                    && if i == 0 {
                        from_core(target, "::num::NonZero::<T>::new") && args == "usize"
                    } else {
                        from_core(target, "::panicking::panic_display") && args == "&str"
                    },
                "changed checked width initializer"
            );
        }
    }
    Ok(())
}

pub(super) fn validate(before: &Path, after: &Path, unit: &str, change: &Applied) -> Result<()> {
    let file = format!("{unit}.reach");
    let patch = &change.patch;
    // Primitive arithmetic can change without changing a single binding.
    // Pin the bytes as well, both before and after the Cargo replay.
    ensure!(
        patch.report["input_sha256"] == crate::reports::digest(&patch.path)?
            && patch.report["output_sha256"] == crate::reports::digest(&patch.file)?,
        "modified width source for {unit}"
    );
    let mut retained = vec![];
    let mut removed = vec![];
    for row in streams::reader(&before.join(&file))?.lines() {
        let row = row?;
        if row.starts_with("M\t") {
            continue;
        }
        let fields = row.split('\t').collect::<Vec<_>>();
        if fields.len() > 1 && inside(fields[1], &patch.path, &change.original) {
            ensure!(
                fields.len() == 3 || fields.len() == 6 && inside(fields[3], &patch.path, &change.original),
                "constant reference outside the old block"
            );
            removed.push(row);
        } else {
            retained.push(patch.expected(&row)?);
        }
    }
    let mut current = vec![];
    let mut added = vec![];
    let mut reads = vec![];
    for row in streams::reader(&after.join(file))?.lines() {
        let row = row?;
        let fields = row.split('\t').collect::<Vec<_>>();
        if fields.len() > 1 && inside(fields[1], &patch.path, &change.added) {
            ensure!(
                fields.len() == 3 || fields.len() == 6 && inside(fields[3], &patch.path, &change.added),
                "helper reference outside the appended source"
            );
            added.push(row);
        } else if fields.len() == 6 && inside(fields[3], &patch.path, &change.read) {
            reads.push(row);
        } else {
            current.push(row);
        }
    }
    if let Some(witness) = &change.checked {
        let param = &witness.param;
        let owner = match witness.kind {
            Kind::NonZero => constant(&removed, param)?,
            Kind::Predecessor => predecessor(&removed, param)?,
        };
        let [row] = reads.as_slice() else { bail!("expected one associated constant read") };
        let parts = row.split('\t').collect::<Vec<_>>();
        let ["R", _, source, _, target, args] = parts[..] else { bail!("missing width substitution") };
        ensure!(
            display(source)? == owner
                && display(target)? == format!("{}Bound::VALUE", change.marker)
                && args == format!("{}<{param}>", change.marker),
            "wrong concrete width read"
        );
        generated(&added, &change.marker, witness)?;
    } else {
        ensure!(removed.is_empty() && added.is_empty() && reads.is_empty(), "unexpected checked constant");
    }
    ensure!(retained.len() == current.len(), "reference count changed for {unit}");
    for (x, y) in retained.iter().zip(&current) {
        ensure!(x == y, "changed width binding in {unit} near {x} vs {y}");
    }
    Ok(())
}
