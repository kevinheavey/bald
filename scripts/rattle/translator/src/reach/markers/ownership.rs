//! A wrapper and its fallible implementation can both be dead, even if
//! the wrapper refers to the implementation. Require an unsupported
//! operation as the reason for a cut. Keep the entire referenced subset
//! if a caller, a concrete instance, or an undecodable use survives.
use super::*;

pub(in crate::reach) const BOXED: &str = "unused boxed slice or str implementation of a local trait";
const CAST: &str = "unused conversion between single-owner or shared slices";

fn attributes(xs: &[syn::Attribute]) -> bool {
    xs.iter().all(|a| ["doc", "inline", "cfg"].iter().any(|name| a.path().is_ident(name)))
}

fn eligible(row: &Row, item: &Item) -> Option<&'static str> {
    if row.lo != row.invocation {
        return None;
    }
    match (row.kind.as_str(), item) {
        ("boxed", Item::Impl(i))
            if i.unsafety.is_none()
                && i.defaultness.is_none()
                && matches!(i.trait_, Some((None, _, _)))
                && attributes(&i.attrs)
                && matches!(&i.items[..],[syn::ImplItem::Fn(f)] if f.sig.abi.is_none() && attributes(&f.attrs)) =>
        {
            Some(BOXED)
        }
        ("owner_cast", Item::Fn(f))
            if f.sig.abi.is_none()
                && f.sig.asyncness.is_none()
                && f.sig.unsafety.is_none()
                && f.sig.constness.is_none()
                && f.sig.generics.type_params().count() >= 2
                && f.sig.inputs.len() == 1
                && attributes(&f.attrs) =>
        {
            Some(CAST)
        }
        _ => None,
    }
}

fn raw_function(name: &str) -> bool {
    let Some(("core", _)) = name.split_once(':') else { return false };
    ["core", "std"].iter().any(|krate| {
        ["slice::from_raw_parts_mut", "ptr::slice_from_raw_parts", "ptr::slice_from_raw_parts_mut"]
            .iter()
            .any(|suffix| name.ends_with(&format!(":{krate}::{suffix}")))
    })
}

fn connected(ev: &Evidence, proposed: &[Cut]) -> Result<BTreeSet<usize>> {
    let mut selected = BTreeSet::new();
    let mut marked = BTreeSet::<String>::new();
    loop {
        let before = selected.len();
        for (index, item) in proposed.iter().enumerate() {
            if selected.contains(&index) {
                continue;
            }
            let mut reaches = item.reason == BOXED;
            for owner in &item.owners {
                for (target, _) in ev.calls.get(owner).into_iter().flatten() {
                    if raw_function(target) || marked.contains(definition(target)?) {
                        reaches = true;
                        break;
                    }
                }
            }
            if reaches {
                for id in &item.owners {
                    marked.insert(definition(id)?.to_owned());
                }
                selected.insert(index);
            }
        }
        if before == selected.len() {
            return Ok(selected);
        }
    }
}

fn retain_unused(ev: &Evidence, mut proposed: Vec<Cut>) -> Result<Vec<Cut>> {
    loop {
        let connected = connected(ev, &proposed)?;
        let inside = |site: &str| {
            location(site).is_some_and(|(f, n)| {
                connected.iter().any(|&i| proposed[i].path == Path::new(f) && proposed[i].range.contains(&n))
            })
        };
        let mut keep = BTreeSet::new();
        'select: for &index in &connected {
            for name in &proposed[index].owners {
                let id = definition(name)?;
                if ev.instances.contains(id)
                    || ev.references.get(id).is_some_and(|refs| refs.iter().any(|s| !inside(s)))
                {
                    continue 'select;
                }
            }
            keep.insert(index);
        }
        if keep.len() == proposed.len() {
            return Ok(proposed);
        }
        proposed = proposed.into_iter().enumerate().filter_map(|(i, c)| keep.contains(&i).then_some(c)).collect();
    }
}

pub(in crate::reach) fn plan(dir: &Path, unit: &str, src: &Path, ev: &Evidence) -> Result<Vec<Cut>> {
    if !dir.join(format!("{unit}.index")).is_file() {
        return Ok(vec![]);
    }
    let inventory = read(dir, unit)?;
    let mut files = BTreeSet::new();
    for row in &inventory {
        if matches!(row.kind.as_str(), "owner_cast" | "boxed")
            && let Some((path, _)) = location(&row.lo)
            && Path::new(path).starts_with(src)
        {
            files.insert(path);
        }
    }
    let mut proposed = vec![];
    for file in files {
        let Some(defs) = ev.defs.get(file) else { continue };
        let path = Path::new(file);
        ensure!(path.canonicalize()?.starts_with(src.canonicalize()?), "owner type outside crate");
        let text = fs::read_to_string(path)?;
        ensure!(!text.starts_with('\u{feff}'), "byte order mark in ownership source {}", path.display());
        for item in syn::parse_file(&text)?.items {
            let range = item.span().byte_range();
            let rows = inventory
                .iter()
                .filter(|r| matches!(location(&r.invocation),Some((f,at)) if file==f && range.contains(&at)))
                .collect::<Vec<_>>();
            let [row] = &rows[..] else { continue };
            let Some(reason) = eligible(row, &item) else { continue };
            let owners = defs.iter().filter(|(pos, _)| range.contains(pos)).collect::<Vec<_>>();
            if owners.is_empty() || owners.iter().any(|(at, _)| ev.used.contains(&format!("{file}:{at}"))) {
                continue;
            }
            if reason == CAST && !owners.iter().any(|(_, owner)| owner == &row.id) {
                continue;
            }
            proposed.push(Cut {
                path: path.into(),
                range,
                owners: owners.iter().map(|v| v.1.clone()).collect(),
                reason,
            });
        }
    }
    retain_unused(ev, proposed)
}

#[cfg(test)]
mod tests {
    use super::*;

    const RAW: &str = "core:DefPathHash(0):core::ptr::slice_from_raw_parts";
    const WRAP: &str = "foo:DefPathHash(1):wrapper";
    const CAST_FN: &str = "foo:DefPathHash(2):original";

    fn trial() -> Vec<Cut> {
        [(WRAP, 10..20), (CAST_FN, 20..30)]
            .into_iter()
            .map(|(name, range)| Cut { path: "file".into(), range, owners: vec![name.into()], reason: CAST })
            .collect()
    }

    #[test]
    fn remove_only_an_unreferenced_conversion_and_its_wrappers() -> Result<()> {
        let mut data = Evidence::default();
        data.references.insert(definition(CAST_FN)?.into(), BTreeSet::from(["file:14".into()]));
        data.calls.insert(WRAP.into(), vec![(CAST_FN.into(), String::new())]);
        data.calls.insert(CAST_FN.into(), vec![(RAW.replacen("core:", "other:", 1), String::new())]);
        assert!(retain_unused(&data, trial())?.is_empty());
        data.calls.insert(CAST_FN.into(), vec![(RAW.into(), String::new())]);
        assert_eq!(retain_unused(&data, trial())?.len(), 2);
        for live in [WRAP, CAST_FN] {
            let key = definition(live)?;
            data.instances.insert(key.into());
            assert!(retain_unused(&data, trial())?.is_empty());
            data.instances.clear();
            for reference in ["external:14", "file:30", "unknown"] {
                let refs = data.references.entry(key.into()).or_default();
                refs.insert(reference.into());
                assert!(retain_unused(&data, trial())?.is_empty());
                data.references.get_mut(key).unwrap().remove(reference);
            }
        }
        Ok(())
    }
}
