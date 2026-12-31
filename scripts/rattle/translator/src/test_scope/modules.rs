//! Merge resolved, direct source sites from both configurations. A difference
//! is valid only when the other compiler never loaded the file or the site
//! is inside an inline module that explicitly excludes that configuration.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Meta, Token, punctuated::Punctuated, visit::Visit};

pub type Files = [BTreeSet<String>; 2];
pub type Sites<T> = BTreeMap<PathBuf, BTreeMap<usize, T>>;

pub struct Merged<T> {
    pub sites: Sites<T>,
    pub separate: Vec<Value>,
    pub inputs: Option<Files>,
}

#[derive(Default)]
struct Modules {
    ranges: Vec<(Range<usize>, bool)>,
}

// Only recognize a necessary literal, including in a conjunction. A
// positive occurrence under any(...) does not establish exclusion.
fn requires_test(meta: &Meta) -> Option<bool> {
    if meta.path().is_ident("test") && matches!(meta, Meta::Path(_)) {
        return Some(true);
    }
    let Meta::List(list) = meta else { return None };
    if list.path.is_ident("not") {
        return list.parse_args::<syn::Path>().is_ok_and(|p| p.is_ident("test")).then_some(false);
    }
    if list.path.is_ident("all") {
        let terms = list.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated).ok()?;
        return terms.iter().find_map(requires_test);
    }
    None
}

impl<'ast> Visit<'ast> for Modules {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if let Some((body, _)) = &item.content {
            for attr in &item.attrs {
                if attr.path().is_ident("cfg")
                    && let Ok(predicate) = attr.parse_args::<Meta>()
                    && let Some(test) = requires_test(&predicate)
                {
                    let span = body.span;
                    self.ranges.push((span.open().byte_range().end..span.close().byte_range().start, test));
                }
            }
        }
        syn::visit::visit_item_mod(self, item);
    }
}

pub fn merge<T: Eq>(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    mut library: Sites<T>,
    mut tests: Sites<T>,
    rule: &str,
) -> Result<Merged<T>> {
    let mut separate = vec![];
    if library == tests {
        return Ok(Merged { sites: library, separate, inputs: None });
    }
    // The sites may already refer to forwarding methods or imports
    // generated in dependencies. Check the files of that same program.
    let inputs = [r.staged_inputs(id, p, src, false)?, r.staged_inputs(id, p, src, true)?];
    let files = library.keys().chain(tests.keys()).cloned().collect::<BTreeSet<_>>();
    for file in files {
        let normal = library.entry(file.clone()).or_default();
        let mut checked = tests.remove(&file).unwrap_or_default();
        if *normal == checked {
            continue;
        }
        let key = format!("{:?}", file.canonicalize()?);
        let loaded = [inputs[0].contains(&key), inputs[1].contains(&key)];
        let mut modules = Modules::default();
        if loaded == [true, true] {
            modules.visit_file(&syn::parse_file(&fs::read_to_string(&file)?)?);
        }
        let mut exclusive = [vec![], vec![]];
        for (&pos, value) in normal.iter() {
            if let Some(test) = checked.remove(&pos) {
                ensure!(*value == test, "{rule} differ under cfg(test) at the same source site {file:?}:{pos}");
            } else {
                exclusive[0].push(pos);
            }
        }
        exclusive[1].extend(checked.keys().copied());
        for (i, positions) in exclusive.into_iter().enumerate() {
            if positions.is_empty() {
                continue;
            }
            let shared = loaded[1 - i];
            ensure!(
                loaded[i]
                    && (!shared
                        || positions.iter().all(|pos| modules
                            .ranges
                            .iter()
                            .any(|(range, test)| *test == (i == 1) && range.contains(pos)))),
                "{rule} differ under cfg(test) in a shared or untracked file {}",
                file.strip_prefix(src)?.display()
            );
            separate.push(json!({
                "file":file.strip_prefix(src)?,
                "only":if i==1 {"test"} else {"library"},
                "evidence":if shared {"inline module cfg"} else {"compiler inputs"},
                "sites":positions.len(),
                "offsets":positions,
            }));
        }
        normal.append(&mut checked);
    }
    Ok(Merged { sites: library, separate, inputs: Some(inputs) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_explicit_module_guards_bound_inline_sites() -> Result<()> {
        let code = r#"
            #[cfg(all(target_arch = "x86_64", all(test, unix)))]
            mod first { fn only_test(){} }
            #[cfg(not(test))]
            mod second { fn normal(){} }
            #[cfg(any(unix, test))]
            mod third { fn shared(){} }
            #[cfg(test)] fn single() {}
            mod fourth { fn after() {} }
        "#;
        let mut regions = Modules::default();
        regions.visit_file(&syn::parse_file(code)?);
        let flags = |name| {
            let pos = code.find(name).unwrap();
            regions.ranges.iter().filter(|(r, _)| r.contains(&pos)).map(|(_, t)| *t).collect::<Vec<_>>()
        };
        assert_eq!(flags("only_test"), [true]);
        assert_eq!(flags("normal"), [false]);
        for name in ["shared", "single", "after"] {
            assert!(flags(name).is_empty());
        }
        Ok(())
    }
}
