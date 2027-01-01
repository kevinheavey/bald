//! A Rust-dialect .rt module accepts cfg(test), but not arbitrary
//! feature or target clauses. Ask the selected compiler twice about
//! each entire conjunction. Neither infer the target from the host nor
//! discard a method because its feature is unfamiliar.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::Path,
};
use syn::{Attribute, spanned::Spanned, visit::Visit};

#[derive(Default)]
pub(crate) struct Conditions {
    groups: Vec<Group>,
    seen: BTreeSet<usize>,
    unsupported: bool,
}

struct Group {
    scope: Range<usize>,
    attributes: Vec<Range<usize>>,
    predicate: String,
}

impl Conditions {
    fn record(&mut self, node: &impl Spanned, attrs: &[Attribute]) {
        let mut attributes = vec![];
        let mut parts = vec![];
        for attr in attrs.iter().filter(|a| a.path().is_ident("cfg")) {
            let syn::Meta::List(expr) = &attr.meta else {
                self.unsupported = true;
                return;
            };
            parts.push(expr.tokens.to_string());
            attributes.push(attr.span().byte_range());
        }
        if !attributes.is_empty() {
            self.groups.push(Group {
                scope: node.span().byte_range(),
                attributes,
                predicate: format!("all({})", parts.join(",")),
            });
        }
    }

    pub fn collect(ast: &syn::File) -> Option<Self> {
        let mut result = Self::default();
        result.visit_file(ast);
        let covered = result.groups.iter().flat_map(|g| g.attributes.iter().map(|r| r.start)).collect::<BTreeSet<_>>();
        if result.unsupported || covered != result.seen {
            return None;
        }
        result.groups.sort_by_key(|g| g.scope.start);
        Some(result)
    }

    pub fn resolve<'a>(
        files: impl Iterator<Item = &'a Self>,
        id: &str,
        p: &Package,
        r: &Resolver<'_>,
    ) -> Result<Selection> {
        let tests = files.flat_map(|f| f.groups.iter().map(|g| g.predicate.clone())).collect::<BTreeSet<_>>();
        if tests.is_empty() {
            return Ok(Selection::default());
        }
        let temp = tempfile::tempdir()?;
        let src = temp.path().join("src");
        fs::create_dir(&src)?;
        let file = src.join("lib.rs");
        let mut code = String::new();
        let mut markers = BTreeMap::new();
        for (i, gate) in tests.into_iter().enumerate() {
            let mut add = |condition: &str, value: u8| {
                code.push_str(&format!("#[cfg({condition})]\npub fn "));
                let pos = code.len();
                code.push_str(&format!("gate_{i}_{value}() {{}}\n"));
                pos
            };
            let yes = add(&gate, 1);
            let no = add(&format!("not({gate})"), 0);
            markers.insert(gate, [yes, no]);
        }
        fs::write(&file, &code)?;
        let normal = r.discover_mode(id, p, &src, false)?;
        let test = r.discover_mode(id, p, &src, true)?;
        let ordinary = selected(&file, &normal)?;
        let testing = selected(&file, &test)?;
        let mut decisions = Selection::default();
        for (gate, [yes, no]) in markers {
            let check = |defs: &BTreeSet<usize>| -> Result<bool> {
                ensure!(defs.contains(&yes) != defs.contains(&no), "missing or ambiguous compiler configuration");
                Ok(defs.contains(&yes))
            };
            decisions.0.insert(gate, [check(&ordinary)?, check(&testing)?]);
        }
        Ok(decisions)
    }

    pub fn project(&self, text: &str, selection: &Selection) -> Result<Option<String>> {
        let mut edits = vec![];
        let mut skip = 0;
        for group in &self.groups {
            if group.scope.start < skip {
                ensure!(group.scope.end <= skip, "overlapping cfg regions");
                continue;
            }
            let [active, test] = *selection.0.get(&group.predicate).context("unknown cfg group")?;
            if !active && !test {
                skip = group.scope.end;
                edits.push((group.scope.clone(), ""));
            } else if !test {
                // A normal-only definition cannot be expressed with
                // cfg(test) alone. Leave the original .rs module intact.
                return Ok(None);
            } else {
                for (i, a) in group.attributes.iter().enumerate() {
                    edits.push((a.clone(), if !active && i == 0 { "#[cfg(test)]" } else { "" }));
                }
            }
        }
        let mut code = text.to_owned();
        edits.sort_by_key(|(r, _)| r.start);
        let mut next = code.len();
        for (span, with) in edits.into_iter().rev() {
            ensure!(span.end <= next, "overlapping conditional edits");
            next = span.start;
            let lines = text[span.clone()].matches('\n').count();
            code.replace_range(span, &format!("{with}{}", "\n".repeat(lines)));
        }
        Ok(Some(code))
    }
}

#[derive(Default)]
pub(crate) struct Selection(BTreeMap<String, [bool; 2]>);

fn selected(file: &Path, rows: &str) -> Result<BTreeSet<usize>> {
    let prefix = format!("def\t{}:", file.display());
    rows.lines().filter_map(|s| s.strip_prefix(&prefix)).map(|pos| Ok(pos.parse()?)).collect()
}

macro_rules! declaration {
    ($name:ident, $kind:ident) => {
        fn $name(&mut self, node: &'a syn::$kind) {
            self.record(node, &node.attrs);
            syn::visit::$name(self, node);
        }
    };
}

impl<'a> Visit<'a> for Conditions {
    declaration!(visit_item_const, ItemConst);
    declaration!(visit_item_fn, ItemFn);
    declaration!(visit_item_impl, ItemImpl);
    declaration!(visit_item_mod, ItemMod);
    declaration!(visit_item_struct, ItemStruct);
    declaration!(visit_item_trait, ItemTrait);
    declaration!(visit_item_use, ItemUse);
    declaration!(visit_trait_item_fn, TraitItemFn);
    declaration!(visit_impl_item_fn, ImplItemFn);

    fn visit_attribute(&mut self, a: &'a Attribute) {
        if a.path().is_ident("cfg") {
            self.seen.insert(a.span().byte_range().start);
        } else if a.path().is_ident("cfg_attr") {
            self.unsupported = true;
        }
        syn::visit::visit_attribute(self, a);
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        if m.path.is_ident("cfg") {
            self.unsupported = true
        }
        syn::visit::visit_macro(self, m);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph;

    #[test]
    fn local_constants_keep_the_selected_test_values() -> Result<()> {
        let src = r#"
#[cfg(all(test,feature="limits"))]
mod cases {
    pub fn limit() -> usize {
        #[cfg(feature="limits")]
        const N: usize = 517;
        #[cfg(not(feature="limits"))]
        const N: usize = 3;
        N
    }
}
"#;
        let g = graph::Graph::new();
        let r = Resolver::new(&g)?;
        let c = Conditions::collect(&syn::parse_file(src)?).context("missing nested conditions")?;
        for enabled in [true, false] {
            let p = Package {
                edition: "2021".into(),
                features: if enabled { vec!["limits".into()] } else { vec![] },
                ..Package::default()
            };
            let selection = Conditions::resolve([&c].into_iter(), "scans", &p, &r)?;
            let out = c.project(src, &selection)?.context("unprojected test constants")?;
            assert_eq!(src.lines().count(), out.lines().count());
            if enabled {
                assert!(out.contains("#[cfg(test)]") && out.contains("= 517;"));
                assert!(!out.contains("= 3;") && !out.contains("feature="));
            } else {
                assert!(out.trim().is_empty());
            }
        }
        Ok(())
    }
}
