//! Freeze whole-group ownership before duplicate checks or LLVM optimization.
use crate::lto::Resolution;
use anyhow::Result;
use bald_llvm_lto_bridge::Compiler;
use hashbrown::{HashMap, HashSet};

/// Only the in-process backend can rewrite modules. A distributed
/// backend compiles the original files named by its indexes.
enum Backend<'a> {
    Distributed,
    Local(&'a mut Vec<(usize, Vec<u8>)>),
}

impl<'a> Backend<'a> {
    fn for_adapter(adapter: &'a mut bald_llvm_lto_adapter::adapter::Options) -> Self {
        if bald_wasm_options::thin_outputs::requested(adapter) {
            Self::Distributed
        } else {
            Self::Local(&mut adapter.discarded_comdats)
        }
    }
}

#[inline]
pub(crate) fn apply_discards(
    adapter: &mut bald_llvm_lto_adapter::adapter::Options,
    groups: &Selection,
    positions: &[usize],
) {
    if let Backend::Local(rewrites) = Backend::for_adapter(adapter) {
        rewrites.extend(groups.discarded.iter().map(|(input, name)| (positions[*input], name.clone())));
    }
}

pub struct Selection {
    pub symbols: Vec<HashMap<Vec<u8>, Vec<u8>>>,
    pub discarded: Vec<(usize, Vec<u8>)>,
    rejected: Vec<HashSet<Vec<u8>>>,
    pub won: HashSet<String>,
}
impl Selection {
    pub fn empty(modules: usize) -> Self {
        Self {
            symbols: vec![HashMap::new(); modules],
            discarded: vec![],
            rejected: vec![HashSet::new(); modules],
            won: HashSet::new(),
        }
    }
    pub fn lost(&self, module: usize, name: &[u8]) -> bool {
        self.symbols[module].get(name).is_some_and(|group| self.rejected[module].contains(group))
    }
}
pub fn select(compiler: &Compiler, modules: &[(&str, &[u8])], resolution: &Resolution<'_>) -> Result<Selection> {
    let groups = compiler.comdats(modules)?;
    let mut owners: HashMap<Vec<u8>, (usize, Option<usize>)> =
        resolution.native_comdats.iter().map(|(name, &order)| (name.as_bytes().to_vec(), (order, None))).collect();
    for (module, groups) in groups.iter().enumerate() {
        let order =
            resolution.comdat_order.get(module).copied().unwrap_or_else(|| resolution.input_order[modules[module].0]);
        for (name, _) in groups {
            let owner = owners.entry(name.clone()).or_insert((order, Some(module)));
            if order < owner.0 {
                *owner = (order, Some(module));
            }
        }
    }
    let mut selected = Selection {
        symbols: vec![HashMap::new(); modules.len()],
        discarded: vec![],
        rejected: vec![HashSet::new(); modules.len()],
        won: HashSet::new(),
    };
    for (module, groups) in groups.into_iter().enumerate() {
        for (name, members) in groups {
            for member in members {
                selected.symbols[module].insert(member, name.clone());
            }
            if owners[&name].1 != Some(module) {
                selected.rejected[module].insert(name.clone());
                selected.discarded.push((module, name));
            } else if resolution.native_comdats.contains_key(std::str::from_utf8(&name)?) {
                selected.won.insert(String::from_utf8(name)?);
            }
        }
    }
    Ok(selected)
}

#[test]
fn distributed_indexes_keep_original_module_contents() {
    let mut local = bald_llvm_lto_adapter::adapter::Options::default();
    let mut distributed = bald_llvm_lto_adapter::adapter::Options { emit_indexes: true, ..Default::default() };
    let mut groups = Selection::empty(2);
    groups.discarded.push((1, b"group".to_vec()));
    apply_discards(&mut local, &groups, &[1, 0]);
    apply_discards(&mut distributed, &groups, &[1, 0]);
    assert_eq!(local.discarded_comdats, [(0, b"group".to_vec())]);
    assert!(distributed.discarded_comdats.is_empty());
}
