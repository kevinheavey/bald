//! GOT imports follow the first reference to each entry, after other globals.
use crate::numbers::arrange;
use bald_wasm_got_module::GotModule;
use bald_wasm_object::object::Import;

/// Moves the GOT imports after the others, those `referenced` first and in
/// that order. Returns each old index's new one if any import moved.
pub fn reorder(imports: &mut Vec<Import<'_>>, referenced: Vec<u32>) -> Option<Vec<u32>> {
    let all = 0..imports.len() as u32;
    let mut order: Vec<_> = all.clone().filter(|&i| GotModule::of(imports[i as usize].module).is_none()).collect();
    let mut seen = vec![false; imports.len()];
    order.iter().for_each(|&i| seen[i as usize] = true);
    for i in referenced.into_iter().chain(all) {
        if !std::mem::replace(&mut seen[i as usize], true) {
            order.push(i);
        }
    }
    if order.iter().enumerate().all(|(i, &old)| i == old as usize) {
        return None;
    }
    Some(arrange(imports, &order))
}
