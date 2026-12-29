//! GOT imports follow the first reference to each entry, after other globals.
use bald_wasm_got_module::GotModule;
use bald_wasm_object::object::Import;
use bald_wasm_values::numbers::arrange;

/// Moves the GOT imports after the others, those `referenced` first and in
/// that order. Returns each old index's new one if any import moved.
pub fn reorder(imports: &mut Vec<Import<'_>>, referenced: Vec<u32>) -> Option<Vec<u32>> {
    let mut order = Vec::with_capacity(imports.len());
    let mut seen = vec![false; imports.len()];
    for (i, import) in imports.iter().enumerate() {
        if GotModule::of(import.module).is_none() {
            add(&mut order, &mut seen, i as u32);
        }
    }
    for i in referenced {
        add(&mut order, &mut seen, i);
    }
    for i in 0..imports.len() as u32 {
        add(&mut order, &mut seen, i);
    }
    if order.iter().enumerate().all(|(i, &old)| i == old as usize) {
        return None;
    }
    Some(arrange(imports, &order))
}

/// Put `i` at the end, unless it is there already.
#[inline]
fn add(order: &mut Vec<u32>, seen: &mut [bool], i: u32) {
    if !std::mem::replace(&mut seen[i as usize], true) {
        order.push(i);
    }
}
