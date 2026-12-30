//! Which function runs for a constructor that a file lists.
use bald_wasm_binary::Ref;
use bald_wasm_object::object::Object;
use bald_wasm_values::reachable::Reachable;

/// The function that runs for constructor `si` of file `oi`, if any does. As in
/// wasm-ld, a file that is not `live` keeps no constructor, but runs those that
/// stay in `code` for another reason, such as an inline function that it shares
/// with a live file.
pub(crate) fn runs(
    objects: &[Object<'_>],
    code: &Reachable,
    (oi, si): Ref,
    live: bool,
    resolve: impl Fn(Ref) -> Ref,
    kept: impl Fn(&str) -> Option<Ref>,
) -> Option<Ref> {
    let object = &objects[oi];
    let symbol = &object.symbols[si];
    let function = if !object.discarded(symbol) {
        resolve((oi, si))
    } else if symbol.local() {
        // The file that keeps the group lists its own copy.
        return None;
    } else {
        kept(symbol.name)?
    };
    if live || stays(objects, code, function) { Some(function) } else { None }
}

fn stays(objects: &[Object<'_>], code: &Reachable, function: Ref) -> bool {
    let object = &objects[function.0];
    let symbol = &object.symbols[function.1];
    symbol.kind == 0
        && !symbol.undefined()
        && code.contains(&(function.0, symbol.index as usize - object.imports.len()))
}
