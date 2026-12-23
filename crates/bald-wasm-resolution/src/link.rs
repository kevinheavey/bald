use crate::definitions::Definitions;
use crate::object::Object;
use anyhow::{Context, Result, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_binary::Ref;
/// A call_indirect type is outside the object symbol table.
///
/// ```compile_fail,E0308
/// use bald_wasm_object::object::TypeIndex;
/// bald_wasm_resolution::link::symbol_ref(0, TypeIndex(0));
/// ```
#[inline]
pub fn symbol_ref(object: usize, index: crate::object::SymbolIndex) -> Ref {
    (object, index.0 as usize)
}

pub fn resolve(objects: &[Object], defs: &Definitions<'_>, r: Ref) -> Ref {
    let s = &objects[r.0].symbols[r.1];
    if s.local() { r } else { defs.get(s.name).copied().unwrap_or(r) }
}
pub fn check_data_tls(objects: &[Object<'_>], a: Ref, b: Ref) -> Result<()> {
    let object = &objects[a.0];
    let (index, other) = (a.1, b);
    let (a, b) = (&object.symbols[index], &objects[b.0].symbols[b.1]);
    ensure!(
        a.kind != 1
            || (a.flags ^ b.flags) & 0x100 == 0
            || (a.undefined() && a.flags & 0x100 == 0 && b.flags & 0x100 != 0 && got_only(object, index))
            || (b.flags & 0x100 == 0 && may_be_tls(objects, other)),
        "TLS attribute mismatch for {}",
        a.name
    );
    Ok(())
}
/// Whether undefined data without the TLS flag stands for a thread-local
/// variable that other inputs declare. wasm-ld's `-r` drops the flag of a
/// symbol bitcode refers to, whose code reads the address from the GOT.
#[cold]
pub fn may_be_tls(objects: &[Object<'_>], r: Ref) -> bool {
    let object = &objects[r.0];
    let symbol = &object.symbols[r.1];
    symbol.kind == 1
        && symbol.undefined()
        && got_only(object, r.1)
        && (object.code.iter().chain(&object.data)).flat_map(|chunk| object.relocs(chunk).iter()).any(|relocation| {
            matches!(relocation.kind, 7 | 13) && relocation.symbol_index().is_some_and(|index| index.0 as usize == r.1)
        })
}
/// An unused, GOT-only or debug-only declaration carries no non-TLS address
/// use. (wasm-ld checks no undefined reference's TLS attribute.)
#[cold]
fn got_only(object: &Object<'_>, symbol: usize) -> bool {
    for chunk in object.code.iter().chain(&object.data).chain(&object.defined_globals) {
        for relocation in object.relocs(chunk).iter() {
            if relocation.symbol_index().is_some_and(|i| i.0 as usize == symbol) && !matches!(relocation.kind, 7 | 13) {
                return false;
            }
        }
    }
    true
}
pub fn function_type_index(objects: &[Object<'_>], r: Ref) -> Result<u32> {
    let o = &objects[r.0];
    let s = &o.symbols[r.1];
    ensure!(s.kind == 0, "{} is not a function", s.name);
    let index = s.index as usize;
    if index < o.imports.len() {
        Ok(o.imports[index].ty)
    } else {
        o.functions.get(index - o.imports.len()).copied().context("invalid function index")
    }
}
pub fn same_function_type(objects: &[Object<'_>], a: Ref, b: Ref) -> Result<bool> {
    Ok(objects[a.0].type_info.equivalent(
        function_type_index(objects, a)?,
        &objects[b.0].type_info,
        function_type_index(objects, b)?,
    ))
}

/// A function's signature as wasm-ld prints it, `(i32, f64) -> i64`: the
/// parameters and only the first result.
pub fn signature_text(objects: &[Object<'_>], r: Ref) -> Result<String> {
    let ty = objects[r.0].type_info.function(function_type_index(objects, r)?)?;
    let name = |&value: &u32| match value as u8 {
        0x7f => "i32",
        0x7e => "i64",
        0x7d => "f32",
        0x7c => "f64",
        0x7b => "v128",
        0x70 => "funcref",
        0x6f => "externref",
        0x69 => "exnref",
        _ => "otherref",
    };
    let params: Vec<_> = ty.params().iter().map(name).collect();
    let result = ty.results().first().map_or("void", name);
    Ok(format!("({}) -> {result}", params.join(", ")))
}

/// wasm-ld's "function signature mismatch" report for two symbols of
/// `name`, defined or not, each with its signature and object.
pub fn signature_mismatch(objects: &[Object<'_>], name: &str, a: Ref, b: Ref) -> Result<String> {
    Ok(format!(
        "function signature mismatch: {name}\n>>> defined as {} in {}\n>>> defined as {} in {}",
        signature_text(objects, a)?,
        member(&objects[a.0].name),
        signature_text(objects, b)?,
        member(&objects[b.0].name)
    ))
}

/// Where wasm-ld meets symbol `r`, as a key that orders symbols across
/// objects: by the objects finished by then (see [`Object::suspensions`]),
/// the outermost parse first, then symbol order.
pub fn encounter(objects: &[Object<'_>], (index, symbol): Ref) -> (usize, std::cmp::Reverse<usize>, usize) {
    let stops = &objects[index].suspensions;
    let done = stops.iter().find(|&&(trigger, _)| trigger >= symbol).map_or(index, |&(_, done)| done);
    (done, std::cmp::Reverse(index), symbol)
}
