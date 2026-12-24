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
    let name = |&value: &u32| value_name(value);
    let params: Vec<_> = ty.params().iter().map(name).collect();
    let result = ty.results().first().map_or("void", name);
    Ok(format!("({}) -> {result}", params.join(", ")))
}
fn value_name(value: u32) -> &'static str {
    match value as u8 {
        0x7f => "i32",
        0x7e => "i64",
        0x7d => "f32",
        0x7c => "f64",
        0x7b => "v128",
        0x70 => "funcref",
        0x6f => "externref",
        0x69 => "exnref",
        _ => "otherref",
    }
}

/// wasm-ld's "function signature mismatch" report for two symbols of
/// `name`, defined or not, each with its signature and object.
pub fn signature_mismatch(objects: &[Object<'_>], name: &str, a: Ref, b: Ref) -> Result<String> {
    Ok(format!(
        "function signature mismatch: {name}\n>>> defined as {} in {}\n>>> defined as {} in {}",
        signature_text(objects, a)?,
        file(objects, a),
        signature_text(objects, b)?,
        file(objects, b)
    ))
}

/// The input file to name in a diagnostic about symbol `r`.
fn file<'a>(objects: &'a [Object<'_>], r: Ref) -> std::borrow::Cow<'a, str> {
    let object = &objects[r.0];
    member(object.origin(object.symbols[r.1].name))
}

/// Two inputs give one name symbols of different kinds or types: say which
/// inputs, the one wasm-ld meets first before the other.
#[cold]
fn mismatch(objects: &[Object<'_>], what: &str, a: Ref, b: Ref, text: impl Fn(Ref) -> String) -> anyhow::Error {
    let (a, b) = if encounter(objects, b) < encounter(objects, a) { (b, a) } else { (a, b) };
    anyhow::anyhow!(
        "{what} mismatch for {}\n>>> defined{} in {}\n>>> defined{} in {}",
        objects[a.0].symbols[a.1].name,
        text(a),
        file(objects, a),
        text(b),
        file(objects, b)
    )
}

#[cold]
pub fn kind_mismatch(objects: &[Object<'_>], a: Ref, b: Ref) -> anyhow::Error {
    mismatch(objects, "symbol kind", a, b, |r| {
        let kind = match objects[r.0].symbols[r.1].kind {
            0 => "a function",
            1 => "data",
            2 => "a global",
            4 => "a tag",
            5 => "a table",
            _ => "a section",
        };
        format!(" as {kind}")
    })
}

/// `what` (a global, say) has one type in `a` and another in `b`.
#[cold]
pub fn type_mismatch(objects: &[Object<'_>], what: &str, a: Ref, b: Ref) -> anyhow::Error {
    mismatch(objects, what, a, b, |r| {
        let object = &objects[r.0];
        let symbol = &object.symbols[r.1];
        if symbol.kind != 2 {
            return String::new();
        }
        let index = symbol.index as usize;
        let ty = match index.checked_sub(object.globals.len()) {
            None => object.globals[index].ty,
            Some(defined) => object.global_types[defined],
        };
        format!(" as {} {}", if ty & 0x100 == 0 { "const" } else { "var" }, value_name(ty))
    })
}

/// The undefined symbol `r` of `refs` has another type than the first
/// reference to its name, which chose the import.
#[cold]
pub fn import_mismatch(objects: &[Object<'_>], what: &str, refs: &[Ref], r: Ref) -> anyhow::Error {
    let symbol = |r: Ref| &objects[r.0].symbols[r.1];
    let same = |&other: &Ref| {
        let other = symbol(other);
        other.undefined() && other.kind == symbol(r).kind && other.name == symbol(r).name
    };
    type_mismatch(objects, what, refs.iter().copied().find(same).unwrap_or(r), r)
}

/// Where wasm-ld meets symbol `r`, as a key that orders symbols across
/// objects: by the objects finished by then (see [`Object::suspensions`]),
/// the outermost parse first, then symbol order.
pub fn encounter(objects: &[Object<'_>], (index, symbol): Ref) -> (usize, std::cmp::Reverse<usize>, usize) {
    let stops = &objects[index].suspensions;
    let done = stops.iter().find(|&&(trigger, _)| trigger >= symbol).map_or(index, |&(_, done)| done);
    (done, std::cmp::Reverse(index), symbol)
}
