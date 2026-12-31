//! Preserve complete signatures, signed constants, defining module paths
//! and root re-exports in a partial dependency.
use super::*;
use serde::Serialize;
mod arrays;
mod catalog;
mod inline;
pub(super) mod traits;
mod views;
pub(super) use catalog::{Catalog, conflicts};
pub(crate) use inline::Bodies;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub(super) struct Entry {
    modules: Vec<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    private_wrapper: bool,
    item: String,
    symbol: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    layout: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    inline: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    address: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    variadic: Option<Variadic>,
}
pub(super) type Entries = BTreeMap<String, Entry>;

// A consumer can call the same C function with different promoted
// arguments, both within a build and across cfg(test).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Shape {
    pub name: String,
    record: bool,
    promoted: Option<Vec<String>>,
}
pub(super) type Request = BTreeMap<Shape, Entry>;

// Names alone do not establish identity. Match a record's defining
// module, layout, field types, traits and item text in both inventories.
pub(super) fn common_records(left: &Request, right: &Request) -> BTreeSet<String> {
    left.iter().filter(|(k, v)| k.record && right.get(*k) == Some(*v)).map(|(k, _)| k.name.clone()).collect()
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct Variadic {
    fixed: usize,
    promoted: Vec<String>,
    rust_item: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    link_name: Option<String>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum View {
    Rust,
    Rattle,
}

fn identifier(name: &str) -> Result<()> {
    let parsed = syn::parse_str::<syn::Ident>(name)?;
    // The generated module uses these primitive names in signatures
    // and constant expressions. Do not let another declaration hide one.
    ensure!(
        name.is_ascii() && !name.starts_with("r#") && parsed == name && !integer(name),
        "invalid or shadowing declaration name"
    );
    Ok(())
}
fn integer(t: &str) -> bool {
    matches!(t, "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize")
}
// The leaf type must also be supported. In particular, reject a
// pointer to a pointer to a slice, a reference or an unknown record.
fn pointee(mut ty: &str) -> Option<&str> {
    let mut indirect = false;
    while let Some(inner) = ty.strip_prefix("*const ").or_else(|| ty.strip_prefix("*mut ")) {
        ty = inner;
        indirect = true;
    }
    indirect.then_some(ty)
}

fn scalar(t: &str) -> bool {
    integer(t) || pointee(t).is_some_and(|inner| integer(inner) || inner == "::core::ffi::c_void")
}

#[derive(Eq, PartialEq)]
enum RecordKind {
    Storage,
    Opaque,
}

fn record_pointer(t: &str, records: &BTreeMap<&str, RecordKind>) -> bool {
    pointee(t).and_then(|inner| inner.strip_prefix("crate::")).is_some_and(|name| records.contains_key(name))
}

// Return the integer layout required by the promoted shared reference.
fn atomic(t: &str) -> Option<&'static str> {
    let name = t.strip_prefix("&::core::sync::atomic::Atomic")?;
    match name {
        "I8" | "U8" => Some("u8"),
        "I16" | "U16" => Some("u16"),
        "I32" | "U32" => Some("u32"),
        "I64" | "U64" => Some("u64"),
        "Isize" | "Usize" => Some("usize"),
        _ => None,
    }
}

// References occur only in a C variadic tail. Retain the actual
// reference, including mutability and fixed array extent. Never turn
// a slice, pointer, or unsupported record into an integer buffer.
fn local_reference(ty: &str, records: &BTreeMap<&str, RecordKind>) -> bool {
    let Some(t) = ty.strip_prefix("&mut ").or_else(|| ty.strip_prefix('&')) else { return false };
    integer(t)
        || t.strip_prefix("crate::").is_some_and(|name| records.get(name) == Some(&RecordKind::Storage))
        || t.starts_with('[') && records::field_layout(t).is_ok_and(|layout| layout.size() != 0)
}

// Commas in an extern function's argument list belong to the type.
// The emitter also uses parentheses for unit and an opaque marker's tuple.
// Reject nested, unbalanced and empty elements before rendering the declaration.
fn elements(raw: &str) -> Result<Vec<&str>> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut inside = false;
    for (i, c) in raw.char_indices() {
        match c {
            '(' if !inside => inside = true,
            ')' if inside => inside = false,
            '(' | ')' => bail!("invalid function pointer parentheses"),
            ',' if !inside => {
                ensure!(start < i, "empty binding element");
                parts.push(&raw[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    ensure!(!inside && start < raw.len(), "incomplete binding element");
    parts.push(&raw[start..]);
    Ok(parts)
}

// Validate the exact closed spelling before placing it into Rust code.
// A callback's inputs and return cannot themselves be callbacks or
// references. Optional pointers use the actual core Option.
fn callback(ty: &str) -> bool {
    callback_inputs(ty, scalar)
}

fn callback_inputs(ty: &str, input: impl Fn(&str) -> bool) -> bool {
    let t = if let Some(inner) = ty.strip_prefix("::core::option::Option<") {
        let Some(inner) = inner.strip_suffix('>') else { return false };
        inner
    } else {
        ty
    };
    let t = t.strip_prefix("unsafe ").unwrap_or(t);
    let Some((args, result)) = t.strip_prefix("extern \"C\" fn(").and_then(|rest| rest.split_once(") -> ")) else {
        return false;
    };
    (args.is_empty() || args.split(',').all(input)) && (result == "()" || scalar(result))
}

fn check_callback(checks: &mut String, ty: &str) {
    for op in ["size_of", "align_of"] {
        checks.push_str(&format!(
            "\nconst _: () = assert!(::core::mem::{op}::<{ty}>() == ::core::mem::{op}::<usize>());\n"
        ));
    }
}

fn function(
    name: &str,
    args: &str,
    tail: Option<&str>,
    out: &str,
    records: &BTreeMap<&str, RecordKind>,
) -> Result<(String, Option<Variadic>)> {
    let mut params = Vec::new();
    let mut checks = String::new();
    if !args.is_empty() {
        for (index, ty) in elements(args)?.into_iter().enumerate() {
            if callback_inputs(ty, |arg| scalar(arg) || record_pointer(arg, records)) {
                check_callback(&mut checks, ty);
            } else {
                ensure!(scalar(ty) || record_pointer(ty, records), "unsupported C parameter {ty}");
            }
            params.push(format!("v{index}: {ty}"));
        }
    }
    ensure!(
        out == "()" || (out == "!" && tail.is_none()) || scalar(out) || record_pointer(out, records),
        "unsupported C return {out}"
    );
    let item = |args: &str| format!("unsafe extern \"C\" {{ pub fn {name}({args}) -> {out}; }}{checks}");
    let mut variadic = None;
    if let Some(tail) = tail {
        ensure!(!params.is_empty(), "expected a fixed C parameter");
        let fixed = params.len();
        let rust_item = item(&format!("{}, ...", params.join(", ")));
        let mut promoted = Vec::new();
        if !tail.is_empty() {
            for ty in tail.split(',') {
                ensure!(
                    matches!(ty, "i32" | "u32" | "i64" | "u64" | "isize" | "usize")
                        || ty.starts_with('*') && scalar(ty)
                        || record_pointer(ty, records)
                        || atomic(ty).is_some()
                        || local_reference(ty, records),
                    "unsupported variadic type {ty}"
                );
                promoted.push(ty.to_owned());
                params.push(format!("v{}: {ty}", params.len()));
            }
        }
        variadic = Some(Variadic { fixed, promoted, rust_item, link_name: None });
    }
    Ok((item(&params.join(", ")), variadic))
}

mod records;

pub(super) struct Evidence {
    pub private_calls: BTreeMap<String, Value>,
    pub exports: Vec<Value>,
    pub modules: Vec<Value>,
}

pub(super) fn demand(
    items: &mut Request,
    runtime: &Runtime,
    provider: &str,
    facts: &str,
    bodies: &Bodies,
) -> Result<Evidence> {
    // A single public re-export can precede many unsupported uses in the
    // same crate. Report the entire set before adding any declarations.
    let refusals = facts.lines().filter_map(|row| row.strip_prefix("unsupported\t")).collect::<BTreeSet<_>>();
    if !refusals.is_empty() {
        let reasons = refusals.into_iter().collect::<Vec<_>>();
        if let [why] = reasons.as_slice() {
            bail!("requires more than C declarations: {why}");
        }
        bail!("requires more than C declarations ({} distinct reasons): {}", reasons.len(), reasons.join(", "));
    }
    // These records must be in this inventory. Accepting a type supplied
    // by an unrelated user or just its test configuration would hide a
    // missing declaration in the compiler evidence.
    let definitions = records::inventory(facts)?;
    let mut traits = traits::Inventory::parse(facts)?;
    let records = definitions
        .iter()
        .map(|(&name, (_, layout))| {
            let kind = if layout["opaque_pointee"] == true { RecordKind::Opaque } else { RecordKind::Storage };
            (name, kind)
        })
        .collect();
    let arrays = arrays::fields(&definitions);
    let mut complete = false;
    let mut fixed = BTreeSet::new();
    let mut callees = BTreeMap::new();
    let mut exports = vec![];
    let mut modules = vec![];
    let mut names = BTreeSet::new();
    let mut declarations = BTreeSet::new();
    for row in facts.lines() {
        ensure!(!complete, "trailing binding evidence");
        let fields = row.split('\t').collect::<Vec<_>>();
        let mut address = None;
        let mut variadic = None;
        let mut inline = None;
        let (path, name, entry, symbol, layout) = match fields.as_slice() {
            ["record-trait", ..] => continue,
            ["provider-module", module, public] => {
                if !module.is_empty() {
                    for segment in module.split("::") {
                        identifier(segment)?;
                    }
                }
                identifier(public)?;
                ensure!(names.insert((*module, *public, true)), "ambiguous public module");
                modules.push(json!({"module":module,"name":public}));
                continue;
            }
            ["export", module, public, kind, path, target] => {
                if !module.is_empty() {
                    for segment in module.split("::") {
                        identifier(segment)?;
                    }
                }
                identifier(public)?;
                let ty = match *kind {
                    "alias" | "record" | "core-alias" => true,
                    "constant" | "sentinel" | "function" => false,
                    _ => bail!("unrecognized public export"),
                };
                ensure!(names.insert((*module, *public, ty)), "ambiguous public export");
                exports.push((*module, *public, *kind, *path, *target));
                continue;
            }
            ["view", ..] => {
                views::append(items, &definitions, &fields)?;
                continue;
            }
            ["private-call", path, symbol, digits] => {
                for segment in path.split("::") {
                    identifier(segment)?;
                }
                identifier(symbol)?;
                let calls = digits.parse::<usize>()?;
                ensure!(calls > 0 && calls.to_string() == *digits, "invalid private constant call count");
                let evidence = json!({"symbol":symbol,"calls":calls});
                ensure!(callees.insert((*path).to_owned(), evidence).is_none(), "duplicate private function constant");
                continue;
            }
            ["array", path, name, ..] => {
                let (item, proof) = arrays::definition(bodies, row, &arrays)?;
                inline = Some(proof);
                (*path, *name, item, None, None)
            }
            ["direct-call", path, name, ..] => {
                let (item, proof) = bodies.direct(row, facts)?;
                inline = Some(proof);
                (*path, *name, item, None, None)
            }
            ["inline", path, name, ..] => {
                let (item, proof) = bodies.definition(row)?;
                inline = Some(proof);
                (*path, *name, item, None, None)
            }
            ["function", path, name, args, out] => {
                fixed.insert(*name);
                let (item, _) = function(name, args, None, out, &records)?;
                (*path, *name, item, Some(runtime.symbol(name)?.clone()), None)
            }
            ["variadic", path, name, args, tail, out] => {
                let (item, original) = function(name, args, Some(tail), out, &records)?;
                variadic = original;
                (*path, *name, item, Some(runtime.symbol(name)?.clone()), None)
            }
            ["constant", path, name, ty, value] => {
                ensure!(integer(ty) && value.parse::<i128>()?.to_string() == *value, "invalid scalar constant");
                (*path, *name, format!("pub const {name}: {ty} = {value};"), None, None)
            }
            ["sentinel", path, name, ty, value] => {
                ensure!(scalar(ty) && ty.starts_with('*'), "expected a plain pointer sentinel");
                let (bits, expr) = match *value {
                    "0" => (0, "0usize"),
                    "18446744073709551615" => (u64::MAX, "(!0usize)"),
                    _ => bail!("non-sentinel pointer value"),
                };
                address = Some(bits);
                (*path, *name, format!("pub const {name}: {ty} = {expr} as {ty};"), None, None)
            }
            ["alias", path, name, ty] => {
                ensure!(scalar(ty), "unsupported C alias");
                (*path, *name, format!("pub type {name} = {ty};"), None, None)
            }
            ["core-alias", "", name, ty] => {
                ensure!(integer(ty) || *ty == "void", "unsupported core alias");
                ("", *name, format!("pub use ::core::ffi::{name};"), None, None)
            }
            ["wrapper", path, name] => {
                let item = format!(
                    "#[repr(transparent)]\n#[derive(Clone, Copy)]\npub(crate) struct {name}<T: ::core::marker::Copy>(::core::mem::MaybeUninit<T>);"
                );
                (*path, *name, item, None, None)
            }
            ["record", path, name, ..] => {
                let (item, layout) = definitions.get(*name).cloned().context("missing C record")?;
                (*path, *name, item, None, Some(layout))
            }
            ["complete", id] if *id == provider => {
                complete = true;
                continue;
            }
            _ => bail!("invalid binding evidence {row}"),
        };
        identifier(name)?;
        declarations.insert((fields[0], path, name));
        let modules = if path.is_empty() {
            vec![]
        } else {
            path.split("::")
                .map(|m| {
                    identifier(m)?;
                    Ok(m.to_owned())
                })
                .collect::<Result<_>>()?
        };
        let key = Shape {
            name: name.into(),
            record: layout.is_some(),
            promoted: variadic.as_ref().map(|v| v.promoted.clone()),
        };
        let private_wrapper = fields[0] == "wrapper";
        let mut entry = Entry { modules, private_wrapper, item: entry, symbol, layout, inline, address, variadic };
        if private_wrapper || entry.layout.is_some() {
            traits.attach(path, name, &mut entry)?;
        }
        if let Some(prior) = items.get(&key) {
            ensure!(*prior == entry, "inconsistent declaration of {name}");
        } else {
            items.insert(key, entry);
        }
    }
    ensure!(complete, "missing binding inventory");
    traits.finish()?;
    for callee in callees.values() {
        let symbol = callee["symbol"].as_str().context("missing private function target")?;
        ensure!(fixed.contains(symbol), "private pointer requires a fixed C declaration in this inventory");
    }
    let exports = exports
        .into_iter()
        .map(|(module, public, kind, path, target)| {
            ensure!(declarations.contains(&(kind, path, target)), "public export outside this inventory");
            Ok(json!({"module":module,"name":public,"kind":kind,"source_module":path,"source_name":target}))
        })
        .collect::<Result<_>>()?;
    Ok(Evidence { private_calls: callees, exports, modules })
}

pub(super) fn has_calls<K>(items: &BTreeMap<K, Entry>) -> bool {
    items.values().any(|e| e.symbol.is_some())
}

// These are the declarations whose complete meaning is checked by
// comparing the resolved scalar types and values. A pointer sentinel,
// record layout or callable needs separate evidence.
pub(super) fn scalars_only<K>(items: &BTreeMap<K, Entry>) -> bool {
    !items.is_empty() && items.values().all(|entry| entry.symbol.is_none() && simple(entry))
}

pub(super) fn requires_direct_edits(entries: &Request) -> bool {
    entries.values().any(|entry| entry.variadic.is_some() || entry.layout.as_ref().is_some_and(|l| l["packed"] == 1))
}

pub(super) fn simple(entry: &Entry) -> bool {
    entry.inline.is_none()
        && entry.layout.is_none()
        && !entry.private_wrapper
        && entry.variadic.is_none()
        && entry.address.is_none()
}

pub(super) fn reborrows(request: &Request) -> bool {
    request
        .values()
        .filter_map(|entry| entry.variadic.as_ref())
        .any(|call| call.promoted.iter().any(|ty| ty.starts_with('&')))
}

/// Stock Rattle cannot automatically prove a raw pointer constant. Keep
/// each real initializer and supply a proof of its actual MIR. The same
/// proof works for either mutability and any supported thin pointee.
pub(super) fn sentinel_proofs(id: &str, items: &Entries) -> Result<Option<String>> {
    if !items.values().any(|item| item.address.is_some()) {
        return Ok(None);
    }
    identifier(id)?;
    let template = include_str!("Sentinels.antt.in");
    let (header, rest) = template.split_once("-- All ones\n").context("missing sentinel proof")?;
    let (max, zero) = rest.split_once("-- Zero\n").context("missing null proof")?;
    let mut proof = header.replace("@crate@", id);
    for (name, entry) in items {
        let Some(address) = entry.address else { continue };
        let case = match address {
            0 => zero,
            u64::MAX => max,
            _ => bail!("unexpected pointer address"),
        };
        let goal = entry.modules.iter().chain([name]).cloned().collect::<Vec<_>>().join("-");
        proof.push_str(&case.replace("@name@", &goal));
    }
    Ok(Some(proof))
}

#[derive(Default)]
struct Module {
    children: BTreeMap<String, Self>,
    body: String,
}
impl Module {
    fn write(&self, out: &mut String, indent: &str) {
        for item in self.body.lines() {
            out.push_str(&format!("{indent}{item}\n"));
        }
        for (name, child) in &self.children {
            // The root must be able to re-export a nested declaration
            // without exposing the supplier's defining modules to users.
            let visibility = if indent.is_empty() { "" } else { "pub(crate) " };
            out.push_str(&format!("{indent}{visibility}mod {name} {{\n"));
            child.write(out, &format!("{indent}    "));
            out.push_str(&format!("{indent}}}\n"));
        }
    }
}

pub(super) fn pointer_assertions(items: &Entries) -> bool {
    items.values().any(|e| e.inline.as_ref().is_some_and(|i| i["pointer_assertions"] == true))
}

pub(super) fn packed_paths(id: &str, items: &Entries) -> BTreeMap<String, String> {
    items
        .iter()
        .filter_map(|(key, entry)| {
            if entry.layout.as_ref()?["packed"] != 1 {
                return None;
            }
            let path = std::iter::once(id)
                .chain(entry.modules.iter().map(String::as_str))
                .chain([catalog::source_name(key)])
                .collect::<Vec<_>>()
                .join("::");
            Some((key.clone(), path))
        })
        .collect()
}

pub(super) fn has_variadics(items: &Entries) -> bool {
    items.values().any(|entry| entry.variadic.is_some())
}

pub(super) fn render(items: &Entries, view: View) -> Result<String> {
    // The private trial of a scalar-only consumer must not borrow a
    // function from another package. Publication still requires a
    // checked runtime caller in the combined set.
    ensure!(has_calls(items) || scalars_only(items), "no foreign C function or scalar interface");
    let mut root = Module::default();
    let mut result = String::new();
    let mut atomics = BTreeSet::new();
    let mut exports = BTreeSet::new();
    for (key, entry) in items {
        let name = catalog::source_name(key);
        if let Some(call) = &entry.variadic {
            for ty in &call.promoted {
                if let Some(word) = atomic(ty)
                    && atomics.insert(ty)
                {
                    let ty = &ty[1..];
                    for op in ["size_of", "align_of"] {
                        result.push_str(&format!(
                            "const _: () = assert!(::core::mem::{op}::<{ty}>() == ::core::mem::{op}::<{word}>());\n"
                        ));
                    }
                }
            }
        }
        // One use imports both a type and a value from the same module.
        if !entry.private_wrapper && !entry.modules.is_empty() && exports.insert((&entry.modules, name)) {
            result.push_str(&format!("pub use crate::{}::{name};\n", entry.modules.join("::")));
        }
        let mut target = &mut root;
        for segment in &entry.modules {
            target = target.children.entry(segment.clone()).or_default();
        }
        let text = match (&entry.variadic, view) {
            (Some(call), View::Rust) => &call.rust_item,
            _ => &entry.item,
        };
        target.body.push_str(text);
        target.body.push('\n');
    }
    root.write(&mut result, "");
    syn::parse_file(&result)?;
    Ok(result)
}

#[test]
fn pointer_layers_keep_the_referenced_type_and_each_qualifier() -> Result<()> {
    let names = BTreeMap::from([("Row", RecordKind::Storage)]);
    let (item, variant) =
        function("pick", "*const *mut u16,*mut *const *mut crate::Row", None, "*const *mut crate::Row", &names)?;
    assert_eq!(
        item,
        "unsafe extern \"C\" { pub fn pick(v0: *const *mut u16, v1: *mut *const *mut crate::Row) -> *const *mut crate::Row; }"
    );
    assert!(variant.is_none());
    for ty in [
        "crate::Row",
        "*const *mut crate::Other",
        "*mut *mut crate::Row::field",
        "*const *mut [u8]",
        "*mut *const &u8",
        "*mut *mut bool",
        "*const mut u8",
        "*mut *const extern \"C\" fn()",
        "*mut *const ::other::c_void",
        "::core::ffi::c_void",
    ] {
        assert!(function("pick", ty, None, "()", &names).is_err(), "{ty}");
        assert!(function("pick", "u8", None, ty, &names).is_err(), "{ty}");
        assert!(function("pick", "u8", Some(ty), "()", &names).is_err(), "{ty}");
        assert!(records::inventory(&format!("record\t\tContainer\t8\t8\tp:{ty}:0")).is_err(), "{ty}");
    }
    records::inventory("record\t\tContainer\t8\t8\tp:*mut *const ::core::ffi::c_void:0")?;
    Ok(())
}
