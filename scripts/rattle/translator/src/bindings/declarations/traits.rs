//! Derives come from the compiler's expansion identity. Handwritten
//! implementations are candidates only until replay through rustc with
//! both consumer configurations and the original method fingerprints.
use super::*;

#[derive(Serialize)]
struct Method<'a> {
    rule: &'a str,
    fields: Vec<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    runtime_mir: Option<&'a str>,
}
type Methods<'a> = BTreeMap<&'a str, Method<'a>>;

#[derive(Default)]
pub(super) struct Inventory<'a>(BTreeMap<(&'a str, &'a str), Methods<'a>>);
impl<'a> Inventory<'a> {
    pub(super) fn parse(facts: &'a str) -> Result<Self> {
        let mut result = Self::default();
        for row in facts.lines().filter(|r| r.starts_with("record-trait\t")) {
            let cols = row.split('\t').collect::<Vec<_>>();
            let ["record-trait", path, name, kind, rule, fields, hash] = cols.as_slice() else {
                bail!("bad record trait evidence")
            };
            let reads = matches!((*kind, *rule), ("PartialEq", "compare") | ("Hash", "borrow" | "copy"));
            ensure!(reads != fields.is_empty(), "wrong field list for record trait");
            let fields = if reads { fields.split(',').collect() } else { vec![] };
            let runtime_mir = if *rule == "derive" || *rule == "marker" {
                ensure!(*hash == "-", "unexpected record method fingerprint");
                None
            } else {
                ensure!(hash.parse::<u128>()?.to_string() == *hash, "invalid record method fingerprint");
                Some(*hash)
            };
            let methods = result.0.entry((*path, *name)).or_default();
            ensure!(methods.insert(*kind, Method { rule, fields, runtime_mir }).is_none(), "duplicate record trait");
        }
        Ok(result)
    }
    pub(super) fn finish(self) -> Result<()> {
        ensure!(self.0.is_empty(), "trait without a matching type in this binding inventory");
        Ok(())
    }
    pub(super) fn attach(&mut self, path: &'a str, name: &'a str, entry: &mut Entry) -> Result<()> {
        let Some(methods) = self.0.remove(&(path, name)) else { return Ok(()) };
        ensure!(methods.contains_key("PartialEq") || !methods.contains_key("Eq"), "Eq without PartialEq");
        let fields = if entry.private_wrapper {
            &[][..]
        } else {
            entry.layout.as_ref().and_then(|l| l["fields"].as_array()).context("missing trait owner layout")?
        };
        let mut derives = vec![];
        let mut manual = String::new();
        for (&kind, method) in &methods {
            for field in &method.fields {
                let slot = fields.iter().find(|f| f["field"] == *field).context("record trait reads unknown field")?;
                ensure!(!callback(slot["type"].as_str().context("missing field type")?), "manual callback method");
            }
            match kind {
                "Debug" | "PartialEq" | "Eq" | "Hash" if method.rule == "derive" && !entry.private_wrapper => {
                    derives.push(kind)
                }
                _ => manual.push_str(&implementation(name, entry.private_wrapper, kind, method)?),
            }
        }
        entry.item.push_str(&manual);
        let mut proof = json!({"record_traits":methods});
        if !derives.is_empty() {
            if fields.iter().any(|f| f["type"].as_str().is_some_and(callback)) {
                proof["callback_item"] = format!("{}{}", entry.item, adapt_derives(name, &derives, fields)?).into();
            }
            entry.item.insert_str(0, &format!("#[derive({})]\n", derives.join(", ")));
        }
        entry.inline = Some(proof);
        Ok(())
    }
}

fn implementation(name: &str, wrapper: bool, kind: &str, method: &Method<'_>) -> Result<String> {
    let (generics, ty) = if wrapper {
        let bound = if kind == "Debug" { " + ::core::any::Any" } else { "" };
        (format!("<T: ::core::marker::Copy{bound}>"), format!("{name}<T>"))
    } else {
        (String::new(), name.to_owned())
    };
    let members = &method.fields;
    let body = match (kind, method.rule, wrapper) {
        ("Eq", "marker", _) => "".into(),
        ("PartialEq", "ignore", true) => "fn eq(&self, _: &Self) -> bool { true }".into(),
        ("Hash", "ignore", true) => "fn hash<H: ::core::hash::Hasher>(&self, _: &mut H) {}".into(),
        // The only concrete wrapper arguments admitted by records.rs are
        // fixed-size integers and arrays of them, all satisfying Any.
        ("Debug", "type_name", true) => format!(
            r#"fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{
    let full = ::core::any::type_name::<Self>();
    let pos = full.find("{name}").unwrap();
    f.pad(&full[pos..])
}}"#
        ),
        ("PartialEq", "compare", false) => {
            let tests =
                members.iter().map(|field| format!("self.{field} == other.{field}")).collect::<Vec<_>>().join(" && ");
            format!("fn eq(&self, other: &Self) -> bool {{ {tests} }}")
        }
        ("Hash", "copy" | "borrow", false) => {
            let copy = method.rule == "copy";
            let mut lets = String::new();
            let mut calls = String::new();
            for (i, field) in members.iter().enumerate() {
                let val = if copy {
                    lets.push_str(&format!("let v{i} = self.{field}; "));
                    format!("v{i}")
                } else {
                    format!("self.{field}")
                };
                calls.push_str(&format!("{val}.hash(state); "));
            }
            format!("fn hash<H: ::core::hash::Hasher>(&self, state: &mut H) {{ {lets}{calls}}}")
        }
        _ => bail!("unsupported record trait declaration {name} {kind} {}", method.rule),
    };
    let module = match kind {
        "Debug" => "fmt",
        "Hash" => "hash",
        _ => "cmp",
    };
    Ok(format!("\nimpl{generics} ::core::{module}::{kind} for {ty} {{ {body} }}"))
}

// Rattle has no Debug, equality or hashing for C function pointers.
// The data member keeps its exact ABI. Only the derive observes the
// code address. For Option, keep the discriminant as a separate input.
fn adapt_derives(name: &str, derives: &[&str], fields: &[Value]) -> Result<String> {
    let mut debug = format!("f.debug_struct(\"{name}\")");
    let mut eq = Vec::new();
    let mut hash = String::new();
    for field in fields {
        let id = field["field"].as_str().context("missing field")?;
        let ty = field["type"].as_str().context("missing field type")?;
        let value = |receiver: &str| {
            let access = format!("{receiver}.{id}");
            if !callback(ty) {
                return access;
            }
            let ptr = |v: &str| format!("unsafe {{ ::core::mem::transmute::<_, *const ()>({v}) }}");
            if ty.starts_with("::core::option::Option<") {
                format!("{access}.map(|p| {})", ptr("p"))
            } else {
                ptr(&access)
            }
        };
        let lhs = value("self");
        debug.push_str(&format!(".field(\"{id}\", &{lhs})"));
        // An unsafe block at the beginning of a Rust statement
        // would end the expression before its equality operator.
        eq.push(format!("({lhs}) == {}", value("other")));
        hash.push_str(&format!("::core::hash::Hash::hash(&{lhs}, state); "));
    }
    let mut out = String::new();
    for kind in derives {
        let item = match *kind {
            "Debug" => format!(
                "impl ::core::fmt::Debug for {name} {{ fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ {debug}.finish() }} }}"
            ),
            "Eq" => format!("impl ::core::cmp::Eq for {name} {{}}"),
            "PartialEq" => format!(
                "impl ::core::cmp::PartialEq for {name} {{ fn eq(&self, other: &Self) -> bool {{ {} }} }}",
                eq.join(" && ")
            ),
            "Hash" => format!(
                "impl ::core::hash::Hash for {name} {{ fn hash<H: ::core::hash::Hasher>(&self, state: &mut H) {{ {hash}}} }}"
            ),
            _ => bail!("unknown callback trait"),
        };
        out.push('\n');
        out.push_str(&item);
    }
    Ok(out)
}

fn callback_item(entry: &Entry) -> Option<&str> {
    entry.inline.as_ref()?["callback_item"].as_str()
}
pub(in crate::bindings) fn has_adapters(items: &Entries) -> bool {
    items.values().any(|e| callback_item(e).is_some())
}
pub(in crate::bindings) fn adapt(items: &Entries, mut text: String) -> Result<String> {
    for entry in items.values() {
        let Some(item) = callback_item(entry) else { continue };
        let indent = "    ".repeat(entry.modules.len());
        let block = |value: &str| value.lines().map(|line| format!("{indent}{line}\n")).collect::<String>();
        let original = block(&entry.item);
        ensure!(text.matches(&original).count() == 1, "missing or duplicated callback trait item");
        text = text.replacen(&original, &block(item), 1);
    }
    syn::parse_file(&text)?;
    Ok(text)
}

// In a .rt crate these trait paths are exported by Rattle's std.
// Keep the Rust metadata trial no_std where possible. The leading
// space selects only absolute paths emitted by the methods above,
// never e.g. a provider-defined crate::core::fmt module.
pub(in crate::bindings) fn dialect(mut code: String) -> String {
    for module in ["any", "cmp", "fmt", "hash"] {
        code = code.replace(&format!(" ::core::{module}::"), &format!(" ::std::{module}::"));
    }
    code
}
