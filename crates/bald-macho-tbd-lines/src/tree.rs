//! The libraries of a stub that is a tree of JSON values.

use crate::names::{runtime_name, symbol};
use crate::targets::{compare, exempt, has_platform};
use crate::{Keep, Library, Lists, Stub, Want};
use bald_macho_tbd_syntax::schema::SymbolKey;
use serde_json::Value;

fn string<'a>(value: &'a Value, key: &str) -> Option<&'a str> {
    value.get(key)?.as_str()
}

fn array<'a>(value: &'a Value, key: &str) -> Option<&'a Vec<Value>> {
    value.get(key)?.as_array()
}

/// The first record of a list has the one name or version that counts.
fn first<'a>(library: &'a Value, key: &str, item: &str) -> Option<&'a str> {
    string(array(library, key)?.first()?, item)
}

/// The packed version, which is 1.0 if there is none. The caller has refused wrong ones.
fn version(library: &Value, key: &str) -> u32 {
    let Some(text) = first(library, key, "version") else { return 0x1_0000 };
    bald_args_macho_numbers::parse_deployment_version(text).unwrap_or(0x1_0000)
}

/// Whether something for this target is for the link, which takes everything if it has no target.
fn wanted(name: &str, want: Option<&Want<'_>>, implicit: bool, install: &str) -> bool {
    let Some(want) = want else { return true };
    let found = compare(name, want, implicit);
    found.exact || (found.cpu && exempt(install))
}

/// Whether an entry is for the link. One without targets holds for all of the library's.
fn applies<const JSON: bool>(entry: &Value, want: Option<&Want<'_>>, implicit: bool, install: &str) -> bool {
    if !JSON && want.is_none() {
        return true;
    }
    let Some(targets) = array(entry, "targets") else { return JSON || entry.get("targets").is_none() };
    for target in targets {
        let applies = match target.as_str() {
            Some(name) => wanted(name, want, implicit, install) && (!JSON || want.is_none() || has_platform(name)),
            None => JSON,
        };
        if applies {
            return true;
        }
    }
    false
}

fn strings(value: &Value, key: &str, words: &mut Vec<String>) {
    let Some(items) = array(value, key) else { return };
    for item in items {
        if let Some(text) = item.as_str() {
            words.push(text.to_owned());
        }
    }
}

fn plain<K: Keep>(section: &Value, key: &str, keep: &K, lists: &mut Lists, kind: SymbolKey) {
    let Some(items) = array(section, key) else { return };
    for item in items {
        if let Some(name) = item.as_str() {
            symbol(name.as_bytes(), keep, lists, kind);
        }
    }
}

fn runtime<K: Keep>(section: &Value, key: &str, prefix: &[u8], keep: &K, exports: &mut Vec<Vec<u8>>) {
    let Some(items) = array(section, key) else { return };
    for item in items {
        if let Some(name) = item.as_str() {
            runtime_name(prefix, name.as_bytes(), keep, exports);
        }
    }
}

/// The names of a `data` or `text` record. The runtime names of Objective-C are built from what the source calls them.
fn symbols<K: Keep>(section: &Value, keep: &K, lists: &mut Lists) {
    plain(section, "global", keep, lists, SymbolKey::Symbols);
    plain(section, "thread_local", keep, lists, SymbolKey::Tls);
    if keep.runtime() {
        runtime(section, "objc_class", b"_OBJC_CLASS_$_", keep, &mut lists.exports);
        runtime(section, "objc_class", b"_OBJC_METACLASS_$_", keep, &mut lists.exports);
        runtime(section, "objc_eh_type", b"_OBJC_EHTYPE_$_", keep, &mut lists.exports);
        runtime(section, "objc_ivar", b"_OBJC_IVAR_$_", keep, &mut lists.exports);
    }
    plain(section, "weak", keep, lists, SymbolKey::Weak);
}

fn exports<const JSON: bool, K: Keep>(
    library: &Value,
    key: &str,
    want: Option<&Want<'_>>,
    implicit: bool,
    install: &str,
    keep: &K,
    lists: &mut Lists,
) {
    let Some(entries) = array(library, key) else { return };
    for entry in entries {
        if applies::<JSON>(entry, want, implicit, install) {
            if let Some(section) = entry.get("data") {
                symbols(section, keep, lists);
            }
            if let Some(section) = entry.get("text") {
                symbols(section, keep, lists);
            }
        }
    }
}

/// Add the clients that may link the library, whatever their target. Returns whether it names any.
fn clients(library: &Value, wanted: bool, names: &mut Vec<String>) -> bool {
    let mut limited = false;
    let Some(entries) = array(library, "allowable_clients") else { return false };
    for entry in entries {
        if let Some(targets) = array(entry, "targets")
            && targets.is_empty()
        {
            continue;
        }
        limited = true;
        if wanted {
            strings(entry, "clients", names);
        }
    }
    limited
}

/// Whether a library is for the link. One in YAML is if it lists no targets, and `JSON` needs them.
fn serves<const JSON: bool>(library: &Value, want: Option<&Want<'_>>, implicit: bool, install: &str) -> bool {
    let Some(targets) = array(library, "target_info") else { return !JSON };
    let mut live = want.is_none();
    for target in targets {
        if let Some(name) = string(target, "target") {
            live = live || wanted(name, want, implicit, install);
        }
    }
    live
}

/// Add the names of the libraries that this one passes on.
fn passes<const JSON: bool>(
    library: &Value,
    want: Option<&Want<'_>>,
    implicit: bool,
    install: &str,
    names: &mut Vec<String>,
) {
    let Some(entries) = array(library, "reexported_libraries") else { return };
    for entry in entries {
        if applies::<JSON>(entry, want, implicit, install) {
            strings(entry, "names", names);
        }
    }
}

/// The first umbrella for the target.
fn umbrella<const JSON: bool>(
    library: &Value,
    want: Option<&Want<'_>>,
    implicit: bool,
    install: &str,
) -> Option<String> {
    for entry in array(library, "parent_umbrellas")? {
        if applies::<JSON>(entry, want, implicit, install)
            && let Some(name) = string(entry, "umbrella")
        {
            return Some(name.to_owned());
        }
    }
    None
}

fn extension_unsafe(library: &Value) -> bool {
    let Some(flags) = array(library, "flags") else { return false };
    let Some(first) = flags.first() else { return false };
    let Some(attributes) = array(first, "attributes") else { return false };
    for attribute in attributes {
        if let Some(name) = attribute.as_str()
            && name == "not_app_extension_safe"
        {
            return true;
        }
    }
    false
}

/// Add what one library has. Returns whether it is for the link.
fn library<const JSON: bool, K: Keep>(stub: &mut Stub, value: &Value, want: Option<&Want<'_>>, keep: &K) -> bool {
    let root = stub.libraries.is_empty();
    let implicit = !root
        || match want {
            Some(want) => want.implicit,
            None => false,
        };
    let install = first(value, "install_names", "name").unwrap_or("");
    if !serves::<JSON>(value, want, implicit, install) {
        return false;
    }
    let (exports_at, weak_at) = (stub.lists.exports.len(), stub.lists.weak_exports.len());
    let (thread_at, reexported_at) = (stub.lists.thread_local_exports.len(), stub.lists.reexported.len());
    exports::<JSON, K>(value, "exported_symbols", want, implicit, install, keep, &mut stub.lists);
    exports::<JSON, K>(value, "reexported_symbols", want, implicit, install, keep, &mut stub.lists);
    passes::<JSON>(value, want, implicit, install, &mut stub.lists.reexported);
    let limited = clients(value, root, &mut stub.clients);
    if root {
        stub.umbrella = umbrella::<JSON>(value, want, implicit, install);
    }
    stub.libraries.push(Library {
        install_name: install.to_owned(),
        current_version: version(value, "current_versions"),
        compatibility_version: version(value, "compatibility_versions"),
        exports: exports_at,
        weak_exports: weak_at,
        thread_local_exports: thread_at,
        reexported: reexported_at,
        clients: limited,
        app_extension_unsafe: extension_unsafe(value),
    });
    true
}

/// Read the main library of a stub and those after it that are for the link. There is no result if the main one isn't.
/// `JSON` says that the stub was JSON, not YAML that another reader made into the same tree.
pub fn read<const JSON: bool, K: Keep>(root: &Value, want: Option<&Want<'_>>, keep: &K) -> Option<Stub> {
    let mut stub = Stub::default();
    if !library::<JSON, K>(&mut stub, root.get("main_library")?, want, keep) {
        return None;
    }
    if let Some(libraries) = array(root, "libraries") {
        for value in libraries {
            library::<JSON, K>(&mut stub, value, want, keep);
        }
    }
    Some(stub)
}
