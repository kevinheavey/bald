//! The names of data that the linker defines itself, unless an input does.
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_object::object::{Object, Symbol};
use bald_wasm_options::LinkerSymbol;
use hashbrown::HashMap;
use std::collections::BTreeSet;

/// What the linker defines itself.
#[derive(Default)]
pub(crate) struct Made<'a> {
    /// The names that no input defines.
    pub names: BTreeSet<String>,
    /// The section whose start or end has a name.
    pub bounds: HashMap<String, &'a str>,
}

impl Made<'_> {
    fn add(&mut self, name: &str, defs: &Definitions<'_>) {
        if !defs.contains_key(name) {
            self.names.insert(name.to_owned());
        }
    }
}

const FIXED: [LinkerSymbol; 10] = [
    LinkerSymbol::HeapBase,
    LinkerSymbol::HeapEnd,
    LinkerSymbol::DataEnd,
    LinkerSymbol::GlobalBase,
    LinkerSymbol::StackLow,
    LinkerSymbol::StackHigh,
    LinkerSymbol::DsoHandle,
    LinkerSymbol::FirstPageEnd,
    LinkerSymbol::RodataStart,
    LinkerSymbol::RodataEnd,
];

/// The names that the linker defines in this link. `defs` has the definitions of the inputs.
pub(crate) fn names<'a>(
    objects: &[Object<'a>],
    active: &[bool],
    (pic, shared): (bool, bool),
    defs: &Definitions<'a>,
) -> Made<'a> {
    let mut made = Made::default();
    for symbol in FIXED {
        if defines(symbol, pic, shared) {
            made.add(symbol.name(), defs);
        }
    }
    for section in bounded(objects, active) {
        for prefix in ["__start_", "__stop_"] {
            let name = [prefix, section].concat();
            made.add(&name, defs);
            made.bounds.insert(name, section);
        }
    }
    made
}

/// An object that defines these names. Layout gives them their addresses.
fn object<'a>(names: &BTreeSet<String>, retain: &dyn Fn(&str) -> &'a str) -> Object<'a> {
    let mut symbols = Vec::with_capacity(names.len());
    for name in names {
        // Hidden and absolute data.
        symbols.push(Symbol { kind: 1, flags: 0x204, index: 0, offset: 0, size: 0, alignment: 0, name: retain(name) });
    }
    Object { name: "<linker-defined symbols>".into(), symbols, ..Object::default() }
}

/// Add an object with these names behind the others, if there are any. It is active.
pub(crate) fn add<'a>(
    names: &BTreeSet<String>,
    (objects, active, defs): (&mut Vec<Object<'a>>, &mut Vec<bool>, &mut Definitions<'a>),
    retain: &dyn Fn(&str) -> &'a str,
) {
    if !names.is_empty() {
        let object = object(names, retain);
        define(defs, &object, objects.len());
        objects.push(object);
        active.push(true);
    }
}

/// Enter the definitions of an object that has one for each of its symbols.
fn define<'a>(defs: &mut Definitions<'a>, object: &Object<'a>, index: usize) {
    for (at, symbol) in object.symbols.iter().enumerate() {
        defs.insert(symbol.name, (index, at));
    }
}

/// Whether `symbol` has a meaning in this kind of output. PIC code finds its
/// heap and stack through the embedder, and a shared library's data ends
/// nowhere fixed. Current wasm-ld bounds the read-only data outside shared
/// libraries.
pub(crate) fn defines(symbol: LinkerSymbol, pic: bool, shared: bool) -> bool {
    use LinkerSymbol as L;
    match symbol {
        L::HeapBase | L::HeapEnd | L::StackLow | L::StackHigh | L::GlobalBase => !pic,
        L::DataEnd | L::RodataStart | L::RodataEnd => !shared,
        L::DsoHandle | L::FirstPageEnd => true,
    }
}

/// Whether C code can name the bounds of a section called `name`.
fn identifier(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes[0].is_ascii_digit() {
        return false;
    }
    for byte in bytes {
        if !byte.is_ascii_alphanumeric() && *byte != b'_' {
            return false;
        }
    }
    true
}

/// The input sections whose bounds have names, as often as they occur.
/// Thread-local inputs all go to `.tdata`, as in wasm-ld, so their input names
/// bound nothing.
pub(crate) fn bounded<'a>(objects: &[Object<'a>], active: &[bool]) -> Vec<&'a str> {
    let mut sections = Vec::new();
    for (object, active) in objects.iter().zip(active) {
        if *active {
            for (section, data) in object.data_names.iter().zip(&object.data) {
                if !data.tls && identifier(section) {
                    sections.push(*section);
                }
            }
        }
    }
    sections
}
