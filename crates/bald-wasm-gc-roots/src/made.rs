//! The names of data that the linker defines itself, unless an input does.
use bald_wasm_object::object::Object;
use bald_wasm_options::LinkerSymbol;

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
