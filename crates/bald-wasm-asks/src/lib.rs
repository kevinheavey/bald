//! Which addresses live code and data can ask for. The functions without
//! messages are proved in `verification/aeneas/WasmAsksFound.lean`.
#![forbid(unsafe_code)]
use bald_wasm_object::object::{Chunk, Object};
use hashbrown::HashSet;

/// An object and one of its symbols.
type Ref = (usize, usize);
/// A live chunk, and the object that it is in.
pub type Live<'c, 'a> = (usize, &'c Chunk<'a>);

/// A relocation that the link cannot satisfy.
pub struct Refused {
    pub object: usize,
    pub kind: u8,
    /// The symbol that it names, in that object.
    pub symbol: usize,
}

/// The relocations for a whole address or table index that the linker does not
/// know and nobody can store in the field later, in order. In PIC output that
/// is each one, and otherwise those to what a loader supplies (`imported`).
/// There, an offset from the start of this module's table entries is none either.
pub fn unknown_addresses(
    objects: &[Object<'_>],
    chunks: &[Live<'_, '_>],
    pic: bool,
    imported: impl Fn(Ref) -> bool,
) -> Vec<Refused> {
    let mut refused = Vec::new();
    for &live in chunks {
        unknown_in(objects, live, pic, &imported, &mut refused);
    }
    refused
}

fn unknown_in(
    objects: &[Object<'_>],
    (object, chunk): Live<'_, '_>,
    pic: bool,
    imported: &impl Fn(Ref) -> bool,
    refused: &mut Vec<Refused>,
) {
    for r in objects[object].relocs(chunk) {
        let whole = matches!(r.kind, 1 | 3 | 4 | 14 | 15 | 18);
        if !whole && (pic || !matches!(r.kind, 12 | 24)) {
            continue;
        }
        let Some(index) = r.symbol_index() else { continue };
        let symbol = index.0 as usize;
        if pic || imported((object, symbol)) {
            refused.push(Refused { object, kind: r.kind, symbol });
        }
    }
}

/// Whether a function has an address in a field that only data can have.
pub fn words_in_code(objects: &[Object<'_>], code: &[Live<'_, '_>]) -> bool {
    for &live in code {
        if has_word(objects, live) {
            return true;
        }
    }
    false
}

fn has_word(objects: &[Object<'_>], (object, chunk): Live<'_, '_>) -> bool {
    for r in objects[object].relocs(chunk) {
        if matches!(r.kind, 2 | 5 | 16 | 19) {
            return true;
        }
    }
    false
}

/// Where a symbol is for PIC output.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reach {
    /// In this module, at a fixed distance from the rest of its data.
    Here,
    /// In shared memory, once for each thread.
    PerThread,
    /// Where the loader says, which may prefer another module's definition.
    Preempted,
    /// At no address in this module.
    Nowhere,
}
impl Reach {
    pub fn why(self) -> &'static str {
        match self {
            Self::Here => "is in this module",
            Self::PerThread => "each thread has at another address",
            Self::Preempted => "the loader may preempt",
            Self::Nowhere => "has no address in this module",
        }
    }
}

/// The symbols whose addresses PIC output takes from the loader, in the order
/// of their first use. A pointer that counts from its own place cannot, as it
/// has no runtime relocation: the first one to anything but `Here` is an error.
pub fn from_loader(
    objects: &[Object<'_>],
    chunks: &[Live<'_, '_>],
    resolve: impl Fn(Ref) -> Ref,
    reach: impl Fn(Ref) -> Reach,
) -> Result<Vec<Ref>, (usize, Ref)> {
    let mut found = Loaded { found: Vec::new(), seen: HashSet::new() };
    for &live in chunks {
        if let Some(target) = from_loader_in(objects, live, &resolve, &reach, &mut found) {
            return Err((live.0, target));
        }
    }
    Ok(found.found)
}

struct Loaded {
    found: Vec<Ref>,
    seen: HashSet<Ref>,
}

fn from_loader_in(
    objects: &[Object<'_>],
    (object, chunk): Live<'_, '_>,
    resolve: &impl Fn(Ref) -> Ref,
    reach: &impl Fn(Ref) -> Reach,
    loaded: &mut Loaded,
) -> Option<Ref> {
    for r in objects[object].relocs(chunk) {
        let relative = matches!(r.kind, 23 | 27);
        if !relative && !matches!(r.kind, 2 | 5 | 7 | 13 | 16 | 19) {
            continue;
        }
        let Some(index) = r.symbol_index() else { continue };
        let target = resolve((object, index.0 as usize));
        let reach = reach(target);
        if relative && reach != Reach::Here {
            return Some(target);
        }
        if reach == Reach::Preempted && loaded.seen.insert(target) {
            loaded.found.push(target);
        }
    }
    None
}
