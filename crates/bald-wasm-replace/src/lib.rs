//! A re-placing WebAssembly patch: relink an `--incremental` image whose
//! codegen units rustc repartitioned, keeping every function where it was.
//!
//! rustc moves functions between codegen units as an edit changes their
//! sizes, renaming the units, so a byte-identical patch rewrites most of the
//! module. This patch keeps each function's index and body slot by its
//! name: a moved function whose bytes are what its slot holds is left
//! alone, a changed one is written into its slot, or, if it outgrew it,
//! appended with its slot calling it; a new one is appended. Data keeps its
//! address by name, or, for rustc's renumbered read-only constants, by its
//! bytes. The module behaves as a full link of the same objects but for
//! indices and placements a program cannot observe; see
//! `crates/bald-wasm/README.md`, "Relinks".
mod dwarf;
pub mod pull;

use bald_wasm_object::object::{Object, Reloc};
use bald_wasm_replace_image::Image;
use bald_wasm_replace_old::Old;
use bald_wasm_replace_state::State;
use hashbrown::HashMap;

/// What the patch writes: (file offset, bytes), and the output's new size.
pub struct Plan {
    pub writes: Vec<(u64, Vec<u8>)>,
    pub size: u64,
    pub state: State,
}

/// One input the patch places: its functions' body ordinals and its data
/// segments' addresses, as found so far.
struct Placing<'a> {
    object: Object<'a>,
    bodies: Vec<Option<u32>>,
    segments: Vec<Option<u64>>,
    /// Bodies whose bytes are what their slots hold.
    same: Vec<bool>,
    /// For an unchanged input that defines something the patch comes to
    /// use (`pull`), its record in the state; its live chunks stay put.
    pulled: Option<pull::Pull>,
    /// The code and data chunks to place: all of a replaced input's.
    want: (Vec<bool>, Vec<bool>),
}

struct Resolver<'i, 'a> {
    image: &'i Image<'a>,
    old: &'i Old<'a>,
    types: HashMap<(usize, u32), u32>,
    /// What the placed inputs define globally, once placed, each with
    /// whether a strong definition: these win over the old definitions,
    /// which are theirs if anyone's, but a weak one over none an
    /// unchanged input has ([`bind`]).
    functions: HashMap<String, (u32, bool)>,
    data: HashMap<String, (u64, bool)>,
    /// Types and table entries the patch adds, in order.
    new_types: Vec<Vec<u8>>,
    new_table: Vec<u32>,
}

impl Resolver<'_, '_> {
    /// The output type of `object`'s type `ty`: one the image has, or a new
    /// one after them.
    fn type_index(&mut self, object: &Object<'_>, ty: u32) -> Result<u32, String> {
        bald_wasm_replace_check::type_index(&self.image.types, &mut self.new_types, object, ty)
    }

    fn table_slot(&mut self, index: u32) -> Result<u32, String> {
        bald_wasm_replace_image::append::table_slot(self.image, &mut self.new_table, index)
    }
}

/// Record a placed input's definition of `name`: the first, or a strong
/// one over a weak one, as the link binds the name.
fn bind<T>(map: &mut HashMap<String, (T, bool)>, name: &str, value: T, strong: bool) {
    match map.get_mut(name) {
        Some(had) if strong && !had.1 => *had = (value, true),
        Some(_) => {}
        None => {
            map.insert(name.to_owned(), (value, strong));
        }
    }
}

/// Where a global name binds: a placed strong definition, else an
/// unchanged input's, else a placed weak one. `None` for a name the link
/// does not define.
fn binding<T: Copy>(placed: Option<(T, bool)>, kept: impl FnOnce() -> Option<T>) -> Option<T> {
    match placed {
        Some((at, true)) => Some(at),
        _ => kept().or(placed.map(|(at, _)| at)),
    }
}

impl Resolver<'_, '_> {
    /// The output value of relocation `r` in `placing`, or why there is none.
    fn value(&mut self, oi: usize, placing: &Placing<'_>, r: &Reloc) -> Result<u64, String> {
        let object = &placing.object;
        let imports = self.image.import_count;
        let symbol = || object.symbols.get(r.index()).ok_or_else(|| String::from("a relocation names no symbol"));
        let function = |s: &bald_wasm_object::object::Symbol<'_>| -> Result<u32, String> {
            let index = s.index as usize;
            // A weak definition is the link's only if no other wins over it;
            // a definition wins over an import.
            if s.undefined() || (s.weak() && !s.local()) {
                let kept = || bald_wasm_replace_image::kept(&self.old.functions, &self.old.replaced, s.name);
                if let Some(body) = binding(self.functions.get(s.name).copied(), kept) {
                    return Ok(imports + body);
                }
            }
            if s.undefined() {
                return match object.imports.get(index) {
                    Some(import) => self.image.imports.get(&(import.module, import.name)).copied(),
                    None => None,
                }
                .ok_or_else(|| format!("{} is not a function the link has", s.name));
            }
            let ci = index.checked_sub(object.imports.len()).ok_or("an import is defined")?;
            placing
                .bodies
                .get(ci)
                .copied()
                .flatten()
                .map(|b| imports + b)
                .ok_or_else(|| format!("{} has no place yet", s.name))
        };
        let address = |s: &bald_wasm_object::object::Symbol<'_>| -> Result<u64, String> {
            if s.undefined() || (s.weak() && !s.local()) {
                let kept = || bald_wasm_replace_image::kept(&self.old.data, &self.old.replaced, s.name);
                if let Some(address) = binding(self.data.get(s.name).copied(), kept) {
                    return Ok(address);
                }
            }
            if s.undefined() {
                return Err(format!("{} is not data the link has", s.name));
            }
            let base = placing.segments.get(s.index as usize).copied().flatten();
            base.map(|b| b + s.offset).ok_or_else(|| format!("{} has no address yet", s.name))
        };
        match r.kind {
            0 => Ok(u64::from(function(symbol()?)?)),
            1 | 2 => {
                let index = function(symbol()?)?;
                Ok(u64::from(self.table_slot(index)?))
            }
            3..=5 => Ok(address(symbol()?)?.wrapping_add_signed(r.addend) & 0xffff_ffff),
            6 => {
                let key = (oi, r.index);
                if let Some(&t) = self.types.get(&key) {
                    return Ok(u64::from(t));
                }
                let found = self.type_index(object, r.index)?;
                self.types.insert(key, found);
                Ok(u64::from(found))
            }
            7 => {
                let s = symbol()?;
                self.image
                    .globals
                    .get(s.name)
                    .map(|&g| u64::from(g))
                    .ok_or_else(|| format!("{} is not a global the link has", s.name))
            }
            20 if symbol()?.name == "__indirect_function_table" => Ok(0),
            kind => Err(format!("relocation kind {kind} is not re-placed")),
        }
    }
}

pub mod plan;
