//! A re-placing WebAssembly patch: relink an `--incremental` image whose
//! codegen units rustc repartitioned, keeping every function where it was.
//!
//! Moved functions keep their slots by name. Outgrown functions leave a
//! forwarding call behind. See "Relinks" in crates/bald-wasm/README.md.
mod dwarf;
pub mod pull;

use bald_wasm_object::object::{Object, Reloc};
use bald_wasm_replace_check::BindingStrength;
use bald_wasm_replace_check::indices::{BodyIndex, FunctionIndex, Placement, SegmentPlacement, TableSlot, TypeIndex};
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
    bodies: Vec<Option<Placement>>,
    segments: Vec<Option<SegmentPlacement>>,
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
    types: HashMap<(usize, u32), TypeIndex>,
    /// What the placed inputs define globally, once placed, each with
    /// whether a strong definition: these win over the old definitions,
    /// which are theirs if anyone's, but a weak one over none an
    /// unchanged input has ([`bind`]).
    functions: HashMap<String, (BodyIndex, BindingStrength)>,
    data: HashMap<String, (u64, BindingStrength)>,
    /// Types and table entries the patch adds, in order.
    new_types: Vec<Vec<u8>>,
    new_table: Vec<FunctionIndex>,
}

impl Resolver<'_, '_> {
    /// The output type of `object`'s type `ty`: one the image has, or a new
    /// one after them.
    fn type_index(&mut self, object: &Object<'_>, ty: u32) -> Result<TypeIndex, String> {
        bald_wasm_replace_check::type_index(&self.image.types, &mut self.new_types, object, ty).map(TypeIndex)
    }

    fn table_slot(&mut self, index: FunctionIndex) -> Result<TableSlot, String> {
        bald_wasm_replace_image::append::table_slot(self.image, &mut self.new_table, index)
    }
}

impl Resolver<'_, '_> {
    /// The output value of relocation `r` in `placing`, or why there is none.
    fn value(&mut self, oi: usize, placing: &Placing<'_>, r: &Reloc) -> Result<u64, String> {
        let object = &placing.object;
        let imports = self.image.import_count;
        let symbol = || object.symbols.get(r.index()).ok_or_else(|| String::from("a relocation names no symbol"));
        let function = |s: &bald_wasm_object::object::Symbol<'_>| -> Result<FunctionIndex, String> {
            let index = s.index as usize;
            // A weak definition is the link's only if no other wins over it;
            // a definition wins over an import.
            if s.undefined() || (s.weak() && !s.local()) {
                let kept =
                    || bald_wasm_replace_image::kept(&self.old.functions, &self.old.replaced, s.name).map(BodyIndex);
                if let Some(body) = bald_wasm_replace_check::binding(self.functions.get(s.name).copied(), kept) {
                    return Ok(body.function(imports));
                }
            }
            if s.undefined() {
                return match object.imports.get(index) {
                    Some(import) => self.image.imports.get(&(import.module, import.name)).copied().map(FunctionIndex),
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
                .map(|b| b.index().function(imports))
                .ok_or_else(|| format!("{} has no place yet", s.name))
        };
        let address = |s: &bald_wasm_object::object::Symbol<'_>| -> Result<u64, String> {
            if s.undefined() || (s.weak() && !s.local()) {
                let kept = || bald_wasm_replace_image::kept(&self.old.data, &self.old.replaced, s.name);
                if let Some(address) = bald_wasm_replace_check::binding(self.data.get(s.name).copied(), kept) {
                    return Ok(address);
                }
            }
            if s.undefined() {
                return Err(format!("{} is not data the link has", s.name));
            }
            let base = placing.segments.get(s.index as usize).copied().flatten().map(SegmentPlacement::base);
            base.map(|b| b + s.offset).ok_or_else(|| format!("{} has no address yet", s.name))
        };
        match r.kind {
            0 => Ok(u64::from(function(symbol()?)?.0)),
            1 | 2 => {
                let index = function(symbol()?)?;
                Ok(u64::from(self.table_slot(index)?.0))
            }
            3..=5 => Ok(address(symbol()?)?.wrapping_add_signed(r.addend) & 0xffff_ffff),
            6 => {
                let key = (oi, r.index);
                if let Some(&t) = self.types.get(&key) {
                    return Ok(u64::from(t.0));
                }
                let found = self.type_index(object, r.index)?;
                self.types.insert(key, found);
                Ok(u64::from(found.0))
            }
            7 | 13 => {
                let s = symbol()?;
                if s.local() {
                    return Err("a local global cannot be resolved by name".into());
                }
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
