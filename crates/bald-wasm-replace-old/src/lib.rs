//! Where the inputs a re-placing WebAssembly patch replaces had their
//! functions and data, as the state and image record them.
use bald_wasm_replace_image::Image;
use bald_wasm_replace_state::State;
pub mod calls;
pub mod features;
mod searched;
use bald_wasm_object::object::{Object, Symbol};
use bald_wasm_replace_check::binding;
use bald_wasm_replace_check::indices::BodyIndex;
use bald_wasm_replace_selection::BindingStrength;
use hashbrown::{HashMap, HashSet};

/// Where the inputs a patch replaces had their functions and data, and the
/// names the whole link defines.
pub struct Old<'s> {
    /// Global functions by name: the first live definition, for references.
    /// Definitions of one name are one item (rustc's generics in a unit and
    /// an upstream rlib alike), so any is the one a call means.
    pub functions: HashMap<&'s str, Option<(u32, usize)>>,
    pub data: HashMap<&'s str, Option<(u64, usize)>>,
    /// The replaced inputs' own global definitions, which their successors'
    /// take the places of.
    pub owned: HashMap<&'s str, u32>,
    pub owned_data: HashMap<&'s str, u64>,
    /// Local functions of the replaced inputs, by stable unit and name.
    pub locals: bald_wasm_replace_image::LocalFunctions<'s>,
    /// Local data of the replaced inputs, by name.
    pub local_data: HashMap<&'s str, Option<u64>>,
    /// Read-only constants of the replaced inputs, by their bytes.
    constants: HashMap<&'s [u8], u64>,
    /// The replaced inputs' named data, which successors may keep the places of.
    pub room: bald_wasm_replace_image::DataRoom,
    pub replaced: HashSet<usize>,
    state: &'s State,
    /// The names unchanged inputs refer to or define data by, found once a
    /// datum outgrows its place.
    held: std::cell::OnceCell<HashSet<&'s str>>,
    /// The full link's merged strings by their bytes, once a replaced input
    /// has one to place.
    pooled: std::cell::OnceCell<HashMap<&'s [u8], u64>>,
    searched: std::cell::RefCell<searched::Searched>,
}

/// Bytes can identify a replacement only for relocation-free read-only data.
#[repr(transparent)]
pub struct ReusableConstant<'a>(&'a [u8]);

impl<'a> ReusableConstant<'a> {
    pub fn of(object: &bald_wasm_object::object::Object<'a>, segment: usize) -> Option<Self> {
        let chunk = object.data.get(segment)?;
        (chunk.relocs.is_empty() && object.data_names.get(segment)?.starts_with(".rodata")).then_some(Self(chunk.bytes))
    }
}

impl<'s> Old<'s> {
    /// Leave out the placed weak definitions of `record` that the link binds
    /// elsewhere, as a full link's record does: a later patch must not take
    /// a copy that lost for the name's place. The placed inputs bound each
    /// name first (`functions`, `data`, as `bind` records them).
    pub fn leave_out_losers(
        &self,
        mut record: bald_wasm_replace_state::Object,
        functions: &HashMap<String, (BodyIndex, BindingStrength)>,
        data: &HashMap<String, (u64, BindingStrength)>,
    ) -> bald_wasm_replace_state::Object {
        let kept = |name: &str| bald_wasm_replace_image::kept(&self.functions, &self.replaced, name).map(BodyIndex);
        let function = |name: &str| binding(functions.get(name).copied(), || kept(name));
        let address = |name: &str| {
            binding(data.get(name).copied(), || bald_wasm_replace_image::kept(&self.data, &self.replaced, name))
        };
        let dead = &mut record.dead;
        let mut lost = |name: &str| {
            dead.push(name.to_owned());
            false
        };
        (record.functions)
            .retain(|f| f.local || !f.weak || function(&f.name) == Some(BodyIndex(f.body)) || lost(&f.name));
        (record.data).retain(|d| d.local || !d.weak || address(&d.name) == Some(d.address) || lost(&d.name));
        record
    }

    /// Bounded data stays where it was, or it would leave its `__start_` and
    /// `__stop_` bounds. If the output exports `__rodata_start` or
    /// `__rodata_end`, or an unchanged input refers to one, read-only data
    /// stays between them and other data outside, as in a full link.
    pub fn keep_bounds(
        &self,
        opts: &bald_wasm_options::Options,
        object: &Object<'_>,
        segments: &[Option<bald_wasm_replace_check::indices::SegmentPlacement>],
        want: &[bool],
    ) -> Result<(), String> {
        use bald_wasm_replace_check::indices::SegmentPlacement;
        let placed = || (0..segments.len()).filter(|&di| want[di]).map(|di| (object.data_names[di], di));
        let moved = |di: usize| !matches!(segments[di], Some(SegmentPlacement::Retained(_)));
        if let Some((name, _)) = placed().find(|&(name, di)| moved(di) && bald_wasm_replace_facts::bounded(name)) {
            return Err(format!("data in `{name}`, which the link bounds, moves"));
        }
        let Some((start, end)) = self.read_only(opts) else { return Ok(()) };
        for (name, di) in placed() {
            // The link's own strings stay where they are.
            let Some(segment) = segments[di].filter(|s| !matches!(s, SegmentPlacement::Existing(_))) else { continue };
            let (base, len) = (segment.base(), object.data[di].bytes.len() as u64);
            let (inside, apart) = (start <= base && base + len <= end, base + len <= start || end <= base);
            if len > 0 && !(if name.starts_with(".rodata") { inside } else { apart }) {
                return Err(format!(
                    "data in `{name}` crosses `__rodata_start` or `__rodata_end`, which the link uses"
                ));
            }
        }
        Ok(())
    }

    /// Where the read-only data lies, if anything outside the replaced inputs
    /// can tell. A replaced input that asks is not re-placed at all.
    fn read_only(&self, opts: &bald_wasm_options::Options) -> Option<(u64, u64)> {
        let bound = |name: &str| matches!(name, "__rodata_start" | "__rodata_end");
        let unchanged = || self.state.objects.iter().enumerate().filter(|(o, _)| !self.replaced.contains(o));
        let used = opts.export_all
            || opts.exports.iter().chain(&opts.export_if_defined).any(|name| bound(name))
            || unchanged().any(|(_, object)| object.uses.iter().any(|name| bound(name)));
        used.then(|| {
            let data = || self.state.objects.iter().flat_map(|o| &o.data).filter(|d| d.read_only);
            let start = data().map(|d| d.address).min().unwrap_or(0);
            (start, data().map(|d| d.address + d.size).max().unwrap_or(0))
        })
    }

    /// Whether a replaced input's global datum may leave its address: no
    /// unchanged input refers to its name or defines it, and no export of
    /// the output holds the address, nor do `__start_`/`__stop_` bound it.
    pub fn movable(&self, opts: &bald_wasm_options::Options, s: &Symbol<'_>, object: &Object<'_>) -> bool {
        let bounded = object.data_names.get(s.index as usize).is_some_and(|n| bald_wasm_replace_facts::bounded(n));
        let exported = bounded
            || s.flags & 0x20 != 0
            || opts.export_all
            || (opts.export_dynamic && s.flags & 4 == 0)
            || opts.exports.iter().chain(&opts.export_if_defined).any(|name| name == s.name);
        let held = self.held.get_or_init(|| {
            let unchanged = self.state.objects.iter().enumerate().filter(|(o, _)| !self.replaced.contains(o));
            let names = |(_, object): (usize, &'s bald_wasm_replace_state::Object)| {
                let defined = object.data.iter().filter(|d| !d.local).map(|d| d.name.as_str());
                object.uses.iter().map(String::as_str).chain(defined)
            };
            unchanged.flat_map(names).collect()
        });
        !s.local() && !exported && !held.contains(s.name)
    }

    /// Where the full link's merged strings already hold a relocation-free
    /// string segment's bytes, suitably aligned: a place no input owns, whose
    /// bytes stay until a full link, as a fresh link would merge it there.
    pub fn pooled(&self, image: &Image<'s>, object: &bald_wasm_object::object::Object<'_>, di: usize) -> Option<u64> {
        let chunk =
            object.data.get(di).filter(|c| c.relocs.is_empty() && object.data_strings.get(di) == Some(&true))?;
        let pooled = self.pooled.get_or_init(|| {
            let mut pooled = HashMap::new();
            for &(base, len) in &self.state.strings {
                let Some(bytes) = usize::try_from(len).ok().and_then(|len| image.data(base, len)) else { continue };
                let mut at = base;
                for string in bytes.split_inclusive(|&b| b == 0) {
                    pooled.entry(string).or_insert(at);
                    at += string.len() as u64;
                }
            }
            pooled
        });
        let at = *pooled.get(chunk.bytes)?;
        at.is_multiple_of(1 << chunk.alignment().min(32)).then_some(at)
    }

    /// Where a placed input's new segment `di` of `object`, `len` bytes at its
    /// alignment, goes: a replaced input's (`replaced`) in what the
    /// replaced inputs' old data left free, which no successor kept and no
    /// unchanged input holds, rewritten there; else in the memory room.
    pub fn place_new(
        &self,
        (memory, claimed): (&mut bald_wasm_room::DataExtent, &mut bald_wasm_replace_check::indices::Claimed),
        (replaced, object, di): (bool, &Object<'_>, usize),
        len: u64,
    ) -> Result<bald_wasm_replace_check::indices::SegmentPlacement, String> {
        use bald_wasm_replace_check::indices::SegmentPlacement;
        let align = object.data[di].alignment().min(32);
        // A bounded section's new data goes to the room, where the bounds
        // check sees that it moved, never into data left free inside them.
        let replaced = replaced && !object.data_names.get(di).is_some_and(|n| bald_wasm_replace_facts::bounded(n));
        if replaced && let Some(range) = self.searched.borrow_mut().claim(claimed, self.room.data(), 1 << align, len) {
            return Ok(SegmentPlacement::Retained(range));
        }
        let at = memory.reserve_aligned(align, len).ok_or("the memory room is used up")?;
        Ok(SegmentPlacement::New(at))
    }

    /// Exports and constructors name bodies by index: a function they name
    /// that changes linkage or unit takes no old slot, and the patch would
    /// leave them on its old body. Nor does it rewrite relocated non-debug
    /// custom sections. Returns `objects`.
    pub fn roots_keep_their_slots<'o>(&self, objects: Vec<&'o Object<'o>>) -> Result<Vec<&'o Object<'o>>, String> {
        let local: std::cell::LazyCell<HashSet<&str>, _> =
            std::cell::LazyCell::new(|| self.locals.keys().map(|&(_, name)| name).collect());
        for object in &objects {
            let relocated = |c: &&bald_wasm_object::object::Custom| !c.chunk.relocs.is_empty();
            if let Some(custom) = object.custom.iter().filter(relocated).find(|c| !c.name.starts_with(".debug_")) {
                return Err(format!("{}: custom section {} has relocations", object.name, custom.name));
            }
            let unit = bald_input_name::stable_input_name(&object.name);
            let constructors: HashSet<usize> = object.constructors.iter().map(|&(_, symbol)| symbol).collect();
            for (si, s) in object.symbols.iter().enumerate().filter(|(_, s)| s.kind == 0 && !s.undefined()) {
                if s.flags & 0x20 == 0 && !constructors.contains(&si) {
                    continue;
                }
                let slot = match s.local() {
                    true => bald_wasm_replace_image::find_local(&self.locals, &unit, s.name),
                    false => self.owned.get(s.name).copied(),
                };
                if slot.is_none() && (self.owned.contains_key(s.name) || local.contains(&s.name)) {
                    return Err(format!("{} leaves the slot the output names it by", s.name));
                }
            }
        }
        Ok(objects)
    }

    pub fn constant(&self, constant: ReusableConstant<'_>) -> Option<u64> {
        self.constants.get(constant.0).copied()
    }

    pub fn of(state: &'s State, replaced: &HashSet<&str>, image: &Image<'s>) -> Self {
        let mut old = Old {
            functions: HashMap::new(),
            data: HashMap::new(),
            owned: HashMap::new(),
            owned_data: HashMap::new(),
            locals: HashMap::new(),
            local_data: HashMap::new(),
            constants: HashMap::new(),
            room: Default::default(),
            replaced: HashSet::new(),
            state,
            held: Default::default(),
            pooled: Default::default(),
            searched: Default::default(),
        };
        let mut room = Vec::new();
        for (o, object) in state.objects.iter().enumerate() {
            let replacing = replaced.contains(object.name.as_str());
            if replacing {
                old.replaced.insert(o);
            }
            for f in &object.functions {
                if !f.local {
                    if !f.weak {
                        bald_wasm_replace_image::keep_first(
                            &mut old.functions,
                            &old.replaced,
                            f.name.as_str(),
                            (f.body, o),
                        );
                    }
                    if replacing && !f.weak {
                        old.owned.entry(f.name.as_str()).or_insert(f.body);
                    }
                } else if replacing {
                    bald_wasm_replace_image::record_local(&mut old.locals, &object.name, &f.name, f.body);
                }
            }
            for d in &object.data {
                if replacing {
                    room.push((d.address, d.size));
                }
                if !d.local {
                    if !d.weak {
                        bald_wasm_replace_image::keep_first(
                            &mut old.data,
                            &old.replaced,
                            d.name.as_str(),
                            (d.address, o),
                        );
                    }
                    if replacing && !d.weak {
                        old.owned_data.entry(d.name.as_str()).or_insert(d.address);
                    }
                } else if replacing {
                    bald_wasm_replace_image::unique(&mut old.local_data, d.name.as_str(), d.address);
                }
                if d.local && replacing && d.read_only {
                    let len = usize::try_from(d.size).unwrap_or(usize::MAX);
                    if let Some(bytes) = image.data(d.address, len).filter(|_| len > 0) {
                        old.constants.entry(bytes).or_insert(d.address);
                    }
                }
            }
        }
        // A full link's record keeps the weak copies that lost, at their own
        // places: a name binds to a strong definition where one is, as the
        // link bound it, and to the first weak one only where none is. So
        // does the place a re-placed definition keeps.
        for (o, object) in state.objects.iter().enumerate() {
            let replacing = old.replaced.contains(&o);
            for f in object.functions.iter().filter(|f| !f.local && f.weak) {
                bald_wasm_replace_image::keep_first(&mut old.functions, &old.replaced, f.name.as_str(), (f.body, o));
                if replacing {
                    old.owned.entry(f.name.as_str()).or_insert(f.body);
                }
            }
            for d in object.data.iter().filter(|d| !d.local && d.weak) {
                bald_wasm_replace_image::keep_first(&mut old.data, &old.replaced, d.name.as_str(), (d.address, o));
                if replacing {
                    old.owned_data.entry(d.name.as_str()).or_insert(d.address);
                }
            }
        }
        old.room = bald_wasm_replace_image::DataRoom::new(room);
        old
    }
}

/// A replaced input's placed segments but the merged strings it reuses,
/// which stay the link's: no input's place a later patch may reuse.
pub fn owned(
    segments: &[Option<bald_wasm_replace_check::indices::SegmentPlacement>],
) -> Vec<Option<bald_wasm_replace_check::indices::SegmentPlacement>> {
    use bald_wasm_replace_check::indices::SegmentPlacement;
    segments.iter().map(|s| s.filter(|s| !matches!(s, SegmentPlacement::Existing(_)))).collect()
}

#[test]
fn byte_matching_requires_a_relocation_free_constant() {
    use bald_wasm_object::object::{Chunk, Object};
    let mut object = Object { data: vec![Chunk::new(b"hello", 0)], data_names: vec![".data"], ..Object::default() };
    assert!(ReusableConstant::of(&object, 0).is_none());
    object.data_names[0] = ".rodata.str1.1";
    assert_eq!(ReusableConstant::of(&object, 0).unwrap().0, b"hello");
    object.data[0].relocs = 0..1;
    assert!(ReusableConstant::of(&object, 0).is_none());
}

/// A pulled object's chunks that keep the places its `record` gives them,
/// if it has one: (function bodies, data segments).
pub fn retained(
    record: Option<&bald_wasm_replace_state::Object>,
    object: &bald_wasm_object::object::Object<'_>,
) -> (
    Vec<Option<bald_wasm_replace_check::indices::Placement>>,
    Vec<Option<bald_wasm_replace_check::indices::SegmentPlacement>>,
) {
    use bald_wasm_replace_check::indices::{Placement, SegmentPlacement};
    let mut functions = HashMap::new();
    let mut data = HashMap::new();
    for f in record.iter().flat_map(|r| &r.functions) {
        bald_wasm_replace_image::unique(&mut functions, (f.name.as_str(), f.local), f.body);
    }
    for d in record.iter().flat_map(|r| &r.data) {
        bald_wasm_replace_image::unique(&mut data, (d.name.as_str(), d.local), d.address);
    }
    let mut bodies = vec![None; object.code.len()];
    let mut segments = vec![None; object.data.len()];
    for s in object.symbols.iter().filter(|s| !s.undefined() && !s.name.is_empty()) {
        match s.kind {
            0 => {
                let Some(ci) = (s.index as usize).checked_sub(object.imports.len()) else { continue };
                if let (Some(slot), Some(&Some(body))) = (bodies.get_mut(ci), functions.get(&(s.name, s.local()))) {
                    *slot = Some(Placement::Retained(BodyIndex(body)));
                }
            }
            1 => {
                if let (Some(slot), Some(&Some(at))) =
                    (segments.get_mut(s.index as usize), data.get(&(s.name, s.local())))
                {
                    *slot = Some(SegmentPlacement::Existing(at - s.offset));
                }
            }
            _ => {}
        }
    }
    (bodies, segments)
}
