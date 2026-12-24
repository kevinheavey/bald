//! Names that the command line or GNU ld's default script assigns.
use bald_input_name::NameHashKeys;
use bald_input_storage::LinkArena;
use bald_input_types::{GlobalId, SymbolValue};
use bald_resolve_types::{
    Definition, Global, GlobalValues, NameIndex, RANK_STRONG, RANK_UNDEF, StrongReference, intern_extra,
};

/// The GNU default script's unconditional assignments follow command-line
/// definitions. Keep their IDs so the final restore needs no name lookups.
pub struct DefaultBounds(Vec<GlobalId>);

pub fn default_bounds<'link>(
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    keys: &NameHashKeys,
    machine: u16,
) -> DefaultBounds {
    let mut ids = Vec::with_capacity(8);
    let [data_end, bss_start, image_end] = IMAGE_BOUNDS;
    assign_image_bounds(shards, globals, keys, (data_end, bss_start, image_end), &mut ids);
    assign_bounds(shards, globals, keys, target_bounds(machine), &mut ids);
    DefaultBounds(ids)
}

/// The names that `default_bounds` takes from the inputs.
pub fn bound_names(machine: u16) -> impl Iterator<Item = &'static [u8]> {
    IMAGE_BOUNDS.iter().chain(target_bounds(machine)).copied()
}

fn target_bounds(machine: u16) -> &'static [&'static [u8]] {
    match machine {
        40 | 183 => &ARM_BOUNDS,
        243 => &RISCV_BOUNDS,
        _ => &[],
    }
}

const IMAGE_BOUNDS: [&[u8]; 3] = [b"_edata", b"__bss_start", b"_end"];
const ARM_BOUNDS: [&[u8]; 4] = [b"__bss_start__", b"__bss_end__", b"_bss_end__", b"__end__"];
const RISCV_BOUNDS: [&[u8]; 4] = [b"__DATA_BEGIN__", b"__SDATA_BEGIN__", b"__BSS_END__", b"__global_pointer$"];

/// The bounds that every target has.
fn assign_image_bounds<'link>(
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    keys: &NameHashKeys,
    (data_end, bss_start, image_end): (&'link [u8], &'link [u8], &'link [u8]),
    ids: &mut Vec<GlobalId>,
) {
    ids.push(assign_bound(shards, globals, keys, data_end));
    ids.push(assign_bound(shards, globals, keys, bss_start));
    ids.push(assign_bound(shards, globals, keys, image_end));
}

fn assign_bounds<'link>(
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    keys: &NameHashKeys,
    names: &[&'link [u8]],
    ids: &mut Vec<GlobalId>,
) {
    for name in names {
        ids.push(assign_bound(shards, globals, keys, name));
    }
}

#[inline(always)]
fn assign_bound<'link>(
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    keys: &NameHashKeys,
    name: &'link [u8],
) -> GlobalId {
    let id = intern_extra(shards, globals, keys, name);
    define_by_linker(&mut globals[id.index()]);
    id
}

fn define_by_linker(global: &mut Global<'_>) {
    global.def = Definition::LinkerDefined;
    global.rank = RANK_STRONG;
}

impl DefaultBounds {
    /// Evaluate earlier aliases first, preserving their observations of an
    /// explicit definition, then install the default's final bound value.
    pub fn restore<'link>(self, globals: &mut [Global<'link>], aliases: &mut Vec<(&'link [u8], &'link [u8])>) {
        if !aliases.is_empty() {
            aliases.retain(|(name, _)| !self.0.iter().any(|id| globals[id.index()].name() == *name));
        }
        define_all(globals, &self.0);
    }
}

fn define_all(globals: &mut [Global<'_>], ids: &[GlobalId]) {
    for &id in ids {
        define_at(globals, id);
    }
}

#[inline(always)]
fn define_at(globals: &mut [Global<'_>], id: GlobalId) {
    define_by_linker(&mut globals[id.index()]);
}

/// Give each `--defsym NAME=NUMBER` its value, whatever the inputs define.
pub fn define_numbers<'link>(
    arena: &mut LinkArena<'_, 'link>,
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    values: &mut GlobalValues,
    keys: &NameHashKeys,
    numbers: &[(String, u64)],
) {
    for (name, value) in numbers {
        let (name, value) = (name.as_bytes(), *value);
        if name == b"." {
            continue;
        }
        let name = arena.aligned_copy(name);
        let id = intern_extra(shards, globals, keys, name);
        values.set(id, SymbolValue::resolved(value));
        let global = &mut globals[id.index()];
        global.def = Definition::Absolute { value, size: 0, sym_type: 0, version_name: false };
        global.rank = RANK_STRONG;
    }
}

/// A command-line undefined is a strong request even when its object references die.
pub fn force_names<'link>(
    arena: &mut LinkArena<'_, 'link>,
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    keys: &NameHashKeys,
    names: &[bald_script_name::Name],
) {
    for name in names {
        force_name(arena, shards, globals, keys, name.as_bytes());
    }
}

#[inline(always)]
fn force_name<'link>(
    arena: &mut LinkArena<'_, 'link>,
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    keys: &NameHashKeys,
    name: &[u8],
) {
    let name = arena.aligned_copy(name);
    let id = intern_extra(shards, globals, keys, name);
    force(&mut globals[id.index()]);
}

fn force(global: &mut Global<'_>) {
    if global.strong_ref().is_none() || global.rank == RANK_UNDEF {
        global.set_strong_ref(Some(StrongReference::Forced));
    }
}
