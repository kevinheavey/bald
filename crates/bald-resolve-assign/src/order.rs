//! The order in which names get their final definitions after the objects.
use crate::{BSS_START, DATA_END, IMAGE_END, assign_image_bounds, define_all, define_numbers, force_names};
use bald_input_name::NameHashKeys;
use bald_input_storage::LinkArena;
use bald_input_types::GlobalId;
use bald_resolve_types::{Global, GlobalValues, NameIndex};

/// What the command line says about names.
pub struct Plan<'a> {
    /// GNU ld's default script takes its bounds from the inputs.
    pub bounds: bool,
    /// `--defsym NAME=NUMBER`.
    pub numbers: &'a [(String, u64)],
    /// `-u`, `--require-defined` and the entry.
    pub forced: &'a [bald_script_name::Name],
}

/// The other steps. A static link without a script, libraries, versions,
/// `--just-symbols` and `--defsym NAME=SYMBOL` has nothing for them to do,
/// except for `bind`.
pub trait Others<'link> {
    /// The bounds that only some targets have.
    fn target_bounds(
        &mut self,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        ids: &mut Vec<GlobalId>,
    );
    fn before_numbers(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        values: &mut GlobalValues,
    );
    fn before_forced(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        values: &mut GlobalValues,
    );
    /// The last names are added here.
    fn after_forced(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        values: &mut GlobalValues,
    );
    /// Bind the names that nothing defines. The globals from `first` on are new.
    fn bind(&mut self, shards: &mut NameIndex<'link>, globals: &mut Vec<Global<'link>>, values: &mut GlobalValues);
    /// The aliases of the command line, which can define names in `bounds`.
    fn alias(
        &mut self,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        values: &mut GlobalValues,
        bounds: &[GlobalId],
    );
}

fn take_bounds<'link, O: Others<'link>>(
    shards: &mut NameIndex<'link>,
    globals: &mut Vec<Global<'link>>,
    keys: &NameHashKeys,
    wanted: bool,
    others: &mut O,
) -> Vec<GlobalId> {
    let mut bounds = Vec::new();
    if !wanted {
        return bounds;
    }
    assign_image_bounds(shards, globals, keys, (DATA_END, BSS_START, IMAGE_END), &mut bounds);
    others.target_bounds(shards, globals, &mut bounds);
    bounds
}

pub fn settle<'link, O: Others<'link>>(
    arena: &mut LinkArena<'_, 'link>,
    shards: &mut NameIndex<'link>,
    globals: &mut Vec<Global<'link>>,
    values: &mut GlobalValues,
    keys: &NameHashKeys,
    plan: &Plan<'_>,
    others: &mut O,
) {
    let bounds = take_bounds(shards, globals, keys, plan.bounds, others);
    others.before_numbers(arena, shards, globals, values);
    define_numbers(arena, shards, globals, values, keys, plan.numbers);
    others.before_forced(arena, shards, globals, values);
    force_names(arena, shards, globals, keys, plan.forced);
    others.after_forced(arena, shards, globals, values);
    others.bind(shards, globals, values);
    others.alias(shards, globals, values, &bounds);
    define_all(globals, &bounds);
}
