//! `--defsym alias=target`: binding an alias to what its target resolved to.

pub mod explicit;
pub mod provides;

use bald_global_record::{Definition, RANK_STRONG, RANK_UNDEF, merge_visibility};
use bald_graph_components::Visit;
use bald_input_name::NameHashKeys;
use bald_input_storage::LinkStorage;
use bald_input_types::GlobalId;
use bald_resolve_name_rules::start_stop_target;
use bald_resolve_types::{NameIndex, intern_extra, lookup_gidx};
use rustc_hash::FxHashMap;

/// A definition borrowed from a `--just-symbols` ELF symbol table.
#[derive(Debug, PartialEq, Eq)]
pub struct JustSymbol {
    pub binding: u8,
    pub common: bool,
    pub name: Vec<u8>,
    pub value: u64,
    pub size: u64,
    pub sym_type: u8,
    pub visibility: u8,
    pub absolute: bool,
}

impl JustSymbol {
    pub fn version_node() -> Self {
        Self {
            binding: bald_elf_types::STB_GLOBAL,
            common: false,
            name: Vec::new(),
            value: 0,
            size: 0,
            sym_type: bald_elf_types::STT_OBJECT,
            visibility: 0,
            absolute: true,
        }
    }
}

/// The `--defsym alias=target` pairs, whether the link is `-r`, and
/// whether it gives commons their slots (`-d` under `-r`).
#[derive(Clone, Copy)]
pub struct DefsymAliases<'a> {
    pub aliases: &'a [(String, String)],
    pub relocatable: bool,
    pub allocate_common: bool,
    /// GNU aliases inherit target visibility. ld.lld aliases keep their own.
    pub inherit_visibility: bool,
}

/// Aliases of names the linker makes, as `(alias, target)`.
type LinkerAliases<'link> = Vec<(&'link [u8], &'link [u8])>;

/// The GNU default script's unconditional assignments follow command-line
/// definitions. Keep their IDs so the final restore needs no name lookups.
pub struct DefaultBounds(Vec<GlobalId>);

pub fn default_bounds<'link>(
    shards: &mut NameIndex<'_>,
    globals: &mut bald_global_record::table::GlobalTable<'link>,
    keys: &NameHashKeys,
    machine: u16,
) -> DefaultBounds {
    let mut names = vec![b"_edata".as_slice(), b"__bss_start", b"_end"];
    match machine {
        40 | 183 => names.extend([b"__bss_start__".as_slice(), b"__bss_end__", b"_bss_end__", b"__end__"]),
        243 => names.extend([b"__DATA_BEGIN__".as_slice(), b"__SDATA_BEGIN__", b"__BSS_END__", b"__global_pointer$"]),
        _ => {}
    }
    DefaultBounds(
        names
            .into_iter()
            .map(|name| {
                let id = intern_extra(shards, globals, keys, name);
                globals.at_mut(id.index()).set_def(Definition::LinkerDefined);
                globals.at_mut(id.index()).set_rank(RANK_STRONG);
                id
            })
            .collect(),
    )
}

impl DefaultBounds {
    /// Evaluate earlier aliases first, preserving their observations of an
    /// explicit definition, then install the default's final bound value.
    pub fn restore(self, globals: &mut bald_global_record::table::GlobalTable<'_>, aliases: &mut LinkerAliases<'_>) {
        aliases.retain(|(name, _)| !self.0.iter().any(|id| globals.at(id.index()).name() == *name));
        for id in self.0 {
            globals.at_mut(id.index()).set_def(Definition::LinkerDefined);
            globals.at_mut(id.index()).set_rank(RANK_STRONG);
        }
    }
}

/// Bind assigned targets before their users even if an input already defines
/// the target name. Merely retrying undefined targets captures the old input
/// definition and its visibility. The iterative walk is linear for chains and
/// does not consume the call stack. Seeded cycles retain assignment order;
/// GNU diagnoses an earlier forward use of an otherwise unseeded cycle.
fn alias_order(aliases: &[(String, String)]) -> (Vec<usize>, Vec<bool>) {
    if aliases.len() < 2 {
        return ((0..aliases.len()).collect(), vec![false; aliases.len()]);
    }
    // Repeated assignments use the script evaluator before resolution, so
    // each alias has exactly one assignment on this direct route.
    let by_name: FxHashMap<_, _> =
        aliases.iter().enumerate().map(|(index, (name, _))| (name.as_str(), index)).collect();
    let mut first_use = FxHashMap::default();
    for (index, (_, target)) in aliases.iter().enumerate() {
        first_use.entry(target.as_str()).or_insert(index);
    }
    let mut gnu_zeroable = vec![false; aliases.len()];
    let mut state = Visit::unseen_nodes(aliases.len());
    let mut path: Vec<usize> = Vec::new();
    let mut order = Vec::with_capacity(aliases.len());
    for start in 0..aliases.len() {
        let mut next = Some(start);
        while let Some(index) = next {
            match state[index] {
                Visit::Finished => break,
                Visit::OnPath => {
                    let at = path.iter().position(|&item| item == index).unwrap();
                    let cycle = &mut path[at..];
                    cycle.sort_unstable();
                    // GNU can seed a cycle with zero only before a forward user
                    // outside that cycle has required its still-undefined value.
                    let zeroable =
                        cycle.len() > 1 && cycle.iter().all(|&item| first_use[aliases[item].0.as_str()] >= cycle[0]);
                    for &item in cycle.iter() {
                        gnu_zeroable[item] = zeroable;
                        state[item] = Visit::Finished;
                        order.push(item);
                    }
                    path.truncate(at);
                    break;
                }
                Visit::Unseen => {}
            }
            state[index] = Visit::OnPath;
            path.push(index);
            next = by_name.get(aliases[index].1.as_str()).copied();
        }
        while let Some(index) = path.pop() {
            state[index] = Visit::Finished;
            order.push(index);
        }
    }
    (order, gnu_zeroable)
}

/// Resolve --defsym alias chains to a fixed point after all direct values are
/// installed. Unresolved and cyclic chains become stable diagnostics.
/// Returns the aliases of names the linker makes (see
/// `Resolution::linker_aliases`) and every alias's global, sorted.
pub fn resolve_defsym_aliases<'link>(
    storage: &'link LinkStorage,
    name_hash_keys: &NameHashKeys,
    DefsymAliases { aliases, relocatable, allocate_common, inherit_visibility }: DefsymAliases<'_>,
    shards: &mut NameIndex<'_>,
    globals: &mut bald_global_record::table::GlobalTable<'link>,
    start_stop_defined: &mut Vec<GlobalId>,
    errors: &mut Vec<bald_args_diagnostics::ResolveError>,
) -> (LinkerAliases<'link>, Vec<GlobalId>) {
    let mut linker_aliases = Vec::new();
    if aliases.is_empty() {
        return (linker_aliases, Vec::new());
    }
    let mut alias_ids = Vec::with_capacity(aliases.len());
    storage.with_arena(|arena| {
        for (alias, _) in aliases {
            let name = arena.aligned_copy(alias.as_bytes());
            intern_extra(shards, globals, name_hash_keys, name);
        }
        let (mut pending, gnu_zeroable) = alias_order(aliases);
        while !pending.is_empty() {
            let previous_len = pending.len();
            let mut unresolved = Vec::new();
            for index in pending {
                let (alias, target) = &aliases[index];
                let found = lookup_gidx(shards, name_hash_keys, target.as_bytes()).map(|target| {
                    let global = globals.at(target.index());
                    (global.def(), global.symbol_value(), global.rank(), global.visibility())
                });
                let Some((mut definition, mut value, mut rank, visibility)) = found else {
                    unresolved.push(index);
                    continue;
                };
                if rank == RANK_UNDEF
                    && (matches!(definition, Definition::WeakUndef | Definition::DeferredUndef)
                        || matches!(definition, Definition::Dynamic { source, .. }
                    if source == bald_global_record::DynamicSource::UNRESOLVED))
                {
                    if aliases.iter().any(|(assigned, _)| assigned == target)
                        && (!inherit_visibility || gnu_zeroable[index])
                    {
                        definition = Definition::Absolute { value: 0, size: 0, sym_type: 0, version_name: false };
                        value = bald_input_types::SymbolValue::resolved(0);
                        rank = RANK_STRONG;
                    } else {
                        unresolved.push(index);
                        continue;
                    }
                }
                let made = matches!(definition, Definition::LinkerDefined);
                let imported = matches!(definition, Definition::Dynamic { .. });
                // `-r` makes no symbols, so an alias of one names nothing
                // (GNU ld and lld refuse it).
                if rank == RANK_UNDEF && ((!made && !imported) || relocatable) {
                    unresolved.push(index);
                    continue;
                }
                // A COMMON gets its one slot at layout: an alias of it is
                // worth that address then, as an alias of a symbol the
                // linker makes is, rather than a second COMMON. Under `-r`
                // that slot exists only with `-d`.
                let common = (!relocatable || allocate_common) && matches!(definition, Definition::Common { .. });
                let name = arena.aligned_copy(alias.as_bytes());
                let index = intern_extra(shards, globals, name_hash_keys, name);
                alias_ids.push(index);
                if made || common || imported {
                    linker_aliases.push((name, arena.aligned_copy(target.as_bytes())));
                }
                let mut global = globals.at_mut(index.index());
                global.set_def(if common || imported { Definition::LinkerDefined } else { definition });
                if let Definition::Absolute { value, sym_type, .. } = global.def() {
                    // An alias inherits type and address, not the source's
                    // extent. Keep dynsym and symtab consistent.
                    global.set_def(Definition::Absolute { value, size: 0, sym_type, version_name: false });
                }
                global.set_symbol_value(value);
                global.set_rank(RANK_STRONG);
                if inherit_visibility {
                    global.set_visibility(merge_visibility(global.visibility(), visibility));
                }
                if matches!(definition, Definition::LinkerDefined) && start_stop_target(name).is_some() {
                    start_stop_defined.push(index);
                }
            }
            if unresolved.len() == previous_len {
                for index in unresolved {
                    let (alias, target) = &aliases[index];
                    let error = format!("--defsym {alias}={target}: target symbol `{target}` is undefined or cyclic");
                    errors.push(bald_args_diagnostics::ResolveError::other(error));
                }
                break;
            }
            pending = unresolved;
        }
    });
    alias_ids.sort_unstable();
    alias_ids.dedup();
    (linker_aliases, alias_ids)
}

/// Bind a `--just-symbols` name to `value`. Run as ld.lld it only fills a
/// name the link leaves undefined, as lld does. GNU ld reads it as a strong
/// definition: it replaces a weak or common one, and an `absolute` one (the
/// file's `SHN_ABS` symbol) beside a strong one is a multiple definition,
/// unless that one is absolute with the same value. Returns the error.
pub fn bind_just_symbol(
    mut global: bald_global_record::table::GlobalMut<'_, '_>,
    borrowed: &JustSymbol,
    files: &[bald_input_types::FileRef<'_>],
    gnu: bool,
) -> Option<String> {
    let (value, absolute) = (borrowed.value, borrowed.absolute);
    let replace = global.rank() == RANK_UNDEF || gnu && global.rank() < RANK_STRONG;
    if !replace {
        let Definition::Section(reference) = global.def() else {
            return None;
        };
        let file = &files[reference.file.index()];
        let symbol = &file.symbols[reference.sym.index()];
        let same = symbol.is_abs() && symbol.st_value == value;
        return (gnu && absolute && !same).then(|| {
            format!(
                "duplicate symbol: {} defined in both {} and a --just-symbols file",
                String::from_utf8_lossy(global.name()),
                file.name
            )
        });
    }
    let absolute =
        Definition::Absolute { value, size: borrowed.size, sym_type: borrowed.sym_type, version_name: false };
    global.set_resolution(absolute, bald_input_types::SymbolValue::resolved(value), RANK_STRONG);
    if borrowed.visibility != 0 {
        global.set_visibility(merge_visibility(global.visibility(), borrowed.visibility));
    }
    None
}

/// A command-line undefined is a strong request even when its object references die.
fn force_names<'link>(
    arena: &mut bald_input_storage::LinkArena<'_, 'link>,
    shards: &mut NameIndex<'_>,
    globals: &mut bald_global_record::table::GlobalTable<'link>,
    keys: &NameHashKeys,
    names: &[bald_script_name::Name],
) {
    for name in names {
        let name = arena.aligned_copy(name.as_bytes());
        let index = intern_extra(shards, globals, keys, name);
        let mut global = globals.at_mut(index.index());
        if global.strong_ref().is_none() || global.rank() == RANK_UNDEF {
            global.set_strong_ref(Some(bald_global_record::StrongReference::Forced));
        }
    }
}

/// GNU version nodes are absolute OBJECT symbols and obey explicit-definition rules.
fn version_nodes<'link>(
    arena: &mut bald_input_storage::LinkArena<'_, 'link>,
    keys: &NameHashKeys,
    shards: &mut NameIndex<'_>,
    globals: &mut bald_global_record::table::GlobalTable<'link>,
    nodes: &[bald_version_script::VersionNode],
    (files, duplicate_warnings): (&[bald_input_types::FileRef<'link>], Option<&bald_args_diagnostics::Diagnostics>),
    errors: &mut Vec<bald_args_diagnostics::ResolveError>,
) {
    for node in nodes {
        let Some(name) = &node.name else { continue };
        let name = arena.aligned_copy(name.as_slice());
        let index = intern_extra(shards, globals, keys, name);
        let mut global = globals.at_mut(index.index());
        let borrowed = JustSymbol::version_node();
        if let Some(error) = bind_just_symbol(global.reborrow(), &borrowed, files, true) {
            bald_args_diagnostics::report_duplicate(
                duplicate_warnings,
                errors,
                error.replace("a --just-symbols file", "the version script"),
                false,
            );
        } else if let Definition::Absolute { value, size, sym_type, .. } = global.def() {
            global.set_def(Definition::Absolute { value, size, sym_type, version_name: true });
        }
    }
}

/// GNU alias expressions require a definition even for a weak object reference.
/// LLD still permits a genuine weak-zero operand after dependency selection.
#[cold]
pub fn check_undefined_alias_target(
    files: &[bald_input_types::FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    id: GlobalId,
    lld: bool,
) -> anyhow::Result<()> {
    let global = resolution.globals.at(id.index());
    if !matches!(global.def(), Definition::WeakUndef) {
        return Ok(());
    }
    let weak_input = files.iter().enumerate().any(|(file, object)| {
        resolution.file_globals[file].iter().enumerate().any(|(local, &index)| {
            let symbol = &object.symbols[object.first_global + local];
            index == id && symbol.is_undef() && symbol.st_info >> 4 == bald_elf_types::STB_WEAK
        })
    });
    if !lld || !weak_input {
        return Err(bald_error::implementation::message(format!(
            "--defsym target `{}` is undefined",
            String::from_utf8_lossy(global.name())
        )));
    }
    Ok(())
}
