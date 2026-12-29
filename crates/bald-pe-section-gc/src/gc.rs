use crate::walk::Walk;
use anyhow::{Context, Result};
use bald_coff::CoffObject;
use bald_coff_index::External;
use bald_coff_index::SectionFamilies;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_comdat::Comdat;
use bald_pe_externals::referred::{Referred, note};
use bald_pe_names::names::{IdItem, NONE, NameMap};
use bald_pe_write_plan::collect_forced_symbols;
use bald_pe_write_types::InputSectionRef;
use bald_script_claim::AnyOfFile;
use bstr::ByteSlice;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy, Debug)]
pub struct GcOptions<'a> {
    pub script_sections: Option<&'a bald_script_sections::Sections>,
    pub command_absolute_values: &'a [u64],
    pub entry: &'a str,
    pub gnu_ld: bool,
    pub i386: bool,
    pub prefer_nonzero_weak: bool,
    pub msvc_weak: bool,
    pub retain_mingw_personalities: bool,
    /// Parsed exports with targets resolved to COFF spellings.
    pub exports: &'a [bald_pe_export_request::ExportRequest],
    pub export_all: bool,
    pub filter: bald_pe_auto_export::filter::AutoExportFilter<'a>,
    pub imports: &'a [bald_coff_archive::ShortImport],
    /// The name table the objects' name IDs refer to, if any.
    pub names: bald_coff::Names<'a>,
    /// An ARM64EC image: a live function keeps its entry thunk live.
    pub arm64ec: bool,
}

/// A definition's input identity survives GC; ICF supplies candidate IDs later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Definition {
    Section(InputSectionRef, u32),
    Absolute(u64),
    Common,
    Alternatives(usize),
}

/// The only definitions that can participate in ICF after collection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveDefinition {
    Section(InputSectionRef, u32),
    Absolute(u64),
}

impl Definition {
    fn section(self) -> Option<InputSectionRef> {
        match self {
            Self::Section(input, _) => Some(input),
            Self::Absolute(_) | Self::Common | Self::Alternatives(_) => None,
        }
    }
}

pub struct Definitions<'a> {
    /// By name ID, given the link's table.
    names: NameMap<'a, Definition>,
    alternatives: Vec<Vec<Definition>>,
    /// The symbols that the sections kept refer to; not in a GNU link, which
    /// keeps some that nothing reached.
    pub referred: Option<Referred>,
}
/// Each object's definitions in symbol order.
type Groups<'a> = Vec<Vec<IdItem<'a, Definition>>>;

impl<'a> Definitions<'a> {
    fn from_groups(par: &bald_par::Par, groups: Groups<'a>, table: bald_coff::Names<'a>) -> Self {
        let alternatives = bald_par::Mutex::new(Vec::<Vec<Definition>>::new());
        let merge = |old: &mut Definition, new: Definition| {
            if *old == new {
                return;
            }
            // Each name merges in input order. Keep only conflicting
            // histories: GC prefers the first section, whereas ICF prefers
            // the first surviving section or absolute, ignoring commons.
            alternatives.with(|alternatives| {
                if let Definition::Alternatives(index) = *old {
                    alternatives[index].push(new);
                } else {
                    let index = alternatives.len();
                    alternatives.push(vec![*old, new]);
                    *old = Definition::Alternatives(index);
                }
            });
        };
        let names = match table {
            Some(table) => NameMap::from_groups_merging(par, groups, table, merge),
            // Then no item has an ID, and each has its name.
            None => {
                let named: Vec<Vec<_>> =
                    groups.iter().map(|group| group.iter().map(|item| (item.name, item.value)).collect()).collect();
                NameMap::from_groups(par, &named, merge)
            }
        };
        Self { names, alternatives: alternatives.into_inner(), referred: None }
    }

    fn candidates<'s>(&'s self, definition: &'s Definition) -> &'s [Definition] {
        match definition {
            Definition::Alternatives(index) => &self.alternatives[*index],
            Definition::Section(..) | Definition::Absolute(_) | Definition::Common => std::slice::from_ref(definition),
        }
    }

    /// Forget the sections that define `name`.
    fn override_section(&mut self, name: &'a [u8]) {
        if self.names.contains_key(name) {
            self.names.insert(name, Definition::Common);
        }
    }

    fn section(&self, definition: &Definition) -> Option<InputSectionRef> {
        self.candidates(definition).iter().find_map(|definition| definition.section())
    }

    pub fn into_icf<T: Copy + Send + Sync>(
        self,
        par: &bald_par::Par,
        kept: &[Vec<bool>],
        map: impl Fn(LiveDefinition) -> T + Sync,
    ) -> bald_pe_names::names::NameMap<'a, T> {
        let Self { names, alternatives, .. } = self;
        names.filter_map(par, |definition: Definition| {
            let candidates = match &definition {
                Definition::Alternatives(index) => alternatives[*index].as_slice(),
                Definition::Section(..) | Definition::Absolute(_) | Definition::Common => {
                    std::slice::from_ref(&definition)
                }
            };
            Self::first_live(candidates, kept).map(&map)
        })
    }

    #[cfg(test)]
    fn icf(&self, name: &[u8], kept: &[Vec<bool>]) -> Option<LiveDefinition> {
        Self::first_live(self.candidates(self.names.get(name)?), kept)
    }

    fn first_live(candidates: &[Definition], kept: &[Vec<bool>]) -> Option<LiveDefinition> {
        let mut absolute = None;
        for &candidate in candidates {
            match candidate {
                Definition::Section(input, value) => {
                    if kept[input.object().index()][input.section().index()] {
                        return Some(LiveDefinition::Section(input, value));
                    }
                }
                Definition::Absolute(value) => {
                    absolute.get_or_insert(LiveDefinition::Absolute(value));
                }
                Definition::Common | Definition::Alternatives(_) => {}
            }
        }
        absolute
    }
}

pub fn retain_reachable<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<Comdat>>],
    kept: &mut [Vec<bool>],
    options: GcOptions<'a>,
    phase: &mut dyn FnMut(&str),
) -> Result<Definitions<'a>> {
    // COMDAT selection propagates winners to associative metadata too.
    // Debug records must never keep code or data alive through their
    // relocations. Kept DWARF stays as selected, as GNU ld keeps debug
    // sections whatever it collects.
    let gnu_ld = options.gnu_ld;
    let dwarf: Vec<InputSectionRef> = par
        .iter_mut(&mut *kept)
        .zip(objects)
        .enumerate()
        .flat_map_iter(|(oi, (selected, object))| {
            let unwinds = !gnu_ld && object.has_sections(SectionFamilies::EH_FRAME);
            selected.iter_mut().enumerate().filter_map(move |(index, selected)| {
                // lld-link's isDWARF() counts `.eh_frame` too: kept, but no root.
                let unwind = unwinds && *selected && object.section_name_at(index) == b".eh_frame";
                let dwarf = *selected && object.is_kept_dwarf(index) || unwind;
                *selected &= !object.is_droppable_section(index) && !unwind;
                dwarf.then(|| InputSectionRef::from_indices_unchecked(oi, index))
            })
        })
        .collect();
    let scanned: Vec<Result<_>> = par
        .iter(objects)
        .enumerate()
        .map(|(oi, object)| {
            let ids = options.names.and_then(|names| object.name_ids(names.table()));
            let id = |index: usize| ids.and_then(|ids| ids.get(index)).copied().unwrap_or(NONE);
            let mut definitions = Vec::new();
            let mut weak = Vec::new();
            let named = |external: &External| {
                let id = id(external.index as usize);
                IdItem { name: if id == NONE { object.symbol_name_of(external.index) } else { b"" }, id, value: () }
            };
            for external in object.externals() {
                let value = if let Some(si) = external.section() {
                    let kept = *kept[oi].get(si).context("COFF definition names a missing input section")?;
                    if !kept || roles[oi][si].is_some_and(|role| role.replaces(object, external.index as usize)) {
                        continue;
                    }
                    Definition::Section(InputSectionRef::from_indices_unchecked(oi, si), external.value)
                } else if external.is_reference() {
                    continue;
                } else if external.section_number != -1 {
                    // Absolute/common definitions stop an alternate-name chain.
                    Definition::Common
                } else if oi == 0 && bald_coff_types::SyntheticObject::Defsym.is(&object.name) {
                    let wide = options.command_absolute_values.get(external.index as usize).copied();
                    Definition::Absolute(wide.unwrap_or(u64::from(external.value)))
                } else {
                    Definition::Absolute(u64::from(external.value))
                };
                let IdItem { name, id, value: () } = named(external);
                definitions.push(IdItem { name, id, value });
            }
            for &index in &object.symbol_index().weaks {
                if let Some(alias) = bald_pe_weak::Alias::at(object, oi, index as usize)? {
                    weak.push(alias);
                }
            }
            Ok((definitions, weak))
        })
        .collect();
    let mut definition_groups = Vec::with_capacity(objects.len());
    let alternate_list = bald_coff_distinct_directives::alternate_names(par, objects)?;
    let mut choices = bald_pe_weak::Selection::for_link(options.gnu_ld, options.prefer_nonzero_weak, options.msvc_weak);
    let mut aliases = Vec::with_capacity(objects.len());
    for scanned in scanned {
        let (definitions, weak) = scanned?;
        definition_groups.push(definitions);
        aliases.push(weak);
    }
    // One worker takes the aliases, in order.
    let (_, mut definitions) = par.join(
        |par| choices.insert_groups::<false>(par, objects, aliases, options.prefer_nonzero_weak, options.imports),
        |par| Definitions::from_groups(par, definition_groups, options.names),
    );
    if !options.gnu_ld {
        let resolved = std::cell::OnceCell::new();
        let resolved = |name: &[u8]| {
            name == b"__ImageBase"
                || definitions.names.contains_key(name)
                || resolved
                    .get_or_init(|| {
                        let mut names: FxHashSet<Vec<u8>> = FxHashSet::default();
                        for import in options.imports {
                            names.insert([b"__imp_", import.name.as_slice()].concat());
                            if import.import_type == bald_coff_archive::IMPORT_TYPE_CODE {
                                names.insert(import.name.to_vec());
                            }
                        }
                        names
                    })
                    .contains(name)
        };
        choices.ec_alternates(objects, &alternate_list, resolved);
        choices.stop_anti_chains(&mut Vec::new(), resolved);
    }
    let mut weak = choices.names;
    for (name, function) in bald_pe_arm64ec_aliases::x64_aliases(objects) {
        weak.entry(name).or_insert(function);
    }
    let mut local_weak = Vec::new();
    for alias in choices.local {
        let fallback = &objects[alias.object].symbols.at(alias.target.index());
        if fallback.section_number > 0 && fallback.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
            let si = fallback.section_number as usize - 1;
            if kept[alias.object].get(si) == Some(&true) {
                local_weak.push((
                    alias.name,
                    Definition::Section(InputSectionRef::from_indices_unchecked(alias.object, si), fallback.value),
                ));
            }
        }
    }
    for (name, definition) in local_weak {
        definitions.names.insert_if_absent(name, definition);
    }
    // GNU ld's script defines the runtime lists itself: a reference never
    // reaches an archive's fallback copy (libgcc's `.bss` __CTOR_LIST__).
    for name in [b"__CTOR_LIST__".as_slice(), b"___CTOR_LIST__", b"__DTOR_LIST__", b"___DTOR_LIST__"] {
        let assigned = |s: &bald_script_sections::Sections| {
            s.effective_assignments().any(|a| !a.provide && a.name.as_bytes() == name)
        };
        if options.gnu_ld && options.script_sections.is_none_or(assigned) {
            definitions.names.remove(name);
        }
    }
    if options.gnu_ld {
        // What `--defsym` or a script assigns, no input defines. An
        // expression that reads the name may still mean the input's value.
        if let Some(script) = options.script_sections {
            let read = script.refs(|read, names| read.extraction_refs(names, true));
            let read: FxHashSet<&[u8]> = read.into_iter().collect();
            for assign in script.effective_assignments().filter(|a| !a.provide) {
                if !read.contains(assign.name.as_bytes()) {
                    definitions.override_section(assign.name.as_bytes());
                }
            }
        }
        if let Some(command) = objects.first().filter(|o| bald_coff_types::SyntheticObject::Defsym.is(&o.name)) {
            for external in command.externals().iter().filter(|external| external.section_number == -1) {
                definitions.override_section(command.symbol_name_of(external.index));
            }
        }
    }
    let mut alternate: FxHashMap<_, _> = alternate_list.into_iter().collect();
    let mut imports = FxHashMap::default();
    for import in options.imports {
        *imports.entry(import.name.as_bytes()).or_insert(false) |=
            import.import_type != bald_coff_archive::IMPORT_TYPE_DATA;
    }
    if options.arm64ec {
        let ec = options.imports.iter().map(|import| (import.name.as_slice(), import.import_type));
        bald_pe_arm64ec_imports::drop_shadowed_aliases(ec, &mut weak, &mut Vec::new());
    }
    if !options.gnu_ld {
        // lld-link applies no pair whose target nothing defines, which
        // leaves `__imp_X` a local import.
        let known = |name: &[u8]| {
            let import = name.strip_prefix(b"__imp_").unwrap_or(name);
            definitions.names.contains_key(name) || weak.contains_key(name) || imports.contains_key(import)
        };
        drop_dead_pointers(&mut alternate, known);
    }
    let table = options.names;
    let symbol_ids = objects.iter().map(|o| table.and_then(|table| o.name_ids(table.table()))).collect();
    let bindings = Bindings { definitions, weak, alternate, imports, symbol_ids, ends: Default::default() };

    phase("pe-gc-bindings");
    let names = table.map_or(0, |table| table.count());
    let walk = Walk::new(par, objects, kept, roles, &bindings, names);
    let kept_inputs = options.script_sections.map(|script| {
        let specs = script.commands().iter().flat_map(bald_script_sections::Command::input_specs);
        bald_script_claim::AnySpec::new(specs.filter(|spec| spec.keep).collect())
    });
    let is_root = |kept: Option<&AnyOfFile>, oi: usize, si: usize, role: &Option<Comdat>| {
        let object = &objects[oi];
        kept.is_some_and(|specs| specs.matches(object.section_name_at(si), 0))
            || if options.gnu_ld {
                bald_pe_gnu_reach::keep::section(
                    object.section_name_at(si),
                    options.script_sections.is_some_and(|s| s.insert().is_none() && !s.default_precedes),
                )
            } else {
                role.is_none()
            }
    };
    let mut work: Vec<InputSectionRef> = par
        .into_iter(0..objects.len())
        .flat_map_iter(|oi| {
            let sections = kept[oi].iter().zip(&roles[oi]).enumerate();
            let is_root = &is_root;
            let object = &objects[oi];
            let specs = kept_inputs.as_ref().map(|specs| specs.of_file(object.origin.source(&object.name)));
            sections
                .filter(move |&(si, (&kept, role))| kept && is_root(specs.as_ref(), oi, si, role))
                .map(move |(si, _)| InputSectionRef::from_indices_unchecked(oi, si))
        })
        .collect();
    par.iter(&work).for_each(|&root| _ = walk.reach(root));
    let enqueue = |target: InputSectionRef, work: &mut Vec<InputSectionRef>| {
        if walk.reach(target) {
            work.push(target);
        }
    };
    // The i386 spellings carry one more underscore.
    let fixed: [&[u8]; 3] = [
        options.entry.as_bytes(),
        if options.i386 { b"__tls_used" } else { b"_tls_used" },
        if options.i386 { b"__load_config_used" } else { b"_load_config_used" },
    ];
    let personalities: &[&[u8]] = if options.retain_mingw_personalities {
        if options.i386 {
            &[b"___gxx_personality_v0", b"___gcc_personality_v0", b"_rust_eh_personality"]
        } else {
            &[b"__gxx_personality_v0", b"__gcc_personality_v0", b"rust_eh_personality"]
        }
    } else {
        &[]
    };
    let scripted = options.script_sections.map(|script| script.refs(|read, names| read.extraction_refs(names, true)));
    let named = personalities.iter().copied().chain(scripted.into_iter().flatten());
    for name in fixed.into_iter().chain(collect_forced_symbols(objects, options.gnu_ld)?).chain(named) {
        if let Some(target) = bindings.resolve(name) {
            enqueue(target, &mut work);
        }
    }
    for export in options.exports {
        if !export.is_forwarder()
            && let Some(target) = bindings.resolve(export.target_name().as_bytes())
        {
            enqueue(target, &mut work);
        }
    }
    if options.export_all && !options.filter.is_empty() {
        for object in objects {
            for (index, symbol) in object.symbols.iter().enumerate() {
                let name = object.symbol_name(&symbol);
                if (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0
                    || options.filter.lld && object.lto_weak_definition(index).is_some())
                    && options.filter.allows(&object.name, name)
                    && let Some(target) = bindings.resolve(name)
                {
                    enqueue(target, &mut work);
                }
            }
        }
    } else if options.export_all {
        for target in
            bindings.definitions.names.values().filter_map(|definition| bindings.definitions.section(definition))
        {
            enqueue(target, &mut work);
        }
    }
    if options.gnu_ld {
        for target in bald_pe_gnu_reach::start_stop::roots(objects, options.script_sections, options.i386) {
            enqueue(target, &mut work);
        }
    }
    phase("pe-gc-roots");
    let thunk_edges = if options.arm64ec {
        let imports: Vec<_> =
            options.imports.iter().map(|import| (import.name.as_slice(), import.import_type)).collect();
        let mut edges =
            bald_pe_arm64ec_thunks::edges(objects, kept, (&imports, options.exports), |name| bindings.resolve(name))?;
        bald_pe_comdat::ec::add_unwind_edges(objects, roles, kept, &mut edges);
        edges
    } else {
        Vec::new()
    };
    loop {
        walk.run(par, &work)?;
        work.clear();
        for &(source, target) in &thunk_edges {
            if source.is_none_or(|source| walk.is_reached(source)) {
                enqueue(target, &mut work);
            }
        }
        if work.is_empty() {
            break;
        }
    }
    let (reached, referred) = walk.finish();
    par.iter_mut(&mut *kept).zip(reached).enumerate().for_each(|(oi, (kept, reached))| {
        for (si, (kept, reached)) in kept.iter_mut().zip(reached).enumerate() {
            let live = reached.into_inner();
            let exempt = options.gnu_ld && !live && {
                let name = objects[oi].section_name_at(si);
                [b".idata".as_slice(), b".pdata", b".xdata", b".rsrc"].iter().any(|prefix| name.starts_with(prefix))
            };
            *kept &= live || exempt;
        }
    });
    for section in dwarf {
        // Kept without being reached.
        let (oi, si) = (section.object().index(), section.section().index());
        objects[oi].relocs(si).for_each(|relocation| note(referred.of(oi), relocation.symbol.index()));
        kept[oi][si] = true;
    }
    let mut definitions = bindings.definitions;
    definitions.referred = (!options.gnu_ld).then_some(referred);
    Ok(definitions)
}

/// Leave out the fallbacks of `__imp_` names that lead to no `known` name.
fn drop_dead_pointers<'a>(alternate: &mut FxHashMap<&'a [u8], &'a [u8]>, known: impl Fn(&[u8]) -> bool) {
    // The names passed, and whether each leads to one that is known.
    let mut ends = FxHashMap::default();
    let step = |name| if known(name) { Err(true) } else { alternate.get(name).copied().ok_or(false) };
    let pointers = alternate.iter().filter(|(name, _)| name.starts_with(b"__imp_"));
    let dead: Vec<&[u8]> = pointers
        .filter(|&(_, &target)| !bald_pe_names::chains::end(&mut ends, target, false, step))
        .map(|(&name, _)| name)
        .collect();
    for name in dead {
        alternate.remove(name);
    }
}

pub(crate) struct Bindings<'a, 'imports> {
    definitions: Definitions<'a>,
    weak: FxHashMap<&'a [u8], &'a [u8]>,
    alternate: FxHashMap<&'a [u8], &'a [u8]>,
    /// Each import, and whether it defines the plain name as well as
    /// `__imp_X`: a data import does not.
    imports: FxHashMap<&'imports [u8], bool>,
    /// Each object's symbols' name IDs, where it has them.
    pub(crate) symbol_ids: Vec<Option<&'a [u32]>>,
    ends: bald_pe_names::chains::Ends<Option<InputSectionRef>>,
}

impl Bindings<'_, '_> {
    /// `resolve` for the name with `id` in the link's name table, if given:
    /// by that first, which finds the definition `resolve` would.
    pub(crate) fn resolve_at<'n>(&self, id: Option<usize>, name: impl Fn() -> &'n [u8]) -> Option<InputSectionRef> {
        match id.and_then(|id| self.definitions.names.get_at(Some(id), || b"")) {
            Some(definition) => self.definitions.section(definition),
            None => self.resolve(name()),
        }
    }
    pub(crate) fn resolve(&self, name: &[u8]) -> Option<InputSectionRef> {
        let aliases = || self.weak.keys().chain(self.alternate.keys()).copied();
        self.ends.follow(name, None, |name| self.step(name), aliases)
    }
    /// The name `name` leads to, or the section it resolves to.
    fn step<'s>(&'s self, name: &'s [u8]) -> Result<&'s [u8], Option<InputSectionRef>> {
        if let Some(&target) = self.definitions.names.get(name) {
            return Err(self.definitions.section(&target));
        }
        if let Some(&fallback) = self.weak.get(name) {
            return Ok(fallback);
        }
        let imported = match name.strip_prefix(b"__imp_") {
            Some(plain) => self.imports.contains_key(plain),
            None => self.imports.get(name) == Some(&true),
        };
        if imported {
            return Err(None);
        }
        // lld-link's local import: `__imp_X` that nothing imports is a
        // pointer to the link's own X.
        self.alternate.get(name).copied().or_else(|| name.strip_prefix(b"__imp_")).ok_or(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_binary_read::endian::{ByteOrder, Le};

    fn item(name: &[u8], value: Definition) -> IdItem<'_, Definition> {
        IdItem { name, id: NONE, value }
    }

    #[test]
    fn dead_pointers_are_those_that_a_walk_from_each_finds_dead() {
        let mut state = 1u32;
        let mut random = |below: usize| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) as usize % below
        };
        for case in 0..500 {
            let count = 2 + random(30);
            let names: Vec<Vec<u8>> = (0..count)
                .map(|at| format!("{}{at}", if random(3) == 0 { "x" } else { "__imp_" }).into_bytes())
                .collect();
            let is_known: Vec<bool> = (0..count).map(|_| random(1 + case % 12) == 1).collect();
            let known = |name: &[u8]| names.iter().position(|other| other == name).is_some_and(|at| is_known[at]);
            let alternate: FxHashMap<&[u8], &[u8]> =
                (0..count).map(|_| (&names[random(count)][..], &names[random(count)][..])).collect();
            let mut each = alternate.clone();
            let next = |name: &&[u8]| alternate.get(*name).copied();
            each.retain(|name, _| {
                let mut walk = std::iter::successors(next(name), next).take(alternate.len());
                !name.starts_with(b"__imp_") || walk.any(known)
            });
            let mut once = alternate.clone();
            drop_dead_pointers(&mut once, known);
            assert_eq!(once, each);
        }
    }

    #[test]
    fn a_long_chain_of_pointers_is_followed_once() {
        let names: Vec<Vec<u8>> = (0..200_000).map(|at| format!("__imp_{at}").into_bytes()).collect();
        let mut chain: FxHashMap<&[u8], &[u8]> = names.windows(2).map(|pair| (&pair[0][..], &pair[1][..])).collect();
        drop_dead_pointers(&mut chain, |name| name == names[150_000]);
        assert_eq!(chain.len(), 150_000);
        drop_dead_pointers(&mut chain, |_| false);
        assert!(chain.is_empty());
    }

    #[test]
    fn shared_definitions_preserve_order_after_gc() {
        fn object(section: i16, value: u32) -> Vec<u8> {
            let mut bytes = vec![0u8; 60 + 18 + 4];
            Le::put_at::<u16>(&mut bytes, 0, bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
            Le::put_at(&mut bytes, 2, 1u16);
            Le::put_at(&mut bytes, 8, 60u32);
            Le::put_at(&mut bytes, 12, 1u32);
            bytes[20..25].copy_from_slice(b".data");
            bytes[60..66].copy_from_slice(b"target");
            Le::put_at::<u32>(&mut bytes, 68, value);
            Le::put_at(&mut bytes, 72, section);
            bytes[76] = IMAGE_SYM_CLASS_EXTERNAL;
            Le::put_at(&mut bytes, 78, 4u32);
            bytes
        }
        for cases in [
            vec![(1, 4)],
            vec![(-1, 7), (-1, 7)],
            vec![(0, 4), (0, 8)],
            vec![(-1, 7), (-1, 8)],
            vec![(0, 4), (1, 4)],
            vec![(1, 4), (1, 4)],
            vec![(-1, 7), (1, 4)],
            vec![(1, 4), (-1, 7)],
            vec![(-2, 5), (-1, 7)],
        ] {
            let bytes: Vec<_> = cases.iter().map(|&(section, value)| object(section, value)).collect();
            let objects: Vec<_> =
                bytes.iter().map(|bytes| CoffObject::parse("definition.obj", bytes).unwrap()).collect();
            let roles = vec![vec![None]; objects.len()];
            let mut kept = vec![vec![true]; objects.len()];
            let options = GcOptions {
                names: None,
                arm64ec: false,
                script_sections: None,
                command_absolute_values: &[],
                gnu_ld: false,
                prefer_nonzero_weak: false,
                msvc_weak: false,
                retain_mingw_personalities: false,
                i386: false,
                entry: "target",
                exports: &[],
                export_all: false,
                filter: Default::default(),
                imports: &[],
            };
            let definitions = bald_test_support_par::par(|par| {
                retain_reachable(par, &objects, &roles, &mut kept, options, &mut |_| {})
            })
            .unwrap();
            let expected_gc = cases
                .iter()
                .position(|&(section, _)| section == 1)
                .map(|object| InputSectionRef::from_indices_unchecked(object, 0));
            assert_eq!(definitions.section(definitions.names.get(b"target").unwrap()), expected_gc);
            assert!(kept.iter().all(|sections| sections[0]));
            for drop_first in [false, true] {
                kept[0][0] = !drop_first;
                let expected = cases
                    .iter()
                    .enumerate()
                    .find_map(|(object, &(section, value))| match section {
                        1 if kept[object][0] => {
                            Some(LiveDefinition::Section(InputSectionRef::from_indices_unchecked(object, 0), value))
                        }
                        _ => None,
                    })
                    .or_else(|| {
                        cases.iter().find_map(|&(section, value)| {
                            (section == -1).then_some(LiveDefinition::Absolute(u64::from(value)))
                        })
                    });
                assert_eq!(definitions.icf(b"target", &kept), expected, "{cases:?}");
            }
        }
    }

    #[test]
    fn a_bad_reference_fails_the_walk_only_where_it_is_reached() {
        let mut bytes = vec![0; 96];
        Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
        Le::put_at(&mut bytes, 2, 1u16);
        Le::put_at(&mut bytes, 8, 74u32);
        Le::put_at(&mut bytes, 12, 1u32);
        bytes[20..25].copy_from_slice(b".text");
        for (at, value) in [(36, 4u32), (40, 60), (44, 64), (56, 0x60000020)] {
            Le::put_at::<u32>(&mut bytes, at, value);
        }
        Le::put_at(&mut bytes, 52, 1u16);
        Le::put_at(&mut bytes, 72, 3u16);
        bytes[74..79].copy_from_slice(b"local");
        Le::put_at(&mut bytes, 86, 1u16);
        bytes[90] = 3;
        Le::put_at(&mut bytes, 92, 4u32);
        let bindings = Bindings {
            definitions: bald_test_support_par::par(|par| Definitions::from_groups(par, Vec::new(), None)),
            weak: FxHashMap::default(),
            alternate: FxHashMap::default(),
            imports: FxHashMap::default(),
            symbol_ids: Vec::new(),
            ends: Default::default(),
        };
        for (symbol_index, message) in [(0u32, "names a missing input section"), (1, "outside the symbol table")] {
            Le::put_at::<u32>(&mut bytes, 68, symbol_index);
            let mut object = CoffObject::parse("invalid.obj", &bytes).unwrap();
            // Parsing rejects this on disk; exercise the walk on an
            // inconsistent in-memory object instead.
            object.symbols.change()[0].section_number = 2;
            let (objects, kept, roles) = ([object], [vec![true]], [vec![None]]);
            let section = InputSectionRef::from_indices_unchecked(0, 0);
            bald_test_support_par::par(|par| {
                let walk = Walk::new(par, &objects, &kept, &roles, &bindings, 0);
                walk.run(par, &[]).unwrap();
                assert!(walk.reach(section) && !walk.reach(section));
                let error = format!("{:#}", walk.run(par, &[section]).unwrap_err());
                assert!(error.contains("invalid.obj") && error.contains(message), "{error}");
            });
        }
    }

    #[test]
    fn alias_roots_follow_resolution_precedence_and_terminate_cycles() {
        let target = InputSectionRef::from_indices_unchecked(2, 3);
        let other = InputSectionRef::from_indices_unchecked(4, 5);
        let mut bindings = Bindings {
            definitions: bald_test_support_par::par(|par| {
                Definitions::from_groups(
                    par,
                    vec![vec![
                        item(b"target", Definition::Section(target, 0)),
                        item(b"other", Definition::Section(other, 0)),
                    ]],
                    None,
                )
            }),
            weak: [(b"alias".as_slice(), b"target".as_slice())].into_iter().collect(),
            alternate: [(b"alias".as_slice(), b"other".as_slice()), (b"import".as_slice(), b"target".as_slice())]
                .into_iter()
                .collect(),
            imports: [(b"import".as_slice(), true)].into_iter().collect(),
            symbol_ids: Vec::new(),
            ends: Default::default(),
        };
        assert_eq!(bindings.resolve(b"alias"), Some(target));
        assert_eq!(bindings.resolve(b"import"), None);
        // A data import defines only `__imp_import`.
        bindings.imports.insert(b"import", false);
        assert_eq!(bindings.resolve(b"import"), Some(target));
        assert_eq!(bindings.resolve(b"__imp_import"), None);
        bindings.definitions = bald_test_support_par::par(|par| {
            Definitions::from_groups(
                par,
                vec![vec![
                    item(b"target", Definition::Section(target, 0)),
                    item(b"other", Definition::Section(other, 0)),
                    item(b"alias", Definition::Section(other, 0)),
                ]],
                None,
            )
        });
        assert_eq!(bindings.resolve(b"alias"), Some(other));
        let names: Vec<_> = (0..20_000).map(|at| format!("alias{at}").into_bytes()).collect();
        bindings.alternate.extend(names.windows(2).map(|pair| (pair[0].as_slice(), pair[1].as_slice())));
        bindings.alternate.insert(&names[19_999], b"__imp_alias");
        assert!(names.iter().all(|name| bindings.resolve(name) == Some(other)));
        bindings.ends = Default::default();
        bindings.alternate.insert(b"cycle1", b"cycle2");
        bindings.alternate.insert(b"cycle2", b"cycle1");
        bindings.alternate.insert(b"cycle", b"__imp_cycle");
        assert_eq!(bindings.resolve(b"cycle1"), None);
        assert_eq!(bindings.resolve(b"cycle"), None);
        assert_eq!(bindings.resolve(b"__imp___imp_target"), Some(target));
    }
}
