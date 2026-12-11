//! Use ordinary weak aliases to select IAT providers and retain their sections.

use anyhow::{Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff as coff;
use bald_coff_archive as coff_archive;
use bald_coff_types::symbol_encoding::{append_strings, write_name};
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bald_pe_extract_types::{ExtractionCache, ParsedCoff};
use rustc_hash::FxHashSet;
use std::sync::Arc;

pub type Alias = (Vec<u8>, Vec<u8>);
/// Whether a name has a property, such as an object's definition.
type NameTest<'t> = dyn Fn(&[u8]) -> bool + 't;

#[derive(Default)]
pub struct Aliases {
    pub names: Vec<Vec<u8>>,
    seen: FxHashSet<Vec<u8>>,
    relocator_referenced: bool,
    last: Option<Discovered>,
    /// The last full discovery's definitions, by ID and else by name. Later
    /// discoveries that only add objects defining nothing share them.
    defined: Option<(Vec<bool>, FxHashSet<Vec<u8>>)>,
}

/// What a discovery read: objects' bytes, imports' members, name and archive counts.
struct Discovered {
    objects: FxHashSet<(usize, usize)>,
    imports: Vec<(usize, u64)>,
    names: usize,
    archives: usize,
}

fn defines(symbol: &bald_coff_types::Symbol) -> bool {
    symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && (symbol.section_number != 0 || symbol.value != 0)
}

/// The names of `imports` of each type that matters here: data, then code.
fn import_names(imports: &[coff_archive::ShortImport]) -> [FxHashSet<&[u8]>; 2] {
    // A CONST import's bare name is its slot, which needs no fixup.
    [coff_archive::IMPORT_TYPE_DATA, coff_archive::IMPORT_TYPE_CODE]
        .map(|kind| imports.iter().filter(|i| i.import_type == kind).map(|i| i.name.as_slice()).collect())
}

/// An object's undefined external names, then its `/INCLUDE` names.
fn references<'o>(o: &'o ParsedCoff<'_>) -> impl Iterator<Item = &'o [u8]> + 'o {
    (o.symbols.iter())
        .filter(|s| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number == 0 && s.value == 0)
        .map(|s| o.symbol_name(s))
        .chain(o.directive_values(bald_coff_directive_option::DirectiveOption::Include))
}
impl Aliases {
    /// The synthetic object for `aliases`. Auto-import needs the MinGW
    /// runtime's pseudo-relocation function, so the first object that can
    /// also references it, loading an archive member that defines it and
    /// keeping a bitcode definition through LTO (GNU ld PRs 33180, 30343).
    /// A name no input mentions stays unreferenced: the writer reports it if
    /// the image needs it.
    /// The machine is the first object's, else `machine`'s, else AMD64.
    pub fn object(
        &mut self,
        (objects, machine): (&[ParsedCoff<'_>], Option<u16>),
        aliases: &[Alias],
        cache: &ExtractionCache<'_>,
        i386: bool,
    ) -> Result<Vec<u8>> {
        let machine = objects.first().map(|o| o.header.machine).or(machine);
        let machine = machine.unwrap_or(bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
        let relocator: &[u8] = if i386 { b"__pei386_runtime_relocator" } else { b"_pei386_runtime_relocator" };
        let reference = !self.relocator_referenced && cache.names.lookup(relocator).is_some();
        self.relocator_referenced |= reference;
        let references = [relocator];
        object_with_references(machine, aliases, &references[..usize::from(reference)])
    }
    pub fn discover(
        &mut self,
        objects: &[ParsedCoff<'_>],
        imports: &[coff_archive::ShortImport],
        cache: &ExtractionCache<'_>,
        gnu: bool,
    ) -> Result<Option<Vec<Alias>>> {
        let key = |o: &ParsedCoff<'_>| (o.data.as_ptr() as usize, o.data.len());
        // lld-link mode restarts no extraction for its aliases.
        let read = gnu.then(|| Discovered {
            objects: objects.iter().map(key).collect(),
            imports: imports.iter().map(|import| import.member).collect(),
            names: cache.names.symbol_count(),
            archives: cache.archives.len(),
        });
        // The objects of the last discovery decided their names already and
        // would decide them alike, given objects added since define nothing.
        let added: Option<Vec<&ParsedCoff<'_>>> = (self.last.take().zip(read.as_ref()))
            .filter(|_| cache.active_alias_targets.is_empty())
            .filter(|(last, read)| {
                last.imports == read.imports && (last.names, last.archives) == (read.names, read.archives)
            })
            .filter(|(last, read)| last.objects.iter().all(|object| read.objects.contains(object)))
            .map(|(last, _)| objects.iter().filter(|&o| !last.objects.contains(&key(o))).collect());
        self.last = read;
        let alternate = bald_coff_directive_option::DirectiveOption::AlternateName;
        if let Some(added) = added.filter(|added| {
            added
                .iter()
                .all(|o| o.symbols.iter().all(|s| !defines(s)) && o.directive_values(alternate).next().is_none())
        }) {
            return self.discover_added(objects, &added, imports, cache);
        }
        self.defined = None;
        // Objects extraction gave name IDs are read by ID, not by hashing
        // every definition's name.
        let table = cache.names.table();
        let tables: Option<Vec<&[u32]>> = objects.iter().map(|o| o.name_ids(table)).collect();
        let (mut by_id, mut by_name) = (Vec::new(), FxHashSet::default());
        if tables.is_some() {
            by_id = vec![false; cache.names.symbol_count()];
        }
        // One walk over every symbol: definitions, weak names, and the
        // undefined ones that are candidates.
        let (mut weak, mut undefined) = (Vec::new(), Vec::new());
        for (at, o) in objects.iter().enumerate() {
            let ids = tables.as_ref().map(|tables| tables[at]);
            for (index, s) in o.symbols.iter().enumerate() {
                if defines(s) {
                    let id = ids.and_then(|ids| ids.get(index)).map(|&id| id as usize);
                    match id.and_then(|id| by_id.get_mut(id)) {
                        Some(defined) => *defined = true,
                        None => _ = by_name.insert(o.symbol_name(s)),
                    }
                } else if s.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
                    undefined.push((at, index));
                } else if s.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                    weak.push(o.symbol_name(s));
                }
            }
        }
        let defined_id = |id: Option<usize>| id.and_then(|id| by_id.get(id)).copied().unwrap_or(false);
        let defined = |name: &[u8]| by_name.contains(name) || !by_id.is_empty() && defined_id(cache.names.lookup(name));
        let mappings = coff::alternate_names(objects.iter().map(Arc::as_ref))?;
        let aliases: FxHashSet<_> = mappings.iter().map(|&(from, _)| from).chain(weak).collect();
        let imported = import_names(imports);
        let mut generated = Vec::new();
        // Each candidate with its ID, where its object has one.
        let candidates = (undefined.into_iter())
            .map(|(at, index)| {
                let (o, ids) = (&objects[at], tables.as_ref().map(|tables| tables[at]));
                let id = ids.and_then(|ids| ids.get(index)).filter(|&&id| id != u32::MAX);
                (o.symbol_name(&o.symbols[index]), id.map(|&id| id as usize))
            })
            .chain(mappings.iter().filter_map(|&(_, to)| {
                cache.names.lookup(to).filter(|id| cache.active_alias_targets.contains(id)).map(|_| (to, None))
            }))
            .chain(
                (objects.iter())
                    .flat_map(|o| o.directive_values(bald_coff_directive_option::DirectiveOption::Include))
                    .map(|name| (name, None)),
            );
        let aliased = |name: &[u8]| aliases.contains(name);
        for (name, id) in candidates {
            let known = match id {
                Some(id) => defined_id(Some(id)) || !by_name.is_empty() && by_name.contains(name),
                None => defined(name),
            };
            self.decide((name, id, known), (gnu, &defined, &aliased), &imported, cache, &mut generated);
        }
        if tables.is_some() {
            self.defined = Some((by_id, by_name.into_iter().map(<[u8]>::to_vec).collect()));
        }
        Ok((!generated.is_empty()).then_some(generated))
    }

    /// GNU `discover` where only `added` objects can mention a new name:
    /// those names, with the objects' definitions found by name.
    fn discover_added(
        &mut self,
        objects: &[ParsedCoff<'_>],
        added: &[&ParsedCoff<'_>],
        imports: &[coff_archive::ShortImport],
        cache: &ExtractionCache<'_>,
    ) -> Result<Option<Vec<Alias>>> {
        let names: Vec<&[u8]> = (added.iter().flat_map(|o| references(o)))
            .filter(|name| !name.starts_with(b"__imp_") && !self.seen.contains(*name))
            .collect();
        if names.is_empty() {
            return Ok(None);
        }
        let wanted: Vec<Vec<u8>> = names.iter().flat_map(|&name| [name.to_vec(), [b"__imp_", name].concat()]).collect();
        let mut found = vec![false; wanted.len()];
        if let Some((by_id, by_name)) = &self.defined {
            let defined_id = |name: &[u8]| cache.names.lookup(name).and_then(|id| by_id.get(id)).copied();
            for (found, name) in found.iter_mut().zip(&wanted) {
                *found = by_name.contains(name) || defined_id(name).unwrap_or(false);
            }
        }
        for o in objects.iter().filter(|_| self.defined.is_none()) {
            for name in o.symbols.iter().filter(|s| defines(s)).map(|s| o.symbol_name(s)) {
                for (found, _) in found.iter_mut().zip(&wanted).filter(|(_, wanted)| wanted.as_slice() == name) {
                    *found = true;
                }
            }
        }
        let defined = |name: &[u8]| wanted.iter().zip(&found).any(|(wanted, &found)| found && wanted == name);
        let (imported, mut generated) = (import_names(imports), Vec::new());
        for name in names {
            self.decide((name, None, defined(name)), (true, &defined, &|_| false), &imported, cache, &mut generated);
        }
        Ok((!generated.is_empty()).then_some(generated))
    }

    /// Generate `name`'s alias if it needs one: `defined` and `aliased` say
    /// whether an object defines a name or makes it a weak or alternate one,
    /// and `known` whether one defines `name`, whose ID is `id` if given.
    fn decide(
        &mut self,
        (name, id, known): (&[u8], Option<usize>, bool),
        (gnu, defined, aliased): (bool, &NameTest<'_>, &NameTest<'_>),
        [data_imports, code_imports]: &[FxHashSet<&[u8]>; 2],
        cache: &ExtractionCache<'_>,
        generated: &mut Vec<Alias>,
    ) {
        if name.starts_with(b"__imp_") || known || !gnu && aliased(name) || code_imports.contains(name) {
            return;
        }
        if self.seen.contains(name) {
            return;
        }
        // A name an archive defines, such as a CONST import's bare
        // name (its slot), normally loads rather than auto-imports.
        // An IAT already selected earlier in GNU input order retains
        // its alias even when a later, still-lazy archive defines it.
        let archived_id = |id: Option<usize>| id.is_some_and(|i| cache.definers.get(i).is_some_and(Option::is_some));
        let archived = |name: &[u8]| archived_id(cache.names.lookup(name));
        let indirect = [b"__imp_".as_slice(), name].concat();
        let name_archived = if id.is_some() { archived_id(id) } else { archived(name) };
        if name_archived && !data_imports.contains(name) && !(gnu && defined(indirect.as_slice())) {
            return;
        }
        let available = data_imports.contains(name) || defined(indirect.as_slice()) || archived(indirect.as_slice());
        if !available {
            return;
        }
        self.seen.insert(name.to_owned());
        self.names.push(name.to_owned());
        generated.push((name.to_owned(), indirect));
    }
}

/// Encode generated aliases as weak externals, without directive name grammar.
pub fn object(machine: u16, aliases: &[Alias]) -> Result<Vec<u8>> {
    object_with_references(machine, aliases, &[])
}

/// [`object`], plus an undefined external reference to each of `references`
/// (after the aliases), so archive members defining them are loaded and LTO
/// keeps their definitions.
pub fn object_with_references(machine: u16, aliases: &[Alias], references: &[&[u8]]) -> Result<Vec<u8>> {
    let mut out = vec![0; 20];
    Le::put_at::<u16>(&mut out, 0, machine);
    Le::put_at(&mut out, 8, 20u32);
    let count = u32::try_from(aliases.len())?
        .checked_mul(3)
        .and_then(|count| count.checked_add(u32::try_from(references.len()).ok()?))
        .ok_or_else(|| anyhow::anyhow!("too many auto-import aliases"))?;
    Le::put_at::<u32>(&mut out, 12, count);
    let mut strings = vec![0; 4];
    for (index, (from, to)) in aliases.iter().enumerate() {
        for (name, weak) in [(to, false), (from, true)] {
            ensure!(!name.is_empty() && !name.contains(&0), "invalid auto-import symbol");
            let mut record = [0; 18];
            write_name(&mut record, &mut strings, name)?;
            record[16] = if weak { IMAGE_SYM_CLASS_WEAK_EXTERNAL } else { IMAGE_SYM_CLASS_EXTERNAL };
            record[17] = u8::from(weak);
            out.extend_from_slice(&record);
        }
        let mut aux = [0; 18];
        Le::put_at(&mut aux, 0, u32::try_from(index * 3)?);
        Le::put_at(&mut aux, 4, 3u32); // IMAGE_WEAK_EXTERN_SEARCH_ALIAS
        out.extend_from_slice(&aux);
    }
    for name in references {
        ensure!(!name.is_empty() && !name.contains(&0), "invalid auto-import symbol");
        let mut record = [0; 18];
        write_name(&mut record, &mut strings, name)?;
        record[16] = IMAGE_SYM_CLASS_EXTERNAL;
        out.extend_from_slice(&record);
    }
    append_strings(&mut out, strings)?;
    Ok(out)
}

/// Replace a MinGW reference pointer with its imported data's IAT slot.
pub fn refptr_aliases(objects: &mut [coff::CoffObject<'_>], names: &[Vec<u8>]) -> Vec<Alias> {
    let imported: FxHashSet<_> = names.iter().map(Vec::as_slice).collect();
    let mut aliases = Vec::new();
    for object in objects {
        let word = if object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 { 4 } else { 8 };
        for section in 0..object.sections.len() {
            if object.sections[section].size_of_raw_data != word {
                continue;
            }
            let mut relocs = object.relocs(section);
            let Some(reloc) = relocs.next() else { continue };
            if relocs.next().is_some() || reloc.virtual_address != 0 {
                continue;
            }
            let Some(symbol) = object.symbols.get(reloc.symbol.index()) else {
                continue;
            };
            let target = object.symbol_name(symbol);
            if !imported.contains(target) {
                continue;
            }
            let alias = [b".refptr.".as_slice(), target].concat();
            let indirect = [b"__imp_".as_slice(), target].concat();
            let matching: Vec<_> = object
                .symbols
                .iter()
                .enumerate()
                .filter(|(_, symbol)| {
                    symbol.section_number == section as i32 + 1
                        && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && object.symbol_name(symbol) == alias
                })
                .map(|(index, _)| index)
                .collect();
            if matching.is_empty() {
                continue;
            }
            drop(relocs);
            object.discard_section(section);
            for index in matching {
                object.symbols[index].section_number = 0;
                object.symbols[index].value = 0;
            }
            aliases.push((alias, indirect));
        }
    }
    aliases
}
