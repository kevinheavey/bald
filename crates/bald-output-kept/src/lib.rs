use bald_elf_replace_kept::Kept;
use bald_elf_types::{SHF_ALLOC, SHF_LINK_ORDER, is_gc_table};
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_types::Layout;
use bald_resolve_types::{GcParents, Resolution};
use rayon::prelude::*;
use rustc_hash::FxHashSet;

// GC can finish before synthetic input files are appended. Share the
// covered prefix between the chain walk and cache serialization.
#[derive(Clone, Copy)]
struct Reach<'a> {
    parents: &'a GcParents,
    owners: &'a [u32],
    count: usize,
}
impl<'a> Reach<'a> {
    fn new(parents: &'a GcParents, owners: &'a [u32]) -> Option<Self> {
        let count = parents.base.len().checked_sub(1)?.min(owners.len());
        Some(Self { parents, owners, count })
    }
    fn write(self, cache: &std::path::Path, generation: [u8; 16]) {
        bald_elf_replace_reach::write(
            cache,
            generation,
            &self.owners[..self.count],
            &self.parents.base[..=self.count],
            &self.parents.words,
        );
    }
}

#[test]
fn reach_uses_only_the_common_prefix_and_needs_a_terminal_base() {
    let mut parents = GcParents { base: vec![0, 2, 5], words: vec![] };
    assert_eq!(Reach::new(&parents, &[1, 2, 3]).unwrap().count, 2);
    assert_eq!(Reach::new(&parents, &[1]).unwrap().count, 1);
    parents.base.truncate(1);
    assert_eq!(Reach::new(&parents, &[1]).unwrap().count, 0);
    parents.base.clear();
    assert!(Reach::new(&parents, &[]).is_none());
}

/// How an input names where a section starts, where it ends or its size.
const BOUNDS: [&[u8]; 6] = [b"__start_", b"__stop_", b"__phys_start_", b"__phys_stop_", b".startof.", b".sizeof."];

fn chains_with_owners(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    (layout, resolution): (&Layout<'_>, &Resolution<'_>),
    Reach { parents, owners, count }: Reach<'_>,
) -> Option<Kept> {
    let sections = &layout.sections;
    let named: Vec<bool> = sections.outsecs.iter().map(|out| is_gc_table(out.flags, &out.name)).collect();
    if !named.contains(&true) {
        return Some(Kept::default());
    }
    // A section with a table's name is one only if something can walk it. Abseil puts functions in
    // `malloc_hook`, and nothing asks where that starts: its members are kept, and dropped, as any code is.
    // A script can give a program the bounds under any name.
    let scripted = !resolution.script_symbols.is_empty()
        || !resolution.start_stop_renamed.is_empty()
        || !layout.script.script_writes.is_empty();
    let walked = |out: &bald_layout_merge_types::OutputSection| {
        scripted
            || out.flags & SHF_LINK_ORDER != 0
            || BOUNDS.iter().any(|prefix| resolution.lookup_idx(&[*prefix, &out.name].concat()).is_some())
    };
    let tables: Vec<bool> = sections.outsecs.iter().zip(&named).map(|(out, &named)| named && walked(out)).collect();
    let tables = tables.as_slice();
    let placed = |file: usize, section: usize| {
        let placement = sections.placements.get(file)?.get(section)?;
        Some((placement.out_sec.output_section()?.index(), placement.offset))
    };
    let index = |file: usize, section: usize| parents.base[file] + section as u32;
    let members: Vec<u32> = par
        .into_iter(0..count)
        .flat_map_iter(|file| {
            let member = move |&section: &usize| placed(file, section).is_some_and(|(out, _)| tables[out]);
            (0..files[file].sections.len()).filter(member).map(move |section| index(file, section))
        })
        .collect();
    let mut on_chain: FxHashSet<u32> = FxHashSet::default();
    let mut keeping: FxHashSet<usize> = FxHashSet::default();
    for member in members {
        let mut at = member;
        while on_chain.insert(at) {
            use bald_gc_edges::parent::Parent;
            match parents.words.get(at as usize)?.decode() {
                Parent::Unknown => return None,
                Parent::Root => break,
                Parent::File(file) => {
                    keeping.insert(file);
                    break;
                }
                Parent::Section(section) => at = section,
            }
        }
    }
    let owner = |file: usize| owners.get(file).copied().filter(|&owner| owner != u32::MAX);
    // A section's addresses, unless they are another's (folded) or none.
    let range = |file: usize, section: usize| {
        let (out, offset) = placed(file, section)?;
        let size = files[file].section_geometry(section).0;
        let own = size != 0 && !sections.icf_folded.contains(&InputSectionId::from_usize_unchecked(file, section));
        own.then(|| (sections.outsecs[out].addr + offset, size))
    };
    let (mut ranges, mut owners) = (Vec::new(), Vec::new());
    for at in on_chain {
        let file = parents.base.partition_point(|&base| base <= at) - 1;
        let section = (at - parents.base[file]) as usize;
        match range(file, section) {
            Some(range) => ranges.push(range),
            None => owners.push(owner(file)?),
        }
    }
    for file in keeping {
        match owner(file) {
            Some(owner) => owners.push(owner),
            // Told by any section of its own, if it has one.
            None => ranges.push((0..files[file].sections.len()).find_map(|section| range(file, section))?),
        }
    }
    let starts = sections.outsecs.iter().zip(&named).filter(|(_, named)| **named).map(|(out, _)| out.addr).collect();
    Some(Kept::new(ranges, owners, starts))
}

/// The `.symtab` entry a patch tells each file by: the first of its local
/// symbols', `u32::MAX` for a file that has none.
fn owners(files: &[FileRef<'_>], layout: &Layout<'_>) -> Vec<u32> {
    let symtab = &layout.symbols.symtab;
    let mut entry = 1u32;
    let owner = |(file, &object): (usize, &FileRef<'_>)| {
        let chunk = symtab.local_chunks.get(file);
        let indices = symtab.local_indices(file);
        let owner = bald_output_build::symbol_metadata::owner(
            object,
            indices,
            chunk.and_then(|c| c.first().map(|(s, _)| s)),
            entry,
        );
        entry += chunk.map_or(0, |c| c.len() as u32);
        owner
    };
    files.iter().enumerate().map(owner).collect()
}

/// Record placement evidence using one mapping from files to symbol-table
/// owners. An empty table fits in the generation's checksummed room record.
pub fn record_placements(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    layout: &Layout<'_>,
    resolution: &Resolution<'_>,
    cache: &std::path::Path,
    generation: [u8; 16],
) {
    let owners = owners(files, layout);
    let reach = resolution.gc_parents.as_deref().and_then(|p| Reach::new(p, &owners));
    // Beside each other: the output's writers keep the pool busy, and one after another these ended 40 ms after them on
    // Zed, whose reach alone takes one thread 30 ms to store.
    let chains = |par: &bald_par::Par| {
        let kept = reach.and_then(|view| chains_with_owners(par, files, (layout, resolution), view));
        let empty = kept.as_ref() == Some(&Kept::default());
        if !empty {
            Kept::write(kept.as_ref(), cache, generation);
        }
        empty
    };
    let zeroed = |par: &bald_par::Par| {
        let placed = zeroed_placements(par, files, layout, &owners);
        if !placed.is_empty() {
            bald_elf_replace_zeroed::write(cache, generation, &placed);
        }
        placed.is_empty()
    };
    let store = |_: &bald_par::Par| {
        if let Some(view) = reach {
            view.write(cache, generation);
        }
    };
    let ((), (kept_empty, zeroed_empty)) = par.join(store, |par| par.join(chains, zeroed));
    let routes = &layout.relocations.branch_routes;
    if !routes.is_empty() {
        bald_elf_replace_routes::Routes::new(routes.iter().map(|(_, to)| to).collect()).write(cache, generation);
    }
    let empty = bald_elf_replace_room::EmptyTables {
        kept: kept_empty.then_some(bald_elf_replace_room::NoKept),
        zeroed: zeroed_empty.then_some(bald_elf_replace_room::NoZeroed),
        routes: routes.is_empty().then_some(bald_elf_replace_room::NoRoutes),
    };
    bald_elf_replace_room::write_with_tables(cache, generation, available_room(layout), empty);
}

/// Record the calls a GNU link made straight to hidden functions, by the relocations that a patch would not know to be
/// such.
pub fn record_calls(cache: bald_input_cache_state::CacheRecorder<'_>, files: &[FileRef<'_>], layout: &Layout<'_>) {
    if layout.image.pie
        && !layout.target.lld
        && bald_input_cache_state::incremental_enabled(cache.read())
        && layout.dynamic.info.as_ref().is_none_or(|info| !info.metadata.shared)
        && let (Some(path), Some(keys)) = (cache.read().cache_path(), cache.name_hash_keys())
    {
        let metadata = layout.dynamic.info.as_ref().map(|info| &info.metadata);
        let calls = metadata.and_then(|metadata| metadata.gnu_hidden_calls.as_deref());
        let local = metadata.map_or(&[][..], |metadata| &metadata.gnu_local_calls);
        bald_elf_replace_state::calls::write(
            path,
            cache.next_generation().0,
            calls.into_iter().flatten().flatten().map(|&(target, source)| {
                let object = files[source.file.index()];
                let name = object.sym_name(&object.symbols[source.sym.index()]);
                (
                    (
                        name.len() as u32,
                        bald_input_name::name_bytes_hash(name),
                        bald_input_name::name_confirm(keys, name),
                    ),
                    target.get(),
                    source.file.get(),
                    local.binary_search(&target).is_ok(),
                )
            }),
        );
    }
}

fn available_room(layout: &Layout<'_>) -> bald_elf_replace_room::Room {
    let outsecs = &layout.sections.outsecs;
    let size = bald_layout_unloaded::protected(outsecs, layout.target.arch, layout.synthetic.got.size);
    let table = outsecs.iter().find(|section| section.name.as_ref() == b".got" && !section.is_nobits());
    use bald_elf_replace_room::{Protected, RelaCapacity, RelrCapacity, Unwind};
    let room = table.and_then(|table| {
        // A recorded zero-capacity area keeps protected allocations on the
        // checked/full-link path instead of falling back to writable data.
        if size == 0 {
            return Some(Protected { address: table.addr + table.size, capacity: 0 });
        }
        let slots = table.size.checked_sub(size).filter(|&slots| slots >= layout.synthetic.got.size)?;
        (slots - layout.synthetic.got.size < 4096).then_some(Protected { address: table.addr + slots, capacity: size })
    });
    // Nor may they fall back where there is no table to end in room, and the
    // loader protects other sections.
    let dynamic = &layout.dynamic;
    let room = room.or_else(|| {
        (table.is_none() && dynamic.relro_size != 0).then_some(Protected { address: dynamic.relro_addr, capacity: 0 })
    });
    let loaded = |section: &&bald_layout_merge_types::OutputSection| {
        section.flags & bald_elf_types::SHF_ALLOC != 0 && section.size != 0
    };
    let capacity = |name: &[u8]| {
        let section = outsecs.iter().filter(loaded).find(|section| section.name.as_ref() == name)?;
        let (end, room) = (section.addr + section.size, bald_layout_unloaded::unwind_room(name, section.size));
        let free =
            |other: &bald_layout_merge_types::OutputSection| other.addr + other.size <= end || other.addr >= end + room;
        (room != 0
            && !section.is_nobits()
            && outsecs.iter().filter(loaded).all(|other| other.addr == section.addr || free(other)))
        .then_some(section.size + room)
    };
    let unwind = capacity(b".eh_frame").zip(capacity(b".eh_frame_hdr")).map(|(frame, header)| Unwind { frame, header });
    let relocations = capacity(b".rela.dyn").and_then(std::num::NonZeroU64::new).map(RelaCapacity);
    let packed = capacity(b".relr.dyn").and_then(std::num::NonZeroU64::new).map(RelrCapacity);
    let arrays = [b".init_array".as_slice(), b".fini_array"].map(|name| capacity(name).unwrap_or_default());
    bald_elf_replace_room::Room { protected: room, unwind, relocations, packed, arrays }
}

fn zeroed_placements(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    layout: &Layout<'_>,
    owners: &[u32],
) -> Vec<bald_elf_replace_zeroed::Placed> {
    use bald_elf_types::{SHF_TLS, SHT_NOBITS};
    let sections = &layout.sections;
    // (On every core: a link of DuckDB has two million sections to ask.)
    let of = |(file, object): (usize, &FileRef<'_>)| {
        // An object with no local symbol is told by nothing here.
        let owner = owners.get(file).copied().filter(|&owner| owner != u32::MAX);
        let placed = move |(section, tagged): (usize, u32)| {
            let place = sections.placements.get(file)?.get(section)?;
            let (out, size) = (place.out_sec.output_section()?.index(), object.section_geometry(section).0);
            (size != 0).then_some((owner?, tagged, sections.outsecs[out].addr + place.offset, size))
        };
        // (A thread-local one is where it is in each thread's block.)
        let tag = |flags: u64| if flags & SHF_TLS != 0 { bald_elf_replace_zeroed::THREAD_LOCAL } else { 0 };
        let headers = object.sections.iter().enumerate().filter(move |(_, header)| {
            owner.is_some() && header.sh_type == SHT_NOBITS && header.sh_flags & SHF_ALLOC != 0
        });
        let headers = headers.map(|(section, header)| (section, section as u32 | tag(header.sh_flags)));
        headers.filter_map(placed).collect::<Vec<_>>()
    };
    let mut placed: Vec<_> = par.iter(files).enumerate().flat_map_iter(of).collect();
    placed.extend(priorities(par, files, layout));
    placed
}

/// Each initializer that is ordered by more than its object's place, and by what.
fn priorities(par: &bald_par::Par, files: &[FileRef<'_>], layout: &Layout<'_>) -> Vec<bald_elf_replace_zeroed::Placed> {
    use bald_elf_types::{SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_PREINIT_ARRAY};
    let sections = &layout.sections;
    let ordered = |kind: u32| matches!(kind, SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY);
    let arrays: Vec<bool> = sections.outsecs.iter().map(|out| ordered(out.sh_type)).collect();
    if !arrays.contains(&true) {
        return Vec::new();
    }
    let of = |(file, object): (usize, &FileRef<'_>)| {
        let entry = |section: usize| {
            let place = sections.placements.get(file)?.get(section)?;
            let out = place.out_sec.output_section()?.index();
            let named = arrays[out] && object.section_geometry(section).0 != 0;
            let out = named.then(|| &sections.outsecs[out])?;
            let priority = bald_elf_replace_zeroed::priority(object.section_name_at(section), &out.name);
            (priority != 0).then_some((bald_elf_replace_zeroed::PRIORITIES, 0, out.addr + place.offset, priority))
        };
        (0..object.sections.len()).filter_map(entry).collect::<Vec<_>>()
    };
    par.iter(files).enumerate().flat_map_iter(of).collect()
}
