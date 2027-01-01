//! Allocate file-selected COMMON through ordinary section placement. The
//! unqualified COMMON fast path continues to allocate one replayed block.

pub mod large;

use anyhow::Result;
use bald_args_elf::SortCommon;
use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHN_COMMON, SHT_NOBITS, STB_GLOBAL, STT_OBJECT};
use bald_error::implementation::integer_context as int_context;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId, ObjectFile, SymbolId, SymbolValue};
use bald_resolve_types::{Definition, Resolution};
use bald_script_claim::Claim;
use bald_script_sections::{Command, Place, SecCommand, Sections};
use bald_section_class::SectionClass;
use bytemuck::Zeroable;
use rustc_hash::FxHashMap;

/// The end of the TLS commons among `common_offsets` (their block offsets),
/// which sizes the TLS image they extend; 0 with none.
pub fn tls_bytes(common_offsets: &[(GlobalId, u64)], resolution: &Resolution<'_>) -> u64 {
    common_offsets
        .iter()
        .filter_map(|(id, off)| {
            let g = &resolution.globals[id.index()];
            let Definition::Common { size, .. } = g.def else { return None };
            (g.tls & bald_resolve_types::TLS_COMMON != 0).then(|| off + size)
        })
        .max()
        .unwrap_or(0)
}
/// File selectors make ownership relevant, even when later specs are universal.
fn class_common(script: &Sections) -> bool {
    script
        .classes
        .as_deref()
        .is_some_and(|classes| classes.values().any(|class| class.inputs.iter().any(|input| input.common)))
}
pub fn selected(script: &Sections) -> bool {
    class_common(script) || selected_by_command(script)
}

fn selected_by_command(script: &Sections) -> bool {
    let specific = |spec: &bald_script_sections::InputSpec| {
        spec.common
            && (!spec.file.is_any()
                || !spec.exclude.is_empty()
                || !spec.sections().is_empty()
                || spec.file.scopes().is_some_and(|scope| scope.common_is_selected()))
    };
    script.commands().iter().enumerate().any(|(index, command)| match command {
        Command::Discard(specs) => specs.iter().any(specific),
        Command::Output(output) if !script.dropped(index) => {
            output.body.iter().any(|item| matches!(item, SecCommand::Input(spec) if specific(spec)))
        }
        Command::Assign(_) | Command::Output(_) | Command::Assert(..) => false,
    })
}

/// One owning input matched by the default selector already fits the single
/// block allocator. Keep it there, including large file-qualified scripts.
fn requires_storage(script: &Sections, files: &[FileRef], resolution: &Resolution) -> bool {
    if class_common(script) {
        return true;
    }
    if script_commons(script, resolution).next().is_some() {
        return true;
    }
    if !selected_by_command(script) {
        return false;
    }
    let mut inputs = files.iter().filter(|file| file.symbols.iter().any(|symbol| symbol.is_common()));
    let Some(first) = inputs.next() else {
        return false;
    };
    if inputs.next().is_some() {
        return true;
    }
    match (script.common_place_for(Some(first.origin.source(first.name))), script.common_place()) {
        (Some(Place::Discard), _) => false,
        (Some(Place::Into { rank: actual, .. }), Some(Place::Into { rank: default, .. })) => actual != default,
        _ => true,
    }
}

/// The largest COMMON alignment accepted: a COMMON's st_value is its
/// alignment, and a larger one (an object asking for 2^63, say) can only be
/// corrupt input, which would put the storage beyond any loadable address.
const MAX_COMMON_ALIGN: u64 = 1 << 32;

/// Refuse a COMMON whose alignment exceeds [`MAX_COMMON_ALIGN`].
pub fn check_alignments(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    commons: &[&[Common]],
) -> Result<()> {
    let Some(&(id, _, align)) = commons.iter().flat_map(|list| list.iter()).find(|c| c.2 > MAX_COMMON_ALIGN) else {
        return Ok(());
    };
    Err(alignment_error(files, &owners(par, files, resolution), id, resolution.globals[id.index()].name(), align))
}

#[cold]
fn alignment_error(
    files: &[FileRef],
    owners: &FxHashMap<GlobalId, InputSymbolId>,
    id: GlobalId,
    name: &[u8],
    align: u64,
) -> anyhow::Error {
    let file = owners.get(&id).map_or("<unknown>", |owner| files[owner.file.index()].name);
    bald_error::message(
        bald_error_core::ErrorKind::InvalidInput,
        format!(
            "{file}: COMMON symbol `{}` asks for alignment {align:#x}; its st_value is corrupt",
            String::from_utf8_lossy(name),
        ),
    )
    .into_anyhow()
}

/// Largest declarations own merged COMMON; equal sizes keep the first input.
/// A later declaration can raise alignment without changing ownership.
pub fn owners(par: &bald_par::Par, files: &[FileRef], resolution: &Resolution) -> FxHashMap<GlobalId, InputSymbolId> {
    use rayon::prelude::*;
    // Each file's COMMON definitions, found in parallel; merged in file order
    // so the largest, then the first, still owns each name.
    let per_file: Vec<Vec<(GlobalId, InputSymbolId, u64)>> = (par.iter(files).enumerate())
        .map(|(file_index, file)| {
            let mut commons = Vec::new();
            for (local, &id) in resolution.file_globals[file_index].iter().enumerate() {
                let symbol = &file.symbols[file.first_global + local];
                if symbol.st_shndx != SHN_COMMON
                    || !matches!(resolution.globals[id.index()].def, Definition::Common { .. })
                {
                    continue;
                }
                let at = InputSymbolId::new(
                    FileId::from_usize_unchecked(file_index),
                    SymbolId::from_usize_unchecked(file.first_global + local),
                );
                commons.push((id, at, symbol.st_size));
            }
            commons
        })
        .collect();
    let mut found = FxHashMap::<GlobalId, (InputSymbolId, u64)>::default();
    for (id, at, size) in per_file.into_iter().flatten() {
        found
            .entry(id)
            .and_modify(|owner| {
                if size > owner.1 {
                    *owner = (at, size);
                }
            })
            .or_insert((at, size));
    }
    found.into_iter().map(|(id, (file, _))| (id, file)).collect()
}

/// Find self-read COMMON definitions with indexed name probes.
fn script_commons(script: &Sections, resolution: &Resolution) -> impl Iterator<Item = (GlobalId, Definition)> {
    let has_common = resolution.original_script_defs.values().any(|def| matches!(def, Definition::Common { .. }));
    has_common.then(|| script.effective_assignments()).into_iter().flatten().filter_map(move |assignment| {
        let id = resolution.lookup_idx(assignment.name.as_bytes())?;
        let definition = *resolution.original_script_defs.get(&id)?;
        (matches!(definition, Definition::Common { .. }) && assignment.expr.reads_value(&assignment.name))
            .then_some((id, definition))
    })
}

/// Materialize selected COMMON and original storage read by script self assignments.
fn materialize<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    script: Option<&Sections>,
    files: &mut Vec<FileRef<'link>>,
    resolution: &mut Resolution<'link>,
    discarded: &mut Vec<Option<Vec<bool>>>,
    sort: SortCommon,
) -> Result<Vec<usize>> {
    let Some(script) = script.filter(|_| resolution.has_common) else {
        return Ok(Vec::new());
    };
    let originals: Vec<_> = script_commons(script, resolution).collect();
    if originals.is_empty() && !selected(script) {
        return Ok(Vec::new());
    }
    for &(id, definition) in &originals {
        resolution.globals[id.index()].def = definition;
    }
    let result = materialize_owned(par, storage, script, files, resolution, discarded, sort);
    for (id, _) in originals {
        let original = std::mem::replace(&mut resolution.globals[id.index()].def, Definition::LinkerDefined);
        resolution.original_script_defs.insert(id, original);
    }
    result
}

/// One owner's unallocated COMMON definitions. Keep only the original
/// four-byte IDs through both stable sorts and the final file_globals copy.
#[derive(Clone, Default)]
struct CommonGroup(Vec<GlobalId>);

impl CommonGroup {
    fn collect(
        files: usize,
        globals: &[bald_resolve_types::Global<'_>],
        owners: &FxHashMap<GlobalId, InputSymbolId>,
    ) -> Result<Vec<Self>> {
        let mut groups = vec![Self::default(); files];
        for (index, global) in globals.iter().enumerate() {
            if matches!(global.def, Definition::Common { .. }) {
                let id = GlobalId::from_usize_unchecked(index);
                let owner = owners
                    .get(&id)
                    .ok_or_else(|| bald_error::implementation::missing("allocated COMMON has no owning input"))?;
                groups[owner.file.index()].0.push(id);
            }
        }
        Ok(groups)
    }

    /// Sorting reads only pending definitions. Consume the group so the
    /// caller can only copy its IDs after the section assignments are made.
    fn allocate(
        mut self,
        globals: &mut [bald_resolve_types::Global<'_>],
        sort: SortCommon,
        symbol: impl Fn(&GlobalId) -> usize,
        mut emit: impl FnMut(GlobalId, &bald_resolve_types::Global<'_>, u64, u64) -> Result<InputSymbolId>,
    ) -> Result<Vec<GlobalId>> {
        self.order(sort, symbol, |id| {
            // A stale ID is rejected by the allocation loop, even when
            // alignment sorting is disabled or there is only one member.
            if let Definition::Common { align, .. } = globals[id.index()].def { align } else { 0 }
        });
        for &id in &self.0 {
            let global = &mut globals[id.index()];
            let Definition::Common { size, align } = global.def else {
                return Err(bald_error::implementation::missing("COMMON group member already allocated"));
            };
            global.def = Definition::Section(emit(id, global, size, align)?);
        }
        Ok(self.0)
    }

    fn order(&mut self, sort: SortCommon, symbol: impl Fn(&GlobalId) -> usize, alignment: impl Fn(&GlobalId) -> u64) {
        self.0.sort_by_key(symbol);
        match sort {
            SortCommon::None => {}
            SortCommon::Ascending => self.0.sort_by_key(alignment),
            SortCommon::Descending => self.0.sort_by_key(|id| std::cmp::Reverse(alignment(id))),
        }
    }
}

#[test]
fn common_alignment_sort_preserves_source_order_for_ties() {
    assert_eq!(size_of::<CommonGroup>(), size_of::<Vec<GlobalId>>());
    for (sort, want) in
        [(SortCommon::None, [2, 1, 0]), (SortCommon::Ascending, [1, 2, 0]), (SortCommon::Descending, [2, 0, 1])]
    {
        let mut group = CommonGroup((0..3).map(GlobalId::from_u32).collect());
        group.order(sort, |id| 2 - id.index(), |id| [8, 4, 8][id.index()]);
        assert!(group.0.iter().map(|id| id.index()).eq(want));
    }
}

#[test]
fn common_members_are_emitted_before_becoming_section_definitions() {
    let mut globals = [bald_resolve_types::Global::undefined(b"common")];
    globals[0].def = Definition::Common { size: 12, align: 8 };
    let id = GlobalId::from_u32(0);
    let source = InputSymbolId::from_usize_unchecked(1, 1);
    let group = CommonGroup(vec![id]);
    let ids = group
        .allocate(
            &mut globals,
            SortCommon::None,
            |_| 0,
            |_, global, size, align| {
                assert!(matches!(global.def, Definition::Common { .. }));
                assert_eq!((size, align), (12, 8));
                Ok(source)
            },
        )
        .unwrap();
    assert_eq!(globals[0].def.section(), Some(source));
    assert!(
        CommonGroup(ids).allocate(&mut globals, SortCommon::Ascending, |_| 0, |_, _, _, _| unreachable!()).is_err()
    );
}

fn materialize_owned<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    script: &Sections,
    files: &mut Vec<FileRef<'link>>,
    resolution: &mut Resolution<'link>,
    discarded: &mut Vec<Option<Vec<bool>>>,
    sort: SortCommon,
) -> Result<Vec<usize>> {
    let owners = owners(par, files, resolution);
    if owners.is_empty() {
        return Ok(Vec::new());
    }
    let groups = CommonGroup::collect(files.len(), &resolution.globals, &owners)?;
    let mut added = Vec::new();
    for (owner_index, group) in groups.into_iter().enumerate() {
        if group.0.is_empty() {
            continue;
        }
        let source = files[owner_index];
        let file_id = FileId::from_usize_unchecked(files.len());
        if matches!(script.common_home(source.origin.source(source.name)), Some(Place::Discard)) {
            return Err(bald_error::implementation::literal("discarded COMMON reached allocation"));
        }
        let mut symbols = vec![Sym::zeroed()];
        let mut strtab = vec![0];
        let (mut block_size, mut block_align) = (0u64, 1u64);
        let ids = group.allocate(
            &mut resolution.globals,
            sort,
            |id| owners[id].sym.index(),
            |id, global, size, align| {
                let align = align.max(1);
                block_align = block_align.max(align);
                if align > MAX_COMMON_ALIGN {
                    return Err(alignment_error(files, &owners, id, global.name(), align));
                }
                block_size = block_size
                    .checked_add(align - 1)
                    .ok_or_else(|| bald_error::implementation::missing("COMMON alignment overflows"))?
                    & !(align - 1);
                let name_offset =
                    u32::try_from(strtab.len()).map_err(|e| int_context(e, "COMMON symbol names exceed ELF limits"))?;
                strtab.extend_from_slice(global.name());
                strtab.push(0);
                let symbol_index =
                    u32::try_from(symbols.len()).map_err(|e| int_context(e, "too many COMMON symbols"))?;
                symbols.push(Sym {
                    st_name: name_offset,
                    st_info: (STB_GLOBAL << 4) | STT_OBJECT,
                    st_other: global.visibility(),
                    st_shndx: 1,
                    st_value: block_size,
                    st_size: size,
                });
                block_size = block_size
                    .checked_add(size)
                    .ok_or_else(|| bald_error::implementation::missing("COMMON storage overflows"))?;
                Ok(InputSymbolId::new(file_id, SymbolId::from_u32(symbol_index)))
            },
        )?;
        let owner = u32::try_from(owner_index).map_err(|e| int_context(e, "COMMON owner exceeds input limits"))?;
        let object = common_object(storage, source, owner, symbols, strtab, (block_size, block_align), false);
        resolution.file_globals.push(storage.with_arena(|arena| arena.copy_slice(&ids)));
        files.push(object);
        discarded.push(None);
        added.push(owner_index);
    }
    Ok(added)
}

/// Both COMMON kinds become a single writable NOBITS input owned by the source file.
fn common_object<'link>(
    storage: &'link LinkStorage,
    source: FileRef<'link>,
    owner: u32,
    symbols: Vec<Sym>,
    strtab: Vec<u8>,
    (block_size, block_align): (u64, u64),
    large: bool,
) -> FileRef<'link> {
    let sections = vec![
        Shdr::zeroed(),
        Shdr {
            sh_name: 1,
            sh_type: SHT_NOBITS,
            sh_flags: SHF_ALLOC | SHF_WRITE | if large { 0x1000_0000 } else { 0 },
            sh_size: block_size,
            sh_addralign: block_align,
            ..Shdr::zeroed()
        },
    ];
    let sections = storage.retain(sections).as_slice();
    let class = storage.retain(sections.iter().map(SectionClass::of).collect::<Vec<_>>()).as_slice();
    storage.retain_no_drop(ObjectFile {
        cache_record: None,
        common_storage: std::num::NonZeroU32::new(owner + 1),
        section_features: if large { source.section_features } else { Default::default() },
        has_deplibs: false,
        attributes_section: None,
        sections,
        shstrtab: if large { b"\0LARGE_COMMON\0" } else { b"\0COMMON\0" },
        sec_name_lens: &[],
        sec_class: class,
        symbols: storage.retain(symbols).as_slice(),
        strtab: storage.retain(strtab).as_slice(),
        shndx_ext: &[],
        first_global: 1,
        relas: bald_input_relocations::RelaTables::empty(),
        lazy_relas: &[],
        local_frames: None,
        alloc_rela_count: 0,
        comdat_groups: &[],
        comdat_order: &[],
        gsym_meta: &[],
        copied_bytes: 0,
        merge_bytes: 0,
        versioned_globals: false,
        symbol_features: Default::default(),
        has_merge_symbol: false,
        may_have_link_order: false,
        decompressed: None,
        ..*source
    })
}

/// COMMON remains a writable input for ONLY_IF tests even when its symbols
/// lose to strong definitions. Each input's file selector still applies;
/// section flag filters see GNU's zero COMMON flags.
pub fn constrained_inputs(
    par: &bald_par::Par,
    script: &Sections,
    files: &[FileRef],
    live: Option<&Resolution>,
) -> Vec<(bool, Vec<u32>)> {
    // Only an ONLY_IF output can be met, and few scripts have one.
    let constrained = |command: &Command| matches!(command, Command::Output(output) if output.only_if_write.is_some());
    if live.is_some_and(|resolution| !resolution.has_common) || !script.commands().iter().any(constrained) {
        return Vec::new();
    }
    let live_files = live.map(|resolution| {
        let mut mask = vec![false; files.len()];
        for owner in owners(par, files, resolution).into_values() {
            mask[owner.file.index()] = true;
        }
        mask
    });
    let mut met = Vec::new();
    for (_, file) in files.iter().enumerate().filter(|(index, file)| {
        live_files.as_ref().map_or_else(|| file.symbols.iter().any(|symbol| symbol.is_common()), |mask| mask[*index])
    }) {
        let mut descriptions = Vec::new();
        for (index, command) in script.commands().iter().enumerate() {
            match command {
                Command::Discard(specs) if specs.iter().any(|spec| spec.common && spec.matches_common_file(file.origin.source(file.name))) => break,
                Command::Output(output) if output.body.iter().any(|item| matches!(item, SecCommand::Input(spec) if spec.common && spec.matches_common_file(file.origin.source(file.name)) && spec.matches_flags(script.common_flags()))) => {
                    if output.only_if_write.is_none() { break; }
                    descriptions.push(index as u32);
                }
                Command::Assign(_) | Command::Output(_) | Command::Discard(_) | Command::Assert(..) => {},
            }
        }
        if !descriptions.is_empty() {
            met.push((true, descriptions));
        }
    }
    met
}

/// Ordinary and thread-local COMMONs, in global-id order. Small namespaces
/// retain the serial single-pass partition; large ones scan over the pool.
pub fn definitions(par: &bald_par::Par, resolution: &Resolution<'_>) -> (Vec<Common>, Vec<Common>) {
    use rayon::prelude::*;
    let common = |(index, global): (usize, &bald_resolve_types::Global<'_>)| {
        let Definition::Common { size, align } = global.def else { return None };
        Some((GlobalId::from_usize_unchecked(index), size, align, global.tls & bald_resolve_types::TLS_COMMON != 0))
    };
    fn split(entries: impl Iterator<Item = (GlobalId, u64, u64, bool)>) -> (Vec<Common>, Vec<Common>) {
        let mut ordinary = Vec::with_capacity(entries.size_hint().0);
        let mut tls = Vec::new();
        for (id, size, align, is_tls) in entries {
            if is_tls { &mut tls } else { &mut ordinary }.push((id, size, align));
        }
        (ordinary, tls)
    }
    if resolution.globals.len() < 16_384 {
        return split(resolution.globals.iter().enumerate().filter_map(common));
    }
    let all: Vec<_> = par.iter(&resolution.globals).enumerate().filter_map(common).collect();
    split(all.into_iter())
}

/// A COMMON definition's id, size and alignment.
pub type Common = (GlobalId, u64, u64);

/// Lay out `commons` one after another from `start`, recording each offset;
/// returns the end and the largest alignment. A block that runs past the end
/// of the address space is an error: GNU ld and LLD wrap the size and give
/// overlapping symbols in a too-small section.
pub fn pack(commons: &[Common], start: u64, offsets: &mut Vec<(GlobalId, u64)>) -> Result<(u64, u64)> {
    pack_checked(commons, start, offsets).ok_or_else(overflow)
}

#[inline]
fn pack_checked(commons: &[Common], start: u64, offsets: &mut Vec<(GlobalId, u64)>) -> Option<(u64, u64)> {
    let (mut end, mut max_align) = (start, 1);
    for &(global, size, align) in commons {
        max_align = max_align.max(align);
        let offset = bald_arithmetic::checked_align_up_pow2(end, align)?;
        let next = offset.checked_add(size)?;
        offsets.push((global, offset));
        end = next;
    }
    Some((end, max_align))
}

#[test]
fn pack_appends_aligned_offsets_to_an_existing_block() {
    let id = GlobalId::from_u32;
    let mut offsets = vec![(id(9), 0)];
    assert_eq!(pack(&[], 17, &mut offsets).unwrap(), (17, 1));
    let block = [(id(5), 31, 64), (id(1), 43, 128), (id(6), 2, 4)];
    assert_eq!(pack(&block, 17, &mut offsets).unwrap(), (174, 128));
    assert_eq!(offsets, [(id(9), 0), (id(5), 64), (id(1), 128), (id(6), 172)]);
}

#[test]
fn pack_stops_before_a_failing_offset() {
    let first = GlobalId::from_u32(7);
    for (size, align) in [(1, 4), (3, 1), (1, 3)] {
        let block = [(first, u64::MAX - 2, 1), (GlobalId::from_u32(4), size, align)];
        let mut offsets = Vec::new();
        assert!(pack(&block, 0, &mut offsets).is_err());
        assert_eq!(offsets, [(first, 0)]);
    }
}

/// COMMON offsets are relative to their assigned block, including
/// when one of the blocks belongs to the TLS segment.
#[inline]
pub fn value(base: u64, offset: u64) -> SymbolValue {
    SymbolValue::resolved(base + offset)
}

/// Write the non-TLS COMMON block into the global value column.
/// Each ID came from the corresponding entry in the global table.
pub fn assign_values(values: &mut [SymbolValue], base: u64, offsets: &[(GlobalId, u64)]) {
    for &(global, offset) in offsets {
        values[global.index()] = value(base, offset);
    }
}

#[test]
fn install_packed_values_by_global_id() {
    let id = GlobalId::from_u32;
    let mut offsets = Vec::new();
    let mut values = [SymbolValue::resolved(17); 5];
    let base = 1 << 48;
    let block = [(id(3), 31, 64), (id(1), 43, 128)];
    pack(&block, 3, &mut offsets).unwrap();
    assign_values(&mut values, base, &offsets);
    assert_eq!(values.map(SymbolValue::resolved_value), [17, base + 128, 17, base + 64, 17]);
}

/// The error for COMMON storage that does not fit in the address space.
pub fn overflow() -> anyhow::Error {
    anyhow::anyhow!("COMMON symbols overflow the 64-bit address space")
}

/// Put the COMMON symbols at the end of their output section.
fn append_block(
    commons: &[Common],
    output: &mut bald_layout_merge_types::OutputSection,
    offsets: &mut Vec<(GlobalId, u64)>,
) -> Result<()> {
    let (end, align) = pack(commons, output.size, offsets)?;
    output.size = end;
    output.align = output.align.max(align);
    Ok(())
}

/// Allocate the default COMMON block; LLD puts it before ordinary BSS inputs.
pub fn allocate_block(
    par: &bald_par::Par,
    commons: &[(GlobalId, u64, u64)],
    output: (&mut bald_layout_merge_types::OutputSection, bald_layout_merge_types::OutputSectionId),
    placements: &mut [&mut [bald_layout_placement::Placement]],
    offsets: &mut Vec<(GlobalId, u64)>,
    first: bool,
) -> Result<()> {
    let (output, section) = output;
    let input_align = output.align;
    let input_size = if first { std::mem::take(&mut output.size) } else { 0 };
    append_block(commons, output, offsets)?;
    if input_size != 0 {
        let shift = bald_arithmetic::checked_align_up_pow2(output.size, input_align).ok_or_else(overflow)?;
        output.size = shift.checked_add(input_size).ok_or_else(overflow)?;
        let shift_table = |table: &mut &mut [bald_layout_placement::Placement]| {
            // Index so the concurrent target scan never overlaps a mutable borrow of a row.
            for i in 0..table.len() {
                if table[i].out_sec.output_section() == Some(section) {
                    table[i].offset += shift;
                }
            }
        };
        if placements.iter().map(|table| table.len()).sum::<usize>() < 16_384 {
            placements.iter_mut().for_each(shift_table);
        } else {
            use rayon::prelude::*;
            par.iter_mut(placements).for_each(shift_table);
        }
    }
    Ok(())
}

/// Allocate large commons and any file-selected ordinary COMMON blocks.
pub fn materialize_all<'a>(
    par: &bald_par::Par,
    storage: &'a LinkStorage,
    script: Option<&Sections>,
    files: &mut Vec<FileRef<'a>>,
    resolution: &mut Resolution<'a>,
    discarded: &mut Vec<Option<Vec<bool>>>,
    sort: SortCommon,
) -> Result<Vec<usize>> {
    let mut added = large::materialize(storage, files, resolution, discarded)?;
    added.extend(materialize(par, storage, script, files, resolution, discarded, sort)?);
    Ok(added)
}

pub fn requires_all_storage(script: Option<&Sections>, files: &[FileRef<'_>], resolution: &Resolution<'_>) -> bool {
    files.iter().any(|file| file.section_features.has_large_common())
        || script.is_some_and(|script| requires_storage(script, files, resolution))
}

/// Explicit LLD symbol ranks interleave synthetic common chunks with BSS inputs.
/// This runs only when an ordering file and commons are both present.
#[expect(clippy::too_many_arguments)]
pub fn allocate_ordered(
    commons: &[(GlobalId, u64, u64)],
    output: (&mut bald_layout_merge_types::OutputSection, bald_layout_merge_types::OutputSectionId),
    placements: &mut [&mut [bald_layout_placement::Placement]],
    offsets: &mut Vec<(GlobalId, u64)>,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    wanted: &bald_symbol_list::SymbolList,
    deletions: &bald_layout_placement::Deletions,
) -> Result<()> {
    use bald_input_types::InputSectionId;
    let (output, out) = output;
    let ranks: FxHashMap<&[u8], usize> = wanted.iter().enumerate().rev().map(|(i, name)| (name, i)).collect();
    let mut input_ranks: FxHashMap<InputSectionId, usize> = FxHashMap::default();
    for (fi, file) in files.iter().enumerate() {
        for (si, symbol) in file.symbols.iter().enumerate() {
            if let Some(&rank) = ranks.get(file.sym_name(symbol))
                && let Some(section) = file.sym_real_section(si)
            {
                input_ranks
                    .entry(InputSectionId::from_usize_unchecked(fi, section.index()))
                    .and_modify(|old| *old = (*old).min(rank))
                    .or_insert(rank);
            }
        }
    }
    // At equal rank, COMMONs come first in list order, then inputs in
    // offset order, breaking ties by input section.
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    enum Chunk {
        Common(usize, GlobalId),
        Input(u64, InputSectionId),
    }
    let mut chunks = Vec::new();
    for (ci, &(global, size, align)) in commons.iter().enumerate() {
        let rank = ranks.get(resolution.globals[global.index()].name()).copied().unwrap_or(usize::MAX);
        chunks.push((rank, Chunk::Common(ci, global), size, align));
    }
    for (fi, table) in placements.iter().enumerate() {
        for (si, p) in table.iter().enumerate() {
            if p.out_sec.output_section() != Some(out) {
                continue;
            }
            let id = InputSectionId::from_usize_unchecked(fi, si);
            let (size, align) = files[fi].section_geometry(si);
            let rank = input_ranks.get(&id).copied().unwrap_or(usize::MAX);
            chunks.push((rank, Chunk::Input(p.offset, id), size - deletions.total(id), align));
        }
    }
    chunks.sort_by_key(|&(rank, chunk, _, _)| (rank, chunk));
    output.size = 0;
    for (_, chunk, size, align) in chunks {
        output.align = output.align.max(align);
        output.size = bald_arithmetic::checked_align_up_pow2(output.size, align).ok_or_else(overflow)?;
        match chunk {
            Chunk::Common(_, global) => offsets.push((global, output.size)),
            Chunk::Input(_, id) => placements[id.file().index()][id.section().index()].offset = output.size,
        }
        output.size = output.size.checked_add(size).ok_or_else(overflow)?;
    }
    Ok(())
}
