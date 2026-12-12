//! x86-64 LARGE_COMMON retains common merging but allocates in the large-data area.
use anyhow::Result;
use bald_elf_abi::Sym;
use bald_elf_types::{SHT_SYMTAB, STB_GLOBAL, STT_OBJECT};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId, SymbolId};
use bald_resolve_types::{Definition, Resolution};
use bytemuck::Zeroable;
use rustc_hash::FxHashSet;

type OriginalSymbol = [u8; std::mem::size_of::<Sym>()];

/// Read the original section indices before LARGE_COMMON was normalized to COMMON.
fn original_symbols(file: FileRef<'_>) -> &[OriginalSymbol] {
    if !file.section_features.has_large_common() {
        return &[];
    }
    let Some(table) = file.sections.iter().find(|section| section.sh_type == SHT_SYMTAB) else {
        return &[];
    };
    let start = table.sh_offset as usize;
    let Some(bytes) = file.data.get(start..start.saturating_add(table.sh_size as usize)) else {
        return &[];
    };
    bytes.as_chunks().0
}

fn is_large(bytes: &OriginalSymbol) -> bool {
    bytemuck::pod_read_unaligned::<Sym>(bytes).st_shndx == 0xff02
}

fn original_indices(file: FileRef<'_>) -> impl Iterator<Item = usize> {
    original_symbols(file).iter().enumerate().filter_map(|(index, bytes)| is_large(bytes).then_some(index))
}

pub(crate) fn materialize<'a>(
    storage: &'a LinkStorage,
    files: &mut Vec<FileRef<'a>>,
    resolution: &mut Resolution<'a>,
    discarded: &mut Vec<Option<Vec<bool>>>,
) -> Result<Vec<usize>> {
    let count = files.len();
    let mut eligible = ids(files, resolution);
    let mut added = vec![];
    for owner in 0..count {
        if eligible.is_empty() {
            break;
        }
        let source = files[owner];
        let ids: Vec<_> = original_indices(source)
            .filter_map(|index| {
                let id = *resolution.file_globals[owner].get(index.checked_sub(source.first_global)?)?;
                (matches!(resolution.globals[id.index()].def, Definition::Common { .. }) && eligible.remove(&id))
                    .then_some(id)
            })
            .collect();
        if ids.is_empty() {
            continue;
        }
        let file = FileId::from_usize_unchecked(files.len());
        let mut symbols = vec![Sym::zeroed()];
        let mut strtab = vec![0];
        let (mut size, mut alignment) = (0u64, 1u64);
        for &id in &ids {
            let global = &mut resolution.globals[id.index()];
            let Definition::Common { size: extent, align } = global.def else { unreachable!() };
            let align = align.max(1);
            size = size
                .checked_add(align - 1)
                .ok_or_else(|| bald_error::implementation::missing("large COMMON alignment overflows"))?
                & !(align - 1);
            alignment = alignment.max(align);
            symbols.push(Sym {
                st_name: u32::try_from(strtab.len()).map_err(bald_error::implementation::integer)?,
                st_info: (STB_GLOBAL << 4) | STT_OBJECT,
                st_other: global.visibility(),
                st_shndx: 1,
                st_value: size,
                st_size: extent,
            });
            strtab.extend_from_slice(global.name());
            strtab.push(0);
            global.def =
                Definition::Section(InputSymbolId::new(file, SymbolId::from_usize_unchecked(symbols.len() - 1)));
            size = size
                .checked_add(extent)
                .ok_or_else(|| bald_error::implementation::missing("large COMMON storage overflows"))?;
        }
        let owner_id = u32::try_from(owner).map_err(bald_error::implementation::integer)?;
        let object = super::common_object(storage, source, owner_id, symbols, strtab, (size, alignment), true);
        resolution.file_globals.push(storage.with_arena(|arena| arena.copy_slice(&ids)));
        files.push(object);
        discarded.push(None);
        added.push(owner);
    }
    Ok(added)
}

/// Large-common names survive a GNU partial link without allocation.
pub fn ids(files: &[FileRef<'_>], resolution: &Resolution<'_>) -> FxHashSet<GlobalId> {
    let mut large: FxHashSet<_> = files
        .iter()
        .enumerate()
        .flat_map(|(file, object)| {
            original_indices(object).filter_map(move |symbol| {
                symbol
                    .checked_sub(object.first_global)
                    .and_then(|symbol| resolution.file_globals[file].get(symbol))
                    .copied()
            })
        })
        .collect();
    if large.is_empty() {
        return large;
    }
    for (file, object) in files.iter().enumerate() {
        let original = original_symbols(object);
        for (index, symbol) in object.symbols.iter().enumerate().skip(object.first_global) {
            if symbol.st_shndx == bald_elf_types::SHN_COMMON
                && !original.get(index).is_some_and(is_large)
                && let Some(id) = resolution.file_globals[file].get(index - object.first_global)
            {
                large.remove(id);
            }
        }
    }
    large
}
