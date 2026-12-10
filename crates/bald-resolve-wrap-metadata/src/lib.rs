//! LLD parses binding/visibility under original names before wrapping references.
use bald_input_name::NameHashKeys;
use bald_input_types::{FileId, FileRef, GlobalId};
use bald_resolve_side::merge_visibility;
use bald_resolve_types::{
    Definition, GlobalTable, NameIndex, RANK_STRONG, RANK_UNDEF, RANK_WEAK, StrongReference, intern_extra, lookup_gidx,
};

pub fn apply<'link>(
    files: &[FileRef<'link>],
    wrap: &[String],
    file_globals: &[&mut [GlobalId]],
    shards: &mut NameIndex<'_>,
    keys: &NameHashKeys,
    globals: &mut GlobalTable<'link>,
) {
    let wrapped: rustc_hash::FxHashSet<_> = wrap.iter().map(|n| n.as_bytes()).collect();
    let undefined = Undefined::find(files, &wrapped, file_globals, globals);
    let mut original_bindings = rustc_hash::FxHashMap::default();
    for (file_index, (file, found)) in files.iter().zip(&undefined).enumerate() {
        for &offset in &found.wrapped {
            let symbol = &file.symbols[file.first_global + offset];
            let id = intern_extra(shards, globals, keys, file.sym_name(symbol));
            if symbol.binding() != 2 && globals.get(id).rank() == RANK_UNDEF {
                globals
                    .get_mut(id)
                    .set_strong_ref(Some(StrongReference::File(FileId::from_usize_unchecked(file_index))));
            }
            *original_bindings.entry(file.sym_name(symbol)).or_insert(false) |= symbol.binding() != 2;
        }
    }
    let mut demands: Vec<(GlobalId, bool, usize)> = Vec::new();
    let direct: Vec<GlobalId> = undefined.iter().flat_map(|found| found.direct.iter().copied()).collect();
    for (file_index, (file, found)) in files.iter().zip(&undefined).enumerate() {
        for &offset in &found.renamed {
            let symbol = &file.symbols[file.first_global + offset];
            let target = file_globals[file_index][offset];
            let original_name = file.sym_name(symbol);
            if original_name.starts_with(b"__real_") && symbol.binding() != 2 {
                let mut global = globals.get_mut(target);
                if global.rank() == RANK_UNDEF {
                    global.set_strong_ref(Some(StrongReference::File(FileId::from_usize_unchecked(file_index))));
                }
            }
            let Some(original) = lookup_gidx(shards, keys, original_name) else {
                continue;
            };
            let visibility = symbol.st_other & 3;
            if visibility != 0 {
                let merged = merge_visibility(globals.get(original).visibility(), visibility);
                globals.get_mut(original).set_visibility(merged);
            }
            if globals.get(target).name().strip_prefix(b"__wrap_") != Some(original_name) {
                continue;
            }
            let original = globals.get(original);
            let strong = if original.rank() == RANK_UNDEF {
                original_bindings.get(original_name).copied().unwrap_or(false)
                    || matches!(original.strong_ref(), Some(StrongReference::Forced))
            } else {
                original.rank() > RANK_WEAK
            };
            if let Some((_, binding, _)) = demands.iter_mut().find(|(id, _, _)| *id == target) {
                *binding |= strong;
            } else {
                demands.push((target, strong, file_index));
            }
        }
    }
    for (target, strong, file) in demands {
        let mut global = globals.get_mut(target);
        if global.rank() != RANK_UNDEF
            || direct.contains(&target)
            || matches!(global.strong_ref(), Some(StrongReference::Forced))
        {
            continue;
        }
        global.set_strong_ref(strong.then(|| StrongReference::File(FileId::from_usize_unchecked(file))));
    }
}

/// One input's undefined globals that `apply` acts on, by offset from its
/// first global, in symbol order.
struct Undefined {
    /// Those spelled as a wrapped name.
    wrapped: Vec<usize>,
    /// Those bound to a global of another name.
    renamed: Vec<usize>,
    /// The `__wrap_` globals it references strongly by their own name: the
    /// only direct references a wrapper demand can meet.
    direct: Vec<GlobalId>,
}
impl Undefined {
    /// Every input's, found in parallel; names are not changed by `apply`.
    fn find(
        files: &[FileRef],
        wrapped: &rustc_hash::FxHashSet<&[u8]>,
        file_globals: &[&mut [GlobalId]],
        globals: &GlobalTable,
    ) -> Vec<Self> {
        use rayon::prelude::*;
        (files.par_iter().zip(file_globals))
            .map(|(file, targets)| {
                let mut found = Self { wrapped: Vec::new(), renamed: Vec::new(), direct: Vec::new() };
                for (offset, symbol) in file.symbols[file.first_global..].iter().enumerate() {
                    if !symbol.is_undef() {
                        continue;
                    }
                    let name = file.global_name(file.first_global + offset);
                    if wrapped.contains(name) {
                        found.wrapped.push(offset);
                    }
                    let target = targets[offset];
                    if globals.get(target).name() != name {
                        found.renamed.push(offset);
                    } else if symbol.binding() != 2 && name.starts_with(b"__wrap_") {
                        found.direct.push(target);
                    }
                }
                found
            })
            .collect()
    }
}

/// Copy real-alias binding only after option roots have been installed.
pub fn transfer<'a>(
    files: &[FileRef],
    shared_references: impl Iterator<Item = (&'a [u8], bool)>,
    wrap: &[String],
    literal_roots: impl Iterator<Item = &'a [u8]>,
    shards: &NameIndex<'_>,
    keys: &NameHashKeys,
    globals: &mut GlobalTable,
) {
    let wrapped: rustc_hash::FxHashSet<_> = wrap.iter().map(|n| n.as_bytes()).collect();
    let mut references = rustc_hash::FxHashMap::default();
    for (index, found) in real_references(files, &wrapped).into_iter().enumerate() {
        for (name, strong) in found {
            let (reference, regular) = references.entry(name).or_insert((None, 1u8));
            *regular |= 1;
            if strong {
                *reference = Some(StrongReference::File(FileId::from_usize_unchecked(index)));
            }
        }
    }
    for (name, _) in shared_references {
        if let Some(original) = name.strip_prefix(b"__real_")
            && wrapped.contains(original)
        {
            references.entry(original).or_insert((None, 0u8));
        }
    }
    // Tag existing real references once; unused option names add no entries.
    for root in literal_roots {
        if !wrapped.contains(root)
            && let Some(name) = root.strip_prefix(b"__real_")
            && wrapped.contains(name)
            && let Some((_, flags)) = references.get_mut(name)
        {
            *flags |= 2;
        }
    }
    for name in &wrapped {
        if !references.contains_key(name)
            && let Some(id) = lookup_gidx(shards, keys, name)
            && matches!(
                globals.get(id).def(),
                Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { .. }
            )
            && !matches!(globals.get(id).strong_ref(), Some(StrongReference::Forced | StrongReference::Expression))
        {
            // All original-name uses were redirected to the wrapper. Without
            // a real alias or option root this is a redundant spelling, not
            // a weak import: leave it out of classification and output tables.
            globals.get_mut(id).set_strong_ref(None);
            globals.get_mut(id).set_def(Definition::WeakUndef);
            globals.get_mut(id).set_version_alias(true);
        }
    }
    for (name, (mut reference, flags)) in references {
        if let Some(id) = lookup_gidx(shards, keys, name) {
            let mut global = globals.get_mut(id);
            // Only a literal real-alias option strengthens an actual regular
            // alias reference. DSO mentions and redirected ordinary uses do not.
            if flags == 3 && reference.is_none() && matches!(global.strong_ref(), Some(StrongReference::Forced)) {
                reference = global.strong_ref();
            }
            global.set_strong_ref(reference);
            if matches!(global.def(), Definition::Section(_)) && matches!(global.rank(), RANK_WEAK | RANK_STRONG) {
                global.set_rank(if reference.is_some() { RANK_STRONG } else { RANK_WEAK });
            }
        }
    }
}

/// Each input's undefined `__real_` references to a wrapped name, in symbol
/// order: (original name, whether the reference is strong). Inputs are
/// scanned in parallel; matches are rare, so callers merge them serially.
fn real_references<'a>(files: &[FileRef<'a>], wrapped: &rustc_hash::FxHashSet<&[u8]>) -> Vec<Vec<(&'a [u8], bool)>> {
    use rayon::prelude::*;
    let reals: Vec<Vec<u8>> = wrapped.iter().map(|name| [b"__real_".as_slice(), name].concat()).collect();
    let routes = bald_name_routes::Routes::new(reals.iter().map(|real| (real.as_slice(), 0)));
    files
        .par_iter()
        .map(|file| {
            let mut found = Vec::new();
            let globals = &file.symbols[file.first_global..];
            if file.gsym_meta.len() == globals.len() {
                // Parse-time lengths and route samples reject nearly every
                // global without reading its name.
                for (sym, meta) in globals.iter().zip(file.gsym_meta) {
                    if routes.find(meta.len, meta.h, || file.sym_name(sym)).is_some() && sym.is_undef() {
                        found
                            .push((&file.sym_name(sym)[b"__real_".len()..], sym.binding() != bald_elf_types::STB_WEAK));
                    }
                }
                return found;
            }
            for sym in globals {
                // Test the prefix in place before measuring the (long) name.
                if sym.is_undef()
                    && file.strtab.get(sym.st_name as usize..).is_none_or(|tail| tail.starts_with(b"__real_"))
                    && let Some(original) = file.sym_name(sym).strip_prefix(b"__real_")
                    && wrapped.contains(original)
                {
                    found.push((original, sym.binding() != bald_elf_types::STB_WEAK));
                }
            }
            found
        })
        .collect()
}

/// Exact wrap mappings with a conservative name-length rejection filter.
pub struct WrapRenames<'link> {
    names: rustc_hash::FxHashMap<&'link [u8], &'link [u8]>,
    lengths: u64,
    max_len: usize,
}

impl<'link> WrapRenames<'link> {
    pub fn new(names: rustc_hash::FxHashMap<&'link [u8], &'link [u8]>) -> Self {
        let (lengths, max_len) = names
            .keys()
            .fold((0u64, 0usize), |(bits, max), name| (bits | (1 << (name.len() % 64)), max.max(name.len())));
        Self { names, lengths, max_len }
    }
    pub fn iter(&self) -> impl Iterator<Item = (&&'link [u8], &&'link [u8])> {
        self.names.iter()
    }

    #[inline]
    pub fn get(&self, name: &[u8]) -> Option<&&'link [u8]> {
        if name.len() > self.max_len || self.lengths & (1 << (name.len() % 64)) == 0 {
            return None;
        }
        self.lookup(name)
    }

    /// Out of line, so the length filter above inlines into hot name loops
    /// and the hash lookup does not.
    #[inline(never)]
    fn lookup(&self, name: &[u8]) -> Option<&&'link [u8]> {
        self.names.get(name)
    }

    pub fn remove(&mut self, name: &[u8]) {
        // Stale length bits only admit extra exact lookups.
        self.names.remove(name);
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}

/// ld.lld's --wrap also sends a file's references through its own defined
/// `foo` to `__wrap_foo` (GNU ld renames only undefined references, as
/// phase 1 did), while `__real_foo` still names `foo`. Only a wrapper that
/// something defines takes them over.
pub fn redirect_wrapped_definitions(
    files: &[bald_input_types::FileRef<'_>],
    resolution: &mut bald_resolve_types::Resolution<'_>,
    wrap: &[String],
) {
    use rayon::prelude::{IntoParallelRefMutIterator, ParallelIterator};
    let renames: rustc_hash::FxHashMap<GlobalId, GlobalId> = (wrap.iter())
        .filter_map(|name| {
            let real = resolution.lookup_idx(name.as_bytes())?;
            let wrapper = resolution.lookup_idx(format!("__wrap_{name}").as_bytes())?;
            (real != wrapper).then_some((real, wrapper))
        })
        .collect();
    if renames.is_empty() {
        return;
    }
    let mut slots: Vec<_> = (files.iter())
        .zip(resolution.file_globals.iter_mut())
        .map(|(file, slots)| (&file.symbols[file.first_global.min(file.symbols.len())..], &mut **slots))
        .collect();
    slots.par_iter_mut().for_each(|(symbols, slots)| {
        for (symbol, slot) in symbols.iter().zip(slots.iter_mut()) {
            if !symbol.is_undef()
                && let Some(&wrapper) = renames.get(slot)
            {
                *slot = wrapper;
            }
        }
    });
}

/// The slots for `Resolution::debug_unwraps`: each reference spelled `foo`
/// that resolves to `__wrap_foo`, where a wrapper replaced it. References
/// spelled `__wrap_foo` or `__real_foo` keep their resolution.
pub fn debug_unwraps(
    files: &[bald_input_types::FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    wrap: &[String],
) -> Vec<bald_resolve_side::DebugUnwrap> {
    use rayon::prelude::{IndexedParallelIterator, IntoParallelRefIterator, ParallelIterator};
    let wrappers: Vec<(GlobalId, &[u8], Option<GlobalId>)> = (wrap.iter())
        .filter_map(|name| {
            let wrapper = resolution.lookup_idx(format!("__wrap_{name}").as_bytes())?;
            let real = resolution.lookup_idx(name.as_bytes());
            (real != Some(wrapper)).then_some((wrapper, name.as_bytes(), real))
        })
        .collect();
    if wrappers.is_empty() {
        return Vec::new();
    }
    (files.par_iter())
        .zip(resolution.file_globals.par_iter())
        .enumerate()
        .flat_map_iter(|(file, (object, slots))| {
            let symbols = &object.symbols[object.first_global.min(object.symbols.len())..];
            let wrappers = &wrappers;
            (symbols.iter().zip(slots.iter()).enumerate()).filter_map(move |(offset, (symbol, slot))| {
                let &(_, _, real) =
                    wrappers.iter().find(|(wrapper, name, _)| wrapper == slot && object.sym_name(symbol) == *name)?;
                Some(bald_resolve_side::DebugUnwrap { file: file as u32, offset: offset as u32, real })
            })
        })
        .collect()
}
