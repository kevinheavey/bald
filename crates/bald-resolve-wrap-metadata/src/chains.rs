//! `--wrap=foo --wrap=__wrap_foo`: the second option wraps what the first one makes.
use bald_input_name::NameHashKeys;
use bald_input_types::{FileId, FileRef, GlobalId};
use bald_resolve_types::{Definition, Global, NameIndex, RANK_WEAK, StrongReference, lookup_gidx};
use rustc_hash::{FxHashMap, FxHashSet};

/// The files that refer to a name: the first one, and one with a strong reference.
#[derive(Clone, Copy)]
struct References {
    first: usize,
    strong: Option<usize>,
}

/// The bindings of the names between two options, for those that stay undefined.
#[derive(Default)]
pub struct Chains(Vec<(GlobalId, Option<StrongReference>)>);

impl Chains {
    /// Bind them as LLD does, from the bindings of the inputs. It goes through the options in order:
    /// an undefined `__wrap_foo` also gets the binding of `foo`, and then `foo` gets that of `__real_foo`.
    pub fn new(
        par: &bald_par::Par,
        files: &[FileRef],
        wrap: &[String],
        shards: &NameIndex<'_>,
        keys: &NameHashKeys,
        globals: &[Global],
    ) -> Self {
        let wrapped: FxHashSet<&[u8]> = wrap.iter().map(|name| name.as_bytes()).collect();
        let between = |name: &[u8]| name.strip_prefix(b"__wrap_").is_some_and(|inner| wrapped.contains(inner));
        if !wrap.iter().any(|name| between(name.as_bytes())) {
            return Self::default();
        }
        let mut found = references(par, files, &wrapped);
        let mut defined = FxHashSet::default();
        for &name in &wrapped {
            // LLD also redirects the references in the file of a definition.
            if let Some(id) = lookup_gidx(shards, keys, name)
                && let Definition::Section(symbol) = globals[id.index()].def
            {
                let file = symbol.file.index();
                let strong = (globals[id.index()].rank > RANK_WEAK).then_some(file);
                found.insert(name, References { first: file, strong });
                defined.insert(name);
            }
        }
        let mut strong: FxHashMap<Vec<u8>, bool> =
            found.iter().map(|(name, references)| (name.to_vec(), references.strong.is_some())).collect();
        let mut seen = FxHashSet::default();
        for name in wrap.iter().map(|name| name.as_bytes()).filter(|name| seen.insert(*name)) {
            let Some(&original) = strong.get(name) else {
                continue;
            };
            let outer = [b"__wrap_", name].concat();
            if !defined.contains(outer.as_slice()) {
                *strong.entry(outer).or_insert(false) |= original;
            }
            if let Some(&real) = strong.get(&[b"__real_", name].concat()) {
                strong.insert(name.to_vec(), real);
            }
        }
        let mut chains = Vec::new();
        seen.clear();
        for name in wrap.iter().map(|name| name.as_bytes()).filter(|name| between(name) && seen.insert(*name)) {
            let outer = [b"__wrap_", name].concat();
            let real = [b"__real_", name].concat();
            for (target, sources) in [(name, [&name[b"__wrap_".len()..], &real]), (&outer, [name, &outer])] {
                // A longer chain comes to a wrapped `outer` itself.
                if target == outer && wrapped.contains(target) {
                    continue;
                }
                let mut referring = sources.iter().filter_map(|&source| found.get(source));
                let (Some(id), Some(first)) = (lookup_gidx(shards, keys, target), referring.clone().next()) else {
                    continue;
                };
                let file = referring.find_map(|references| references.strong).unwrap_or(first.first);
                let binding = strong.get(target).copied().unwrap_or(false);
                chains.push((id, binding.then(|| StrongReference::File(FileId::from_usize_unchecked(file)))));
            }
        }
        Self(chains)
    }

    pub fn bind(self, globals: &mut [Global]) {
        for (id, reference) in self.0 {
            let global = &mut globals[id.index()];
            let undefined =
                matches!(global.def, Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { .. });
            let option = matches!(global.strong_ref(), Some(StrongReference::Forced | StrongReference::Expression));
            if undefined && !option {
                global.set_strong_ref(reference);
                global.version_alias = false;
            }
        }
    }
}

/// The undefined references to the wrapped names, and to these with `__wrap_` or `__real_` in front.
fn references<'a>(
    par: &bald_par::Par,
    files: &[FileRef<'a>],
    wrapped: &FxHashSet<&'a [u8]>,
) -> FxHashMap<&'a [u8], References> {
    use rayon::prelude::*;
    let known = |name: &[u8]| {
        wrapped.contains(name)
            || [&b"__wrap_"[..], b"__real_"]
                .iter()
                .any(|prefix| name.strip_prefix(*prefix).is_some_and(|inner| wrapped.contains(inner)))
    };
    let by_file: Vec<Vec<(&'a [u8], bool)>> = par
        .iter(files)
        .map(|file| {
            (file.symbols[file.first_global..].iter())
                .filter(|symbol| symbol.is_undef())
                .map(|symbol| (file.sym_name(symbol), symbol.binding() != bald_elf_types::STB_WEAK))
                .filter(|(name, _)| known(name))
                .collect()
        })
        .collect();
    let mut found = FxHashMap::default();
    for (file, names) in by_file.into_iter().enumerate() {
        for (name, strong) in names {
            let references = found.entry(name).or_insert(References { first: file, strong: None });
            if strong && references.strong.is_none() {
                references.strong = Some(file);
            }
        }
    }
    found
}
