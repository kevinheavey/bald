use anyhow::Result;
use bald_args_common::{Input, InputKind, NamedFilePosition, ScriptFile};
use bald_args_values::fnv1a;
use bald_script_sections::Sections;
use rustc_hash::FxHashMap;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy)]
pub struct Search<'a> {
    pub lib_dirs: &'a [PathBuf],
    pub sysroot: Option<&'a Path>,
    pub root: Option<&'a Path>,
}

/// Resolve each unique literal once and splice its first registration at the
/// script position. Index before moving inputs, avoiding repeated argv scans
/// and vector shifts for large literal-selector scripts.
pub fn load_first<'arg>(
    position: NamedFilePosition,
    sections: &mut Sections,
    inputs: &mut Vec<Input<'arg>>,
    search: Search<'_>,
    aux_hash: &mut u64,
) -> Result<()> {
    let names = sections.named_files_bytes();
    if names.is_empty() {
        return Ok(());
    }
    if let [name] = names.as_slice() {
        if let Some((_, file)) = inputs.iter().enumerate().filter_map(FileIndex::of).find(|(path, _)| path == name) {
            let at = file.0;
            file.mark(inputs);
            if at > position.index {
                let input = inputs.remove(at);
                inputs.insert(position.index, input);
            }
        } else {
            inputs.insert(position.index, resolve_input(name, position, search, aux_hash)?);
        }
        return Ok(());
    }
    let mut index = FxHashMap::default();
    for (name, file) in inputs.iter().enumerate().filter_map(FileIndex::of) {
        index.entry(name).or_insert(file);
    }
    let mut seen = BTreeSet::new();
    let mut selected = Vec::new();
    let mut added = Vec::new();
    let mut marked = Vec::new();
    for name in names {
        if !seen.insert(name) {
            continue;
        }
        if let Some(&file) = index.get(name) {
            marked.push(file);
            if file.0 >= position.index {
                selected.push(file.0);
            }
            continue;
        }
        selected.push(inputs.len() + added.len());
        added.push(resolve_input(name, position, search, aux_hash)?);
    }
    drop(index);
    for file in marked {
        file.mark(inputs);
    }
    let original = inputs.len();
    let mut slots: Vec<_> = std::mem::take(inputs).into_iter().chain(added).map(Some).collect();
    inputs.reserve(slots.len());
    for slot in &mut slots[..position.index] {
        inputs.push(slot.take().unwrap());
    }
    for at in selected {
        inputs.push(slots[at].take().unwrap());
    }
    inputs.extend(slots[position.index..original].iter_mut().filter_map(Option::take));
    Ok(())
}

fn marked_file(path: PathBuf) -> InputKind<'static> {
    InputKind::ScriptFile(Box::new(ScriptFile { registration: path.clone(), path, producer: false, literal: true }))
}

/// A literal registration in the original input order, before splicing.
#[derive(Clone, Copy)]
struct FileIndex(usize);

impl FileIndex {
    fn of<'a>((index, input): (usize, &'a Input<'_>)) -> Option<(&'a [u8], Self)> {
        let name = match &input.kind {
            InputKind::File(path) => path.as_bytes(),
            InputKind::NativeFile(path) => path.as_os_str().as_encoded_bytes(),
            InputKind::ScriptFile(file) => file.registration.as_os_str().as_encoded_bytes(),
            InputKind::Lib(_) | InputKind::Framework(_) => return None,
        };
        Some((name, Self(index)))
    }

    fn mark(self, inputs: &mut [Input<'_>]) {
        let kind = &mut inputs[self.0].kind;
        match kind {
            InputKind::ScriptFile(file) => file.literal = true,
            InputKind::File(path) => *kind = marked_file(PathBuf::from(std::mem::take(path).into_owned())),
            InputKind::NativeFile(path) => *kind = marked_file(std::mem::take(path)),
            InputKind::Lib(_) | InputKind::Framework(_) => unreachable!("file indices precede splicing"),
        }
    }
}

fn resolve_input(
    name: &[u8],
    position: NamedFilePosition,
    search: Search<'_>,
    aux_hash: &mut u64,
) -> Result<Input<'static>> {
    let named = bald_script_text::native_path(name).map_err(anyhow::Error::msg)?;
    let found = std::iter::once(named.clone())
        .chain(
            search.lib_dirs.iter().map(|dir| bald_args_values::expand_sysroot_path(dir, search.sysroot).join(&named)),
        )
        .find(|path| bald_chroot::resolve(search.root, path).is_file());
    let resolution = found.as_deref().map_or(0, |path| fnv1a(path.as_os_str().as_encoded_bytes()) | 1);
    *aux_hash = aux_hash.rotate_left(11) ^ fnv1a(name) ^ resolution;
    let path = found.unwrap_or_else(|| named.clone());
    Ok(Input {
        kind: InputKind::ScriptFile(Box::new(ScriptFile { path, registration: named, producer: true, literal: true })),
        direct: false,
        script_applied: false,
        as_needed: position.as_needed,
        copy_needed: false,
        whole_archive: position.whole_archive,
        lazy: position.lazy,
        binary: position.binary,
        link_static: position.link_static,
        weak: false,
        group: 0,
    })
}
