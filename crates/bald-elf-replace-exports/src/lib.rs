//! A link that exports by policy (`--export-dynamic`, a dynamic list): the
//! names a patch's objects newly define that the image would export.
mod definers;
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_symtab::Hidden;
use bald_elf_types::{STB_LOCAL, STB_WEAK, STT_FUNC};
use std::sync::Arc;

enum Names {
    All,
    Listed(Box<bald_version_script::DynamicList>),
}

/// The names `changed` defines that `script` makes local: with GNU ld, only in an image with a dynamic section.
pub fn scripted(
    (script, lld, image): (&Option<Arc<bald_version_script::VersionScript>>, bool, &Image<'_>),
    changed: &[Changed<'_>],
) -> rustc_hash::FxHashSet<Vec<u8>> {
    let Some(script) = script.as_ref().filter(|_| lld || image.dynamic.is_some()) else {
        return rustc_hash::FxHashSet::default();
    };
    let defined = |c: &Changed<'_>| -> Vec<Vec<u8>> {
        (c.object.symbols.iter().enumerate())
            .filter(|(_, s)| s.binding() != STB_LOCAL && s.in_section())
            .map(|(i, _)| c.object.symbol_name(i))
            .filter(|name| script.classify(name).is_none())
            .map(<[u8]>::to_vec)
            .collect()
    };
    changed.iter().flat_map(defined).collect()
}

/// Whether the command line names an input itself.
pub type Eager<'a> = &'a dyn Fn(&str) -> bool;

/// Whether `--exclude-libs` keeps what the input at `key` defines from being exported. An input that `eager` does not
/// know and that is no regular archive's member can be a thin archive's.
fn excluded(key: &str, lld: bool, libraries: &[String], eager: Eager<'_>) -> bool {
    match key.strip_suffix(')').and_then(|key| key.rsplit_once('(')) {
        Some((archive, _)) => {
            bald_input_origin::archive_member_is_excluded(archive, archive.len() as u32, libraries, lld)
        }
        None => !libraries.is_empty() && !eager(key),
    }
}

/// Refuse if a function or variable moves between an archive that `--exclude-libs` names and another input: a full link
/// exports it from one of them only. Refuse as well if another definition of a name decides whether it is hidden, and an
/// edit changes that ([`definers`]).
pub fn check(
    (par, image, shelf): (&bald_par::Par, &Image<'_>, &bald_elf_replace_inputs::Shelf<'_, '_, '_>),
    changed: &[Changed<'_>],
    policy: &Option<Arc<Policy>>,
    (lld, libraries, eager): (bool, &[String], Eager<'_>),
) -> Result<(), String> {
    if libraries.is_empty() || image.dynsym.is_none() {
        return Ok(());
    }
    let excluded = |c: &Changed<'_>| excluded(&c.key, lld, libraries, eager);
    let mut owners = rustc_hash::FxHashMap::default();
    for c in changed {
        owners.extend(c.old.globals.keys().map(|name| (name.as_slice(), (c.key.as_str(), excluded(c)))));
    }
    // Which inputs define each name now, and how strongly.
    let mut defined: rustc_hash::FxHashMap<&[u8], Vec<(&str, bool, bool)>> = rustc_hash::FxHashMap::default();
    for c in changed {
        let hides = excluded(c);
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            let name = c.object.symbol_name(i);
            if symbol.binding() != STB_LOCAL && symbol.in_section() && owners.contains_key(name) {
                defined.entry(name).or_default().push((&c.key, symbol.binding() == STB_WEAK, hides));
            }
        }
    }
    let crosses = |(name, now): (&&[u8], &Vec<(&str, bool, bool)>)| {
        let (owner, hid) = owners[*name];
        let kept = now.iter().find(|(key, ..)| *key == owner).map(|&(_, weak, _)| weak);
        now.iter()
            .any(|&(key, weak, hides)| key != owner && hides != hid && kept.is_none_or(|kept_weak| kept_weak && !weak))
    };
    match defined.iter().find(|entry| crosses(*entry)) {
        Some((name, _)) => {
            Err(format!("--exclude-libs hides {} in one of the inputs it moves between", String::from_utf8_lossy(name)))
        }
        None => {
            let excluded = |key: &str| self::excluded(key, lld, libraries, eager);
            definers::check((par, image, shelf), changed, policy.as_deref(), (lld, &excluded))
        }
    }
}

/// The version script, the archives of `--exclude-libs`, and whether the command line names an input itself.
pub type Withholding<'a> = (&'a Option<Arc<bald_version_script::VersionScript>>, &'a [String], Eager<'a>);

/// The names that objects of a patch placed in `state` bring into the image and that it does not export, though they are
/// global.
pub fn withheld(
    (image, state): (&Image<'_>, &bald_elf_replace_state::State),
    changed: &[Changed<'_>],
    (script, libraries, eager): Withholding<'_>,
) -> Vec<Vec<u8>> {
    let scripted = scripted((script, false, image), changed);
    let mut names = Vec::new();
    for c in changed {
        let Some(placed) = state.objects.iter().find(|object| object.key == c.key) else { continue };
        let hides = excluded(&c.key, false, libraries, eager);
        let new = placed.names.iter().filter(|name| !c.old.globals.contains_key(&name.name));
        let held = new.filter(|name| hides || matches!(name.visibility, 1 | 2) || scripted.contains(&name.name));
        names.extend(held.map(|name| name.name.clone()));
    }
    names
}

pub struct Policy {
    names: Names,
    /// The link's version script: a name it makes local is not exported.
    script: Option<Arc<bald_version_script::VersionScript>>,
    /// Whether a patch may add them: not where a version script or
    /// `--exclude-libs` hides names again.
    pub grows: bool,
}

impl Policy {
    pub fn of(elf: &bald_args_elf::ElfArgs, script: Option<Arc<bald_version_script::VersionScript>>) -> Option<Self> {
        // A shared library exports every default-visibility definition.
        let shared = elf.output_kind == bald_args_elf::OutputKind::Shared;
        let names = if elf.linking.export_dynamic || shared {
            Names::All
        } else {
            Names::Listed(Box::new(elf.dynamic.dynamic_list.clone()?))
        };
        // A script without named versions only says which names stay
        // global, and every export is of the base version.
        let plain = script.as_ref().is_none_or(|script| {
            (elf.linking.export_dynamic || shared) && elf.dynamic.dynamic_list.is_none() && !script.has_named_version()
        });
        let grows = plain && elf.dynamic.exclude_libs.is_empty();
        Some(Self { names, script, grows })
    }

    /// How the image's link writes `changed`'s hidden global definitions in
    /// `.symtab`, and those among them it makes local one by one: GNU links
    /// leave them global unless they export dynamically, and then make
    /// local the ones a dynamic list asks for.
    pub fn hidden(policy: Option<&Self>, lld: bool, dynamic: bool, changed: &[Changed<'_>]) -> (Hidden, Vec<Vec<u8>>) {
        match policy.map(|policy| &policy.names).filter(|_| dynamic && !lld) {
            _ if lld => (Hidden::Local, Vec::new()),
            Some(Names::All) => (Hidden::LocalDefault, Vec::new()),
            Some(Names::Listed(list)) => {
                let hidden = |c: &Changed<'_>| -> Vec<Vec<u8>> {
                    (c.object.symbols.iter().enumerate())
                        .filter(|(_, s)| s.binding() != STB_LOCAL && s.in_section() && matches!(s.visibility(), 1 | 2))
                        .map(|(i, s)| (c.object.symbol_name(i), s.kind() != STT_FUNC))
                        .filter(|&(name, data)| list.matches(name, data))
                        .map(|(name, _)| name.to_vec())
                        .collect()
                };
                (Hidden::Global, changed.iter().flat_map(hidden).collect())
            }
            None => (Hidden::Global, Vec::new()),
        }
    }

    /// Whether the policy exports a default-visibility definition of `name`.
    pub fn exports(&self, name: &[u8], data: bool) -> bool {
        if self.script.as_ref().is_some_and(|script| script.classify(name).is_none()) {
            return false;
        }
        match &self.names {
            Names::All => true,
            Names::Listed(list) => list.matches(name, data),
        }
    }

    /// The definitions `changed` adds that a full link would export.
    pub fn added(
        &self,
        par: &bald_par::Par,
        image: &Image<'_>,
        changed: &[Changed<'_>],
    ) -> Result<Vec<Vec<u8>>, String> {
        let added = |c: &Changed<'_>| -> Vec<(Vec<u8>, bool)> {
            (c.object.symbols.iter().enumerate())
                .filter(|(_, s)| s.binding() != STB_LOCAL && s.in_section() && matches!(s.visibility(), 0 | 3))
                .map(|(i, s)| (c.object.symbol_name(i).to_vec(), s.kind() != STT_FUNC))
                .collect()
        };
        let defined: Vec<(Vec<u8>, bool)> = changed.iter().flat_map(added).collect();
        let known = image.globals(par, &defined.iter().map(|(name, _)| name.as_slice()).collect());
        let new = defined.into_iter().filter(|(name, data)| !known.contains_key(name) && self.exports(name, *data));
        let new: Vec<Vec<u8>> = new.map(|(name, _)| name).collect();
        // A name the image holds as a local was hidden by another object's
        // view of it, which a full link would merge into this one's.
        let hidden = image.symtab.filter(|_| !new.is_empty()).and_then(|table| {
            let locals = image.elf.symbols(par, table)?.into_iter().filter(|symbol| symbol.binding() == STB_LOCAL);
            locals.filter_map(|symbol| image.elf.symbol_name(table, symbol)).find(|name| new.iter().any(|n| n == name))
        });
        if let Some(name) = hidden {
            return Err(format!("the image would export {}", String::from_utf8_lossy(name)));
        }
        match new.first().filter(|_| !self.grows) {
            Some(name) => Err(format!("the image would export {}", String::from_utf8_lossy(name))),
            None => Ok(new),
        }
    }
}
