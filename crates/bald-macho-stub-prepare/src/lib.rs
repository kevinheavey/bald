//! A parsed stub made ready to link against: its `$ld$` directives
//! applied, and the libraries it inlines either dropped, left to an outside
//! search, or split out into dylibs of their own.

use bald_macho_dylib::MachoDylib;
use bald_macho_dylib_directives as directives;
use bald_macho_dylib_search::is_public_location;
use rustc_hash::FxHashSet;

/// Apply directives after recording public locations, and process every stub's
/// inline documents with the same external-search precedence.
pub fn prepare(
    dylib: &mut MachoDylib,
    target: directives::Target,
    app_extension_safe: bool,
    public: &impl Fn(&str) -> bool,
    external: &impl Fn(&str) -> bool,
) -> (Vec<MachoDylib>, FxHashSet<Vec<u8>>, usize) {
    let locations: Vec<_> =
        dylib.inlined.iter().map(|lib| (lib.install_name.clone(), public(&lib.install_name))).collect();
    let separate: Vec<bool> = (dylib.inlined.iter().zip(&locations))
        .map(|(inlined, &(_, public))| public && !inlined.allowable_clients)
        .collect();
    let (mut implicit, hidden) = directives::apply_with_hidden(dylib, target, &separate);
    let redirected = implicit.len();
    if let Some(first) = dylib.inlined.first() {
        dylib.own_exports = first.exports.start;
    }
    let strong =
        if dylib.inlined.is_empty() { FxHashSet::default() } else { strong_own_exports(dylib, &dylib.weak_exports) };
    let mut unsafe_inlined = Vec::new();
    let plain = own_plain_exports_of_merged_thread_locals(dylib);
    for (inlined, (original, public)) in std::mem::take(&mut dylib.inlined).into_iter().zip(locations).rev() {
        let external = inlined.reexported && external(&original);
        if !inlined.reexported || external {
            dylib.exports.drain(inlined.exports);
            dylib.weak_exports.drain(inlined.weak_exports);
            dylib.thread_local_exports.drain(inlined.thread_local_exports);
            if external {
                dylib.reexported.push(original);
            }
        } else if !inlined.allowable_clients && public {
            implicit.push(split_inlined(dylib, inlined));
        } else {
            if !inlined.allowable_clients && is_public_location(&original) {
                let exports = dylib.exports[inlined.exports].iter().cloned();
                dylib.flat_inherited.extend(exports);
            }
            if app_extension_safe && inlined.app_extension_unsafe {
                // Part of the stub's library from here on, so the link would
                // not learn of it.
                let name = inlined.install_name;
                unsafe_inlined.push(format!("using '-application_extension' with unsafe dylib: {name}"));
            }
        }
    }
    dylib.warnings.extend(unsafe_inlined.into_iter().rev());
    if !strong.is_empty() {
        dylib.weak_exports.retain(|name| !strong.contains(name.as_slice()));
    }
    if !plain.is_empty() {
        dylib.thread_local_exports.retain(|name| !plain.contains(name.as_slice()));
    }
    (implicit, hidden, redirected)
}

/// Whether a stub's inlined `library` is one a program can link by itself.
fn inlines_public(library: &bald_macho_dylib::Inlined) -> bool {
    !library.allowable_clients && is_public_location(&library.install_name)
}

/// The exports of the public libraries a stub inlines and re-exports.
pub fn inlined_public_exports(dylib: &MachoDylib) -> FxHashSet<Vec<u8>> {
    (dylib.inlined.iter().filter(|library| library.reexported && inlines_public(library)))
        .flat_map(|library| &dylib.exports[library.exports.clone()])
        .cloned()
        .collect()
}

/// Which of a stub's exports are those of inlined libraries that nothing
/// re-exports, or of public ones, which are dylibs of their own; the public
/// ones' names; and where the weak names of both lie.
pub fn separate_inlined(
    dylib: &MachoDylib,
    implicit_dylibs: bool,
) -> (Vec<bool>, FxHashSet<Vec<u8>>, Vec<std::ops::Range<usize>>) {
    let (mut inlined, mut public, mut weak) = (vec![false; dylib.exports.len()], FxHashSet::default(), Vec::new());
    for library in &dylib.inlined {
        if !library.reexported || implicit_dylibs && inlines_public(library) {
            inlined[library.exports.clone()].fill(true);
            weak.push(library.weak_exports.clone());
            if library.reexported {
                public.extend(dylib.exports[library.exports.clone()].iter().cloned());
            }
        }
    }
    (inlined, public, weak)
}

/// Move a library a stub inlines out of the stub, into a dylib of its own.
fn split_inlined(stub: &mut MachoDylib, inlined: bald_macho_dylib::Inlined) -> MachoDylib {
    let exports: Vec<Vec<u8>> = stub.exports.drain(inlined.exports).collect();
    MachoDylib {
        app_extension_unsafe: inlined.app_extension_unsafe,
        warnings: Vec::new(),
        dead_strippable: false,
        thread_local_exports: stub.thread_local_exports.drain(inlined.thread_local_exports).collect(),
        install_name: inlined.install_name,
        own_exports: exports.len(),
        exports,
        weak_exports: stub.weak_exports.drain(inlined.weak_exports).collect(),
        reexported: Vec::new(),
        compatibility_version: inlined.compatibility_version,
        current_version: inlined.current_version,
        inlined: Vec::new(),
        allowable_clients: Vec::new(),
        parent_umbrella: None,
        flat_inherited: Vec::new(),
    }
}

/// The library's own exports that are not thread-local but that an inlined
/// document lists as thread-local: its own definition is the one bound.
fn own_plain_exports_of_merged_thread_locals(dylib: &MachoDylib) -> FxHashSet<Vec<u8>> {
    let Some(first) = dylib.inlined.first() else {
        return FxHashSet::default();
    };
    let own_tls = first.thread_local_exports.start;
    if own_tls == dylib.thread_local_exports.len() {
        return FxHashSet::default();
    }
    let inlined: FxHashSet<&[u8]> = dylib.thread_local_exports[own_tls..].iter().map(Vec::as_slice).collect();
    let own: FxHashSet<&[u8]> = dylib.thread_local_exports[..own_tls].iter().map(Vec::as_slice).collect();
    let end = first.exports.start.min(dylib.exports.len());
    dylib.exports[..end]
        .iter()
        .filter(|name| inlined.contains(name.as_slice()) && !own.contains(name.as_slice()))
        .cloned()
        .collect()
}

/// Under `-flat_namespace`, note the exports `into` is about to absorb from a
/// library that keeps them if it is linked in its own right: a dependency
/// (`only_loaded`), or a public re-export, which a two-level link would give
/// a load command of its own.
pub fn inherit_flat(into: &mut MachoDylib, nested: &MachoDylib, only_loaded: bool) {
    if only_loaded || nested.allowable_clients.is_empty() && is_public_location(&nested.install_name) {
        into.flat_inherited.extend(nested.exports.iter().cloned());
    }
}

/// Give `into` the exports of a private library it re-exports.
pub fn absorb(into: &mut MachoDylib, nested: &mut MachoDylib) {
    let strong = strong_own_exports(into, &nested.weak_exports);
    nested.weak_exports.retain(|name| !strong.contains(name.as_slice()));
    let strong = strong_own_exports(into, &nested.thread_local_exports);
    nested.thread_local_exports.retain(|name| !strong.contains(name));
    into.thread_local_exports.append(&mut nested.thread_local_exports);
    into.exports.append(&mut nested.exports);
    into.weak_exports.append(&mut nested.weak_exports);
    into.flat_inherited.append(&mut nested.flat_inherited);
}

/// Own strong exports outrank weak copies reexported by this library.
pub fn strong_own_exports(dylib: &MachoDylib, candidates: &[Vec<u8>]) -> FxHashSet<Vec<u8>> {
    if candidates.is_empty() {
        return FxHashSet::default();
    }
    let own = dylib.inlined.first().map_or(dylib.own_exports, |lib| lib.exports.start).min(dylib.exports.len());
    let weak_end = dylib.inlined.first().map_or(dylib.weak_exports.len(), |lib| lib.weak_exports.start);
    let weak: FxHashSet<&[u8]> = dylib.weak_exports[..weak_end].iter().map(Vec::as_slice).collect();
    let candidates: FxHashSet<&[u8]> = candidates.iter().map(Vec::as_slice).collect();
    dylib.exports[..own]
        .iter()
        .filter(|name| candidates.contains(name.as_slice()) && !weak.contains(name.as_slice()))
        .cloned()
        .collect()
}
