//! What only generated code shows to have been compiled wrongly. Each check
//! can mark the LTO inputs stale once per name or link, so a link that has
//! neither fault compiles once.
use bald_wasm_lto::lto::Lto;
use bald_wasm_object::object::Object;
use bald_wasm_options::Options;
use hashbrown::HashSet;

pub(crate) fn check(
    opts: &Options,
    lto: &mut Lto<'_>,
    objects: &[Object<'_>],
    active: &[bool],
    shared_weak: &HashSet<String>,
) {
    if !opts.shared_memory() && loses_tls(lto, objects, active) {
        lto.keep_tls();
    }
    let bound = module_relative(lto, objects, shared_weak);
    if !bound.is_empty() {
        lto.module_bound.extend(bound);
        lto.invalidate();
    }
}

/// Whether a generated object defines as ordinary data what another object
/// addresses as thread-local. LLVM drops thread-local storage from a module
/// without atomics, and forgets that it has them with its last function.
fn loses_tls(lto: &Lto<'_>, objects: &[Object<'_>], active: &[bool]) -> bool {
    let references: HashSet<&str> = (objects.iter().zip(active))
        .filter(|(_, active)| **active)
        .flat_map(|(object, _)| &object.symbols)
        .filter(|s| s.kind == 1 && s.flags & 0x100 != 0 && s.undefined())
        .map(|s| s.name)
        .collect();
    !references.is_empty()
        && (lto.generated.iter().flat_map(|&object| &objects[object].symbols))
            .any(|s| s.kind == 1 && s.flags & 0x100 == 0 && !s.undefined() && !s.local() && references.contains(s.name))
}

/// The names among `shared_weak`, whose bitcode definitions yielded to a
/// library's, that generated code still reaches at a module-relative address,
/// as Clang's thread-local accesses are for most targets.
fn module_relative(lto: &Lto<'_>, objects: &[Object<'_>], shared_weak: &HashSet<String>) -> HashSet<String> {
    let mut bound = HashSet::new();
    if shared_weak.is_empty() {
        return bound;
    }
    for object in lto.generated.iter().map(|&object| &objects[object]) {
        object.relocations.each_module_relative(|index| {
            if let Some(symbol) = object.symbols.get(index as usize)
                && symbol.undefined()
                && shared_weak.contains(symbol.name)
                && !bound.contains(symbol.name)
            {
                bound.insert(symbol.name.to_owned());
            }
        });
    }
    bound
}
