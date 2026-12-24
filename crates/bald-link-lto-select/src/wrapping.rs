//! LLVMgold wrapping barriers and post-codegen reference identities.
use bald_input_types::RawInput;
use bald_lto_abi::{LDPK_COMMON, LDPK_DEF, LDPK_UNDEF, LDPK_WEAKUNDEF, PluginSym};
use bald_lto_resolution::ClaimedFile;
use bald_resolve_types::merge_visibility;
use bald_script_name::Name;
use rustc_hash::{FxHashMap, FxHashSet};

/// Preserve only configured strong IR bindings, once per wrapped name.
/// Inspect only selected modules, before codegen can weaken their symbols.
pub fn strong_definitions<'a>(symbols: impl Iterator<Item = &'a PluginSym>, wrap: &[String]) -> Vec<Vec<u8>> {
    if wrap.is_empty() {
        return Vec::new();
    }
    let mut pending: FxHashSet<&[u8]> = wrap.iter().map(|name| name.as_bytes()).collect();
    symbols
        .filter(|symbol| matches!(symbol.kind, LDPK_DEF | LDPK_COMMON) && pending.remove(symbol.name.as_slice()))
        .map(|symbol| symbol.name.clone())
        .collect()
}

/// GNU ld gives a wrapped reference's visibility to the name the reference
/// reaches: `foo`'s to `__wrap_foo`, and `__real_foo`'s to `foo`. The
/// original definition keeps its own. ld.lld merges it into `foo`.
pub fn move_reference_visibility(claimed: &mut [ClaimedFile<'_>], wrap: &[String], lld: bool) {
    if lld || wrap.is_empty() {
        return;
    }
    let targets: FxHashMap<Vec<u8>, Vec<u8>> = wrap
        .iter()
        .flat_map(|name| [(name.clone(), format!("__wrap_{name}")), (format!("__real_{name}"), name.clone())])
        .map(|(from, to)| (from.into_bytes(), to.into_bytes()))
        .collect();
    let mut moved: FxHashMap<&[u8], u8> = FxHashMap::default();
    for symbol in claimed.iter_mut().filter(|file| !file.probed()).flat_map(|file| &mut file.symbols) {
        if matches!(symbol.kind, LDPK_UNDEF | LDPK_WEAKUNDEF)
            && symbol.visibility != 0
            && let Some(to) = targets.get(symbol.name.as_slice())
        {
            let target = moved.entry(to).or_insert(0);
            *target = merge_visibility(*target, std::mem::take(&mut symbol.visibility));
        }
    }
    if moved.is_empty() {
        return;
    }
    for symbol in claimed.iter_mut().filter(|file| !file.probed()).flat_map(|file| &mut file.symbols) {
        if let Some(&visibility) = moved.get(symbol.name.as_slice())
            && symbol.definition_rank().is_some()
        {
            symbol.visibility = merge_visibility(symbol.visibility, visibility);
        }
    }
}

/// Which `--wrap` names, bare or as `__real_name`, the IR leaves undefined.
/// A few names are searched for one by one; for more, one pass finds all.
pub struct References<'a> {
    claimed: &'a [ClaimedFile<'a>],
    weak: bool,
    found: Option<FxHashSet<&'a [u8]>>,
}
impl<'a> References<'a> {
    /// `weak` counts weak references as well.
    pub fn new(claimed: &'a [ClaimedFile<'a>], wrap: &[String], weak: bool) -> Self {
        let mut references = Self { claimed, weak, found: None };
        if wrap.len() > 8 {
            let wrapped: FxHashSet<&[u8]> = wrap.iter().map(|name| name.as_bytes()).collect();
            let found = references.undefined().filter(|name| {
                wrapped.contains(name) || name.strip_prefix(b"__real_").is_some_and(|name| wrapped.contains(name))
            });
            references.found = Some(found.collect());
        }
        references
    }
    fn undefined(&self) -> impl Iterator<Item = &'a [u8]> {
        let weak = self.weak;
        self.claimed
            .iter()
            .flat_map(|file| &file.symbols)
            .filter(move |symbol| symbol.kind == LDPK_UNDEF || weak && symbol.kind == LDPK_WEAKUNDEF)
            .map(|symbol| symbol.name.as_slice())
    }
    pub fn contains(&self, name: &[u8]) -> bool {
        match &self.found {
            Some(found) => found.contains(name),
            None => self.undefined().any(|undefined| undefined == name),
        }
    }
}

pub fn optimizer_names(raw: &[RawInput<'_>], configured: &[String], wrapped: &[String]) -> Vec<String> {
    if wrapped.is_empty() {
        return configured.to_vec();
    }
    let candidates: FxHashSet<&[u8]> = wrapped.iter().map(|name| name.as_bytes()).collect();
    let mut originals = FxHashSet::default();
    for input in raw {
        let RawInput::Lto(input) = input else { continue };
        let Some(symbols) = input.syms else {
            // Opaque plugins still need the conservative callback contract.
            return configured.to_vec();
        };
        for symbol in symbols {
            if candidates.contains(symbol.name()) {
                originals.insert(symbol.name());
            }
        }
    }
    // LLVMgold also marks __wrap_original externally visible for every
    // callback name. Without an IR original that barrier merely roots a dead
    // wrapper and any __real_ calls inside it. An undefined original still
    // needs that barrier: its wrapper may be defined in the referencing IR
    // module, where otherwise LLVM could delete it before native wrapping.
    configured
        .iter()
        .filter(|name| !candidates.contains(name.as_bytes()) || originals.contains(name.as_bytes()))
        .cloned()
        .collect()
}

/// Final surviving-IR diagnostic names use the same renames as native
/// references: a call to a wrapped `foo` needs `__wrap_foo`, not `foo`.
/// Keep the original provenance unchanged until codegen finishes.
pub fn undefined(names: Vec<&[u8]>, wrap: &[String]) -> Vec<Name> {
    if wrap.is_empty() {
        return names.into_iter().map(Into::into).collect();
    }
    let mut renamed = FxHashMap::default();
    for name in wrap {
        renamed.insert(name.as_bytes().to_vec(), Name::from(format!("__wrap_{name}")));
        renamed.insert(format!("__real_{name}").into_bytes(), Name::from(name.as_str()));
    }
    names.into_iter().map(|name| renamed.get(name).cloned().unwrap_or_else(|| name.into())).collect()
}

/// Keep each wrapper of a runtime libcall referenced: code generation may
/// call the libcall (a `memcpy` the IR only had as an intrinsic), which
/// `--wrap` sends to the wrapper. LLD let LTO drop an otherwise unused
/// bitcode wrapper and then reported it undefined (LLD #225546).
pub fn keep_libcall_wrappers(
    mut runtime: bald_link_lto_plugin::runtime::Runtime,
    wrap: &[String],
) -> bald_link_lto_plugin::runtime::Runtime {
    let wrappers = wrap.iter().filter(|name| runtime.calls.contains(name.as_bytes()));
    let wrappers: Vec<Name> = wrappers.map(|name| Name::from(format!("__wrap_{name}"))).collect();
    runtime.names.extend(wrappers);
    runtime
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn references_answer_the_same_for_a_few_and_for_many_wraps() {
        let kinds = [LDPK_UNDEF, LDPK_WEAKUNDEF, LDPK_DEF, LDPK_COMMON];
        let file = |file: usize| ClaimedFile {
            id: bald_lto_abi::PluginId(0).claim(bald_lto_abi::LocalHandle(file)),
            mode: bald_lto_resolution::ClaimMode::Loaded,
            name: "ir.o",
            position: bald_lto_comdat::Place::at(file),
            symbols: (0..12)
                .map(|i| {
                    let prefix = ["", "__real_", "__wrap_"][(file + i) % 3];
                    let name = format!("{prefix}f{}", (file * 5 + i * 7) % 40).into_bytes();
                    let kind = kinds[(file + i * 3) % 4];
                    PluginSym { name, kind, visibility: 0, size: 0, has_comdat: false }
                })
                .collect(),
            excluded: false,
        };
        let claimed: Vec<_> = (0..6).map(file).collect();
        let wrap: Vec<_> = (0..45).map(|i| format!("f{i}")).collect();
        for weak in [false, true] {
            let many = References::new(&claimed, &wrap, weak);
            let few = References::new(&claimed, &wrap[..1], weak);
            assert!(many.found.is_some() && few.found.is_none());
            for name in wrap.iter().flat_map(|name| [name.clone(), format!("__real_{name}")]) {
                assert_eq!(many.contains(name.as_bytes()), few.contains(name.as_bytes()), "{name}");
            }
        }
    }
}
