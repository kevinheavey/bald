//! Separate a driver's choice of version requirement from glibc's
//! search for the definition. This models ordinary initial relocations
//! in a frozen dependency graph on glibc 2.41. No preload,
//! LD_DYNAMIC_WEAK, dlsym or late-loaded objects.
use bald_validate_dynsym::{Export, Library};
use bald_validate_elf::ReadError;
use bald_validate_elf::ReadError::Unsupported;
use object::elf;

pub struct Scope<'a> {
    providers: Vec<&'a Library<'a>>,
    needed: &'a [usize],
    pub loaded: Vec<usize>,
}

impl<'a> Scope<'a> {
    /// The loader starts with all direct dependencies, then scans each
    /// loaded object's dependency list in order. A SONAME loads only once.
    pub fn new(providers: Vec<&'a Library<'a>>, needed: &'a [usize]) -> Result<Self, ReadError> {
        let by_name: std::collections::BTreeMap<_, _> =
            providers.iter().enumerate().map(|(i, p)| (p.soname(), i)).collect();
        if by_name.len() != providers.len() {
            return Err(Unsupported("ambiguous dependency SONAME".into()));
        }
        let mut loaded = needed.to_vec();
        let mut seen: std::collections::BTreeSet<_> = needed.iter().copied().collect();
        let mut next = 0;
        while let Some(&i) = loaded.get(next) {
            let provider = providers.get(i).ok_or("provider index out of bounds")?;
            for &name in provider.needed() {
                let &child = by_name.get(name).ok_or("missing transitive provider")?;
                if seen.insert(child) {
                    loaded.push(child);
                }
            }
            next += 1;
        }
        Ok(Self { providers, needed, loaded })
    }

    /// LLD keeps the type supplied by the first DSO matching a weak
    /// demand. If --as-needed dropped it, no version requirement is
    /// attached to the unversioned import, even if a later DSO survives.
    pub fn dropped(&self, name: &[u8], version: Option<&[u8]>) -> Result<Option<u8>, ReadError> {
        for (index, library) in self.providers.iter().enumerate() {
            if let Some(export) = library.lookup(name, version) {
                if self.needed.contains(&index) {
                    return Ok(None);
                }
                if version.is_some() {
                    return Err("explicit version supplied by a dropped LLD dependency".into());
                }
                if export.symbol.kind != elf::STT_FUNC {
                    return Err(Unsupported("dropped weak non-function".into()));
                }
                return Ok(Some(elf::STT_FUNC));
            }
        }
        Ok(None)
    }

    /// The version owner must supply the required interface. A different
    /// earlier library can still interpose an unversioned definition.
    pub fn runtime(
        &self,
        name: &[u8],
        version: Option<&[u8]>,
        linked: Option<(usize, usize)>,
        kind: u8,
    ) -> Result<Option<(usize, usize)>, ReadError> {
        for &index in &self.loaded {
            let library = self.providers.get(index).ok_or("provider index out of bounds")?;
            let candidate = candidate(library, name, version)?;
            if let Some(e) = candidate {
                let found = Some((index, e.row));
                if found != linked
                    && !(matches!(kind, elf::STT_NOTYPE | elf::STT_FUNC) && e.symbol.kind == elf::STT_FUNC)
                {
                    return Err(Unsupported("non-function runtime interposition".into()));
                }
                return Ok(found);
            }
        }
        if linked.is_some() {
            return Err("missing runtime definition".into());
        }
        Ok(None)
    }
}

pub(super) fn candidate<'a>(
    library: &Library<'a>,
    name: &[u8],
    version: Option<&[u8]>,
) -> Result<Option<Export<'a>>, ReadError> {
    // glibc's eager relocation and lazy PLT paths treat a zero hash as
    // an unversioned lookup, even for a nonempty name. The link still
    // needs that exact version from its owner in DT_VERNEED.
    if let Some(requested) = version.filter(|v| bald_validate_elf::hash::sysv(v) != 0) {
        return Ok(library
            .lookup(name, Some(requested))
            .or_else(|| library.lookup(name, None).filter(|e| e.version.is_none())));
    }
    select(library.exports().iter().filter(|e| e.symbol.name == name).map(|&e| {
        let version = if e.version.is_some() { library.version_index(e.row) } else { Some(elf::VER_NDX_GLOBAL) };
        (e, version)
    }))
    .map_err(|why| Unsupported(why.into()))
}

// glibc elf/dl-lookup.c check_match: a relocation without a version
// name can select version index 2, even with the hidden bit. Later
// non-default versions are not candidates.
fn select<T>(candidates: impl Iterator<Item = (T, Option<u16>)>) -> Result<Option<T>, &'static str> {
    let mut immediate = None;
    let mut fallback = None;
    for (entry, version) in candidates {
        let v = version.ok_or("missing version index evidence")?;
        if v & elf::VERSYM_VERSION <= 2 {
            if immediate.replace(entry).is_some() {
                return Err("order-dependent unversioned lookup");
            }
        } else if v & elf::VERSYM_HIDDEN == 0 && fallback.replace(entry).is_some() {
            return Err("ambiguous default definition");
        }
    }
    Ok(immediate.or(fallback))
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn nondefault_compatibility_and_default_in_either_order() {
    let (old, new): (u16, u16) = kani::any();
    kani::assume((2..0x8000).contains(&old) && (2..0x8000).contains(&new) && old != new);
    let hidden = (1, Some(old | 0x8000));
    let current = (2, Some(new));
    let expected = if old == 2 { 1 } else { 2 };
    assert_eq!(select([hidden, current].into_iter()), Ok(Some(expected)));
    assert_eq!(select([current, hidden].into_iter()), Ok(Some(expected)));
    assert_eq!(select([hidden].into_iter()), Ok((old == 2).then_some(1)));
    kani::cover!(old == 2, "compatibility version selected");
    kani::cover!(new == 2, "non-default version ignored");
}
