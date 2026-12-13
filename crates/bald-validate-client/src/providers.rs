//! Derive the ordered scope from actual references. A weak undefined
//! reference can bind to a retained provider, but never retains one.
use crate::Dependency;
use bald_validate_dynsym::Export;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Access {
    Got,
    Plt,
    Direct,
    Copy,
    DynamicPointer,
}

#[derive(Debug)]
pub(super) struct Expected {
    pub info: u8,
    pub definition: Option<(usize, usize)>,
    pub tls_offset: Option<u64>,
    pub references: BTreeSet<(usize, usize, Access)>,
}

pub(super) type Version<'a> = (usize, &'a [u8]);
pub(super) type Imports<'a> = BTreeMap<(&'a [u8], Option<Version<'a>>), Expected>;

#[derive(Default)]
struct Demand<'a> {
    name: &'a [u8],
    version: Option<&'a [u8]>,
    weak: bool,
    kind: u8,
    references: BTreeSet<(usize, usize, Access)>,
    provided: Option<(usize, Export<'a>)>,
}

fn demands<'a>(
    objects: &[Elf<'a>],
    live: impl Fn(usize, usize) -> bool,
    libraries: &[Dependency<'_>],
    fixed: bool,
    lld: bool,
    gc: bool,
) -> Result<(Vec<Demand<'a>>, Option<u32>), ReadError> {
    let mut local = BTreeSet::new();
    for (file, obj) in objects.iter().enumerate() {
        if obj.kind != elf::ET_REL {
            return Err(Unsupported("expected direct client object".into()));
        }
        for s in &obj.symbols {
            if s.section != 0 && s.bind != elf::STB_LOCAL && live(file, s.section) {
                local.insert(s.name);
            }
        }
    }
    let mut demands = BTreeMap::new();
    let mut absolute_weak = BTreeSet::new();
    let mut resolver = None;
    for (file, obj) in objects.iter().enumerate() {
        // A compiler can require a particular runtime even without a
        // relocation. libstdc++ uses this for ios_base_library_init.
        // Section GC removes declarations with no live use.
        if !gc {
            let used: BTreeSet<_> = obj.relas.iter().map(|r| r.symbol).collect();
            for (row, s) in obj.symbols.iter().enumerate() {
                if (s.section, s.bind, s.vis, s.value, s.size) != (0, elf::STB_GLOBAL, elf::STV_DEFAULT, 0, 0)
                    || !matches!(s.kind, elf::STT_NOTYPE | elf::STT_FUNC | elf::STT_OBJECT)
                    || used.contains(&row)
                    || local.contains(s.name)
                    || s.name.contains(&b'@')
                    || !libraries.iter().any(|d| d.library.lookup(s.name, None).is_some())
                {
                    continue;
                }
                demands
                    .entry(s.name)
                    .or_insert_with(|| Demand { name: s.name, kind: s.kind, ..Demand::default() })
                    .weak = false;
            }
        }
        let helper = bald_validate_got::tls::resolver(obj).map_err(|s| Unsupported(s.into()))?;
        for r in &obj.relas {
            if !live(file, r.section) || r.kind == elf::R_X86_64_TLSDESC_CALL {
                continue;
            }
            if helper == Some(r.symbol) {
                if resolver.replace(r.kind).is_some_and(|kind| kind != r.kind) {
                    return Err(Unsupported("mixed TLS resolver models".into()));
                }
                continue;
            }
            let s = obj.symbols.get(r.symbol).ok_or("missing client symbol")?;
            // The startup checker has already derived script boundaries
            // from placed sections. Those names do not retain a provider.
            if s.section != 0 || local.contains(s.name) || bald_validate_startup::is_boundary(s.name) {
                continue;
            }
            // In fixed-address CRT code, a direct reference to a weak
            // symbol absent from the whole scope resolves statically to zero.
            // The field checker still verifies the actual immediate.
            if fixed
                && matches!(r.kind, elf::R_X86_64_32 | elf::R_X86_64_32S)
                && (s.bind, s.vis, s.kind, s.value, s.size) == (elf::STB_WEAK, elf::STV_DEFAULT, elf::STT_NOTYPE, 0, 0)
                && !s.name.is_empty()
                && !s.name.contains(&b'@')
                && libraries.iter().all(|d| d.library.lookup(s.name, None).is_none())
            {
                absolute_weak.insert(s.name);
                continue;
            }
            let tls = r.kind == elf::R_X86_64_GOTTPOFF || bald_validate_got::tls::paired(r.kind);
            let got =
                tls || matches!(r.kind, elf::R_X86_64_GOTPCREL | elf::R_X86_64_GOTPCRELX | elf::R_X86_64_REX_GOTPCRELX);
            let section = obj.sections[r.section];
            let access = if got {
                Access::Got
            } else if r.kind == elf::R_X86_64_PLT32 {
                Access::Plt
            } else if r.kind == elf::R_X86_64_PC32
                && r.addend == -4
                && section.flags & 4 != 0
                && s.bind == elf::STB_GLOBAL
                && s.kind != elf::STT_FUNC
            {
                Access::Copy
            } else if fixed
                && matches!(r.kind, elf::R_X86_64_32 | elf::R_X86_64_32S | elf::R_X86_64_64)
                && section.flags & 4 != 0
                && s.bind == elf::STB_GLOBAL
                && r.addend == 0
            {
                Access::Direct
            } else if !fixed
                && r.kind == elf::R_X86_64_64
                && section.kind == elf::SHT_PROGBITS
                && section.flags & !u64::from(elf::SHF_GROUP) == 3
                && (section.name == b".data" || section.name.starts_with(b".data."))
            {
                Access::DynamicPointer
            } else {
                return Err(Unsupported(format!(
                    "unsupported reference to {:?}, kind {}",
                    String::from_utf8_lossy(s.name),
                    r.kind
                )));
            };
            if s.vis != elf::STV_DEFAULT
                || !matches!(s.bind, elf::STB_GLOBAL | elf::STB_WEAK)
                || tls != (s.kind == elf::STT_TLS)
                || tls && (s.bind != elf::STB_GLOBAL || r.addend != -4 || obj.sections[r.section].flags & 4 == 0)
                || !(matches!(s.kind, elf::STT_FUNC | elf::STT_NOTYPE)
                    || access != Access::Plt && matches!(s.kind, elf::STT_OBJECT | elf::STT_TLS))
                || s.value != 0
                || s.size != 0
            {
                return Err(Unsupported(format!(
                    "unsupported client import in object {file}: {:?}, kind {}, addend {}",
                    String::from_utf8_lossy(s.name),
                    r.kind,
                    r.addend
                )));
            }
            let mut parts = s.name.split(|&b| b == b'@');
            let name = parts.next().unwrap();
            let version = parts.next();
            if name.is_empty() || version == Some(&[]) || parts.next().is_some() {
                return Err(Unsupported("invalid client import spelling".into()));
            }
            let d = demands.entry(s.name).or_insert_with(|| Demand {
                name,
                version,
                weak: true,
                kind: s.kind,
                ..Demand::default()
            });
            if tls != (d.kind == elf::STT_TLS) {
                return Err(Unsupported("mixed TLS and ordinary import".into()));
            }
            d.weak &= s.bind == elf::STB_WEAK;
            d.kind = d.kind.max(s.kind);
            d.references.insert((file, r.symbol, access));
        }
    }
    if absolute_weak.iter().any(|name| demands.contains_key(name)) {
        return Err(Unsupported("mixed direct and dynamic weak references".into()));
    }
    // LLD retains undefined weak dynamic symbol rows even with only
    // fixed-address immediate uses. They must have no loader writes.
    if lld {
        for name in absolute_weak {
            demands.insert(name, Demand { name, weak: true, kind: elf::STT_NOTYPE, ..Demand::default() });
        }
    }
    // Relaxing every GD or LD pair eliminates the call sites, but
    // resolution against the glibc loader precedes that relaxation.
    // The versioned import retains its provider without a PLT/GOT use.
    let helper = b"__tls_get_addr".as_slice();
    if resolver.is_some() && libraries.iter().any(|d| d.library.lookup(helper, None).is_some()) {
        if local.contains(helper) || demands.contains_key(helper) {
            return Err(Unsupported("mixed TLS resolver demands".into()));
        }
        demands.insert(helper, Demand { name: helper, kind: elf::STT_FUNC, ..Demand::default() });
    }
    if demands.is_empty() && (fixed || resolver.is_some() || !libraries.iter().any(|d| !d.as_needed)) {
        return Err(Unsupported("client without imports".into()));
    }
    Ok((demands.into_values().collect(), resolver))
}

// GNU positional --as-needed. A skipped provider has no effect on a
// later weak binding. The LLD rule differs (scripts/probe-weak-version.py).
fn offer<'a>(
    unresolved: &mut [Demand<'a>],
    index: usize,
    as_needed: bool,
    lookup: impl Fn(&Demand<'a>) -> Option<Export<'a>>,
) -> bool {
    if as_needed && !unresolved.iter().any(|d| !d.weak && d.provided.is_none() && lookup(d).is_some()) {
        return false;
    }
    for d in unresolved.iter_mut().filter(|d| d.provided.is_none()) {
        d.provided = lookup(d).map(|export| (index, export));
    }
    true
}

pub(super) struct Scope<'a> {
    pub needed: Vec<usize>,
    pub expected: Imports<'a>,
    pub resolver: Option<u32>,
}

pub(super) fn resolve<'a>(
    objects: &[Elf<'a>],
    live: impl Fn(usize, usize) -> bool,
    libraries: &[Dependency<'a>],
    fixed: bool,
    lld: bool,
    gc: bool,
) -> Result<Scope<'a>, ReadError> {
    let (mut unresolved, resolver) = demands(objects, live, libraries, fixed, lld, gc)?;
    let mut needed = Vec::new();
    let mut names = BTreeSet::new();
    for (index, dependency) in libraries.iter().enumerate() {
        if !names.insert(dependency.library.soname()) {
            return Err(Unsupported("repeated client library SONAME".into()));
        }
        if offer(&mut unresolved, index, dependency.as_needed, |d| dependency.library.lookup(d.name, d.version)) {
            if resolver.is_some()
                && let Some(e) = dependency.library.lookup(b"__tls_get_addr", None)
                && (dependency.library.soname() != b"ld-linux-x86-64.so.2"
                    || e.version != Some(b"GLIBC_2.3")
                    || (e.symbol.bind, e.symbol.kind) != (elf::STB_GLOBAL, elf::STT_FUNC))
            {
                return Err(Unsupported("user-defined TLS resolver".into()));
            }
            needed.push(index);
        }
    }
    let mut expected = BTreeMap::new();
    for d in unresolved {
        let (version, definition, kind) = match d.provided {
            // The import denotes the address selected by this resolver.
            // Verify its provider row and version, never its return value.
            Some((index, export)) if export.symbol.kind == elf::STT_GNU_IFUNC => {
                if !matches!(d.kind, elf::STT_FUNC | elf::STT_NOTYPE)
                    || !d.references.iter().all(|&(_, _, a)| matches!(a, Access::Got | Access::Plt))
                {
                    return Err(Unsupported("IFUNC import outside PLT or GOT".into()));
                }
                (export.version.map(|name| (index, name)), Some((index, export.row)), elf::STT_FUNC)
            }
            Some((index, export)) => {
                if (d.kind == elf::STT_TLS) != (export.symbol.kind == elf::STT_TLS)
                    || export.symbol.kind != elf::STT_FUNC
                        && !(matches!(export.symbol.kind, elf::STT_OBJECT | elf::STT_TLS)
                            && d.references.iter().all(|&(_, _, a)| a != Access::Plt))
                    || export.symbol.kind != elf::STT_OBJECT && d.references.iter().any(|&(_, _, a)| a == Access::Copy)
                {
                    return Err(Unsupported("incompatible client provider".into()));
                }
                (export.version.map(|name| (index, name)), Some((index, export.row)), export.symbol.kind)
            }
            None if d.weak && d.version.is_none() => (None, None, d.kind),
            None => return Err(format!("missing provider for {:?}", String::from_utf8_lossy(d.name)).into()),
        };
        let bind = if d.weak { elf::STB_WEAK } else { elf::STB_GLOBAL };
        let symbol = expected.entry((d.name, version)).or_insert_with(|| Expected {
            info: (bind << 4) | kind,
            definition,
            tls_offset: d.provided.and_then(|(_, e)| (e.symbol.kind == elf::STT_TLS).then_some(e.symbol.value)),
            references: BTreeSet::new(),
        });
        if definition != symbol.definition {
            return Err(Unsupported("ambiguous client provider".into()));
        }
        if !d.weak {
            symbol.info = (elf::STB_GLOBAL << 4) | kind;
        }
        symbol.references.extend(d.references);
    }
    Ok(Scope { needed, expected, resolver })
}

pub(super) fn bindings(
    needed: &[usize],
    libraries: &[Dependency<'_>],
) -> Result<(Vec<crate::ProviderCall>, Vec<crate::ProviderTls>), ReadError> {
    let mut calls = Vec::new();
    let mut accesses = Vec::new();
    for &source in needed {
        let own = libraries[source].library;
        if own.tls().calls_helper() {
            // Merely setting PT_INTERP does not make the loader a
            // searchable provider for this unversioned DSO import.
            let (index, helper) = needed
                .iter()
                .find_map(|&index| libraries[index].library.lookup(b"__tls_get_addr", None).map(|h| (index, h)))
                .ok_or("no provider for __tls_get_addr")?;
            if libraries[index].library.soname() != b"ld-linux-x86-64.so.2"
                || helper.version != Some(b"GLIBC_2.3")
                || helper.symbol.kind != elf::STT_FUNC
            {
                return Err(Unsupported("expected glibc's TLS helper in the direct scope".into()));
            }
            calls.push(crate::ProviderCall { reference: (source, 1), definition: (index, helper.row) });
        }
        let tls = own.exports().iter().copied().filter(|e| own.tls().preemptible().contains(&e.row));
        for export in own.preemptible().chain(tls) {
            let name = export.symbol.name;
            for &index in needed {
                let library = libraries[index].library;
                if library.exports().iter().any(|e| e.symbol.name == name && e.version.is_some()) {
                    return Err(Unsupported("versioned interposition within a provider".into()));
                }
                if let Some(definition) = library.lookup(name, None) {
                    if definition.symbol.kind != export.symbol.kind {
                        return Err(Unsupported("incompatible interposition".into()));
                    }
                    let reference = (source, export.row);
                    let offset = definition.symbol.value;
                    let definition = (index, definition.row);
                    if export.symbol.kind == elf::STT_TLS {
                        accesses.push(crate::ProviderTls { reference, definition, offset });
                    } else {
                        calls.push(crate::ProviderCall { reference, definition });
                    }
                    break;
                }
            }
        }
    }
    Ok((calls, accesses))
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn two_providers_two_names_choose_first_retained_definition() {
    // All visibility/version lookup outcomes for two independent imports.
    let (a, b, weak, optional): ([bool; 2], [bool; 2], [bool; 2], [bool; 2]) = kani::any();
    let demand =
        |i: usize| Demand { name: if i == 0 { b"a" } else { b"b" }, weak: weak[i], kind: 2, ..Demand::default() };
    // Empty reference sets never allocate. Leave unrelated tree destruction outside this proof.
    let mut symbols = std::mem::ManuallyDrop::new([demand(0), demand(1)]);
    let lookup = |d: &Demand<'static>, available: [bool; 2]| {
        let i = usize::from(d.name[0] == b'b');
        let symbol =
            bald_validate_elf::Symbol { name: d.name, bind: 1, kind: 2, vis: 0, section: 1, value: 0, size: 1 };
        available[i].then_some(Export { row: i + 1, symbol, version: None, default: true })
    };
    let x = offer(&mut symbols[..], 0, optional[0], |d| lookup(d, a));
    let y = offer(&mut symbols[..], 1, optional[1], |d| lookup(d, b));
    let keep_a = !optional[0] || a[0] && !weak[0] || a[1] && !weak[1];
    let keep_b = !optional[1] || !a[0] && b[0] && !weak[0] || !a[1] && b[1] && !weak[1];
    assert!(x == keep_a && y == keep_b);
    for i in 0..2 {
        let expected = if keep_a && a[i] {
            Some(0)
        } else if keep_b && b[i] {
            Some(1)
        } else {
            None
        };
        assert!(symbols[i].provided.map(|(index, _)| index) == expected);
    }
    kani::cover!(weak[0] && !x && y && a[0] && b[0], "weak first offered by a dropped provider");
    kani::cover!(x && y && a[1] && b[1], "both providers visible");
}
