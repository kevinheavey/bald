//! Resolve a checked DSO's preemptible accesses in the executable's
//! verified scope. Definition identities include the module and row.
use bald_validate_dynsym::Library;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{ReadError, dynamic::Tables};
use object::elf;

/// Both identities use the dependency index in Request and the
/// dynamic symbol table row in that dependency.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Binding {
    pub reference: (usize, usize),
    pub definition: (usize, usize),
}

/// The module is the defining dependency, which need not be the
/// referring dependency. The offset is relative to that module's TLS.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Tls {
    pub reference: (usize, usize),
    pub definition: (usize, usize),
    pub offset: u64,
}

/// A named definition or COPY storage in the executable overrides a
/// dependency's definition. The executable's row is one-based.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Override {
    pub reference: (usize, usize),
    pub executable_row: usize,
}

#[derive(Default, Debug)]
pub struct Scope {
    pub calls: Vec<Binding>,
    pub data: Vec<Binding>,
    pub tls: Vec<Tls>,
    pub overrides: Vec<Override>,
}

/// The executable's verified symbol rows and hash coverage come first.
/// An undefined symbol with a canonical PLT value remains an import.
pub fn check<'a>(
    loaded: &[usize],
    provider: impl Fn(usize) -> &'a Library<'a>,
    view: &Tables<'_>,
    rows: &[(&[u8], bool)],
) -> Result<Scope, ReadError> {
    let mut scope = Scope::default();
    let mut executable = std::collections::BTreeMap::new();
    let symbols = view.symbols.data.as_chunks::<24>().0;
    let versions = view.section(b".gnu.version");
    for (i, &(name, hashed)) in rows.iter().enumerate() {
        let row = i + 1;
        let s = symbols.get(row).ok_or("missing executable definition")?;
        // A non-default .symver definition cannot stand in for a plain
        // executable override. Its exact version was checked on publication.
        if versions.and_then(|v| v.data.get(row * 2 + 1)).is_some_and(|byte| byte & 0x80 != 0) {
            continue;
        }
        if s[6..8] != [0; 2] && (!hashed || executable.insert(name, (row, s)).is_some()) {
            return Err(Unsupported("ambiguous executable definition".into()));
        }
    }
    for &source in loaded {
        let own = provider(source);
        if own.tls().calls_helper() {
            // Merely setting PT_INTERP does not make the loader a
            // searchable provider for this unversioned DSO import.
            let (index, helper) = loaded
                .iter()
                .find_map(|&index| provider(index).lookup(b"__tls_get_addr", None).map(|h| (index, h)))
                .ok_or("no provider for __tls_get_addr")?;
            if executable.contains_key(b"__tls_get_addr".as_slice())
                || provider(index).soname() != b"ld-linux-x86-64.so.2"
                || helper.version != Some(b"GLIBC_2.3")
                || helper.symbol.kind != elf::STT_FUNC
            {
                return Err(Unsupported("expected glibc's TLS helper in the loaded scope".into()));
            }
            scope.calls.push(Binding { reference: (source, 1), definition: (index, helper.row) });
        }
        let tls = own.exports().iter().copied().filter(|e| own.tls().preemptible().contains(&e.row));
        let definitions =
            own.preemptible().chain(tls).map(|e| (e.row, e.symbol.name, e.symbol.kind, e.symbol.size, None));
        let imports = own.imports().iter().map(|i| (i.row, i.name, i.kind, i.size, i.required));
        'reference: for (row, name, kind, size, required) in definitions.chain(imports) {
            // Validate the named interface before looking for an earlier
            // interposer. The loader checks version dependencies first.
            if let Some((owner, version)) = required
                && !loaded
                    .iter()
                    .any(|&i| provider(i).soname() == owner && provider(i).lookup(name, Some(version)).is_some())
            {
                return Err("missing required transitive version".into());
            }
            let reference = (source, row);
            if let Some(&(row, s)) = executable.get(name) {
                if kind != s[4] & 15
                    || kind == elf::STT_TLS
                    || kind == elf::STT_OBJECT && s[16..] != size.to_le_bytes()
                    || versions.is_some_and(|v| v.data.get(row * 2..row * 2 + 2) != Some(&[1, 0]))
                {
                    return Err(Unsupported("incompatible or versioned executable interposition".into()));
                }
                scope.overrides.push(Override { reference, executable_row: row });
                continue;
            }
            for &index in loaded {
                let library = provider(index);
                if let Some(definition) = crate::lookup::candidate(library, name, required.map(|(_, v)| v))? {
                    if definition.symbol.kind != kind || kind == elf::STT_OBJECT && definition.symbol.size != size {
                        return Err(Unsupported("incompatible interposition".into()));
                    }
                    let offset = definition.symbol.value;
                    let definition = (index, definition.row);
                    match kind {
                        elf::STT_TLS => scope.tls.push(Tls { reference, definition, offset }),
                        elf::STT_OBJECT => scope.data.push(Binding { reference, definition }),
                        _ => scope.calls.push(Binding { reference, definition }),
                    }
                    continue 'reference;
                }
            }
            return Err("unresolved import in loaded library".into());
        }
    }
    Ok(scope)
}
