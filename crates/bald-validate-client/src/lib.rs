//! Check executable imports against a frozen graph of ELF providers.
//! Supply every reachable checked DSO among the link candidates. No
//! preload, IFUNC evaluation, filesystem lookup or runtime plug-ins.
#![forbid(unsafe_code)]

mod providers;
mod rebases;

use bald_validate_dispatch as dispatch;
use bald_validate_dynsym::{HashStyle, Library};
use bald_validate_elf::{Elf, ReadError, dynamic};
use bald_validate_provider::{binding, executable};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Dependency<'a> {
    pub library: &'a Library<'a>,
    pub as_needed: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Search<'a> {
    Rpath(&'a [u8]),
    Runpath(&'a [u8]),
}

#[derive(Clone, Copy, Debug)]
pub struct Request<'a> {
    pub libraries: &'a [Dependency<'a>],
    pub interpreter: Option<&'a [u8]>,
    pub search: Option<Search<'a>>,
    pub hashes: HashStyle,
    /// True for -z now, false for the default lazy binding.
    pub now: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Import<'a> {
    pub row: usize,
    pub name: &'a [u8],
    pub version: Option<&'a [u8]>,
    pub weak: bool,
    /// Runtime (dependency index, provider dynamic symbol row) under
    /// glibc lookup. The version requirement can name another provider.
    /// None denotes an unprovided weak symbol in this frozen scope.
    pub definition: Option<(usize, usize)>,
    /// For an initial-exec TLS import, the GOT write must denote
    /// TLS_base(definition's dependency) + tls_offset - TP.
    pub tls_offset: Option<u64>,
    /// A canonical address assigned by the executable. A function
    /// stays undefined, but its dynamic value must name its own PLT.
    /// An object designates storage populated by its COPY relocation.
    pub address: Option<u64>,
    pub plt: Option<u64>,
    pub got: Option<u64>,
}

#[derive(Debug)]
pub struct Client<'a> {
    needed: Vec<usize>,
    loaded: Vec<usize>,
    imports: Vec<Import<'a>>,
    references: BTreeMap<(usize, usize), usize>,
    preemptible: BTreeMap<(usize, usize), dispatch::Slots>,
    imported_pointers: BTreeMap<(usize, usize), usize>,
    published_pointers: dispatch::published::Pointers,
    dynamic_fields: usize,
    pie: bool,
    lld: bool,
    local: BTreeMap<u64, u64>,
    scope: binding::Scope,
    indirect: bald_validate_startup::ifunc::hosted::Plan,
    pub tls: bald_validate_tls::shared::Plan,
}

impl<'a> Client<'a> {
    /// Convert independently validated GOT and shared TLS references
    /// into ordinary signed fields. Only no-byte markers are removed.
    pub fn fields(&self, file: usize, relas: &mut Vec<bald_validate_elf::Rela>) -> usize {
        let markers = self.tls.fields(file, relas);
        for r in relas {
            if bald_validate_got::is_got(r.kind) && self.got(file, r.symbol).is_some() {
                r.kind = elf::R_X86_64_PC32;
            }
        }
        markers
    }

    /// Dependency indices in breadth-first glibc lookup order.
    pub fn loaded(&self) -> &[usize] {
        &self.loaded
    }

    /// Dependency indices in the executable's DT_NEEDED order.
    pub fn needed(&self) -> &[usize] {
        &self.needed
    }

    /// Use this table for the ordinary code checks. Finishing the table
    /// proves every candidate local GOT slot has a live code reference.
    pub fn local_got(&self) -> bald_validate_got::Table<'static> {
        bald_validate_got::Table::client_with_locals(self.pie, &self.local)
    }

    /// Distinct verified loader writes. A folded PLT stub and its GOT
    /// address can share a GLOB_DAT relocation.
    pub fn dynamic_fields(&self) -> usize {
        self.dynamic_fields
    }

    /// Calls between dependencies. Calls overridden by the executable
    /// itself appear in provider_overrides().
    pub fn provider_calls(&self) -> &[binding::Binding] {
        &self.scope.calls
    }

    pub fn provider_tls(&self) -> &[binding::Tls] {
        &self.scope.tls
    }

    pub fn provider_data(&self) -> &[binding::Binding] {
        &self.scope.data
    }

    pub fn provider_overrides(&self) -> &[binding::Override] {
        &self.scope.overrides
    }

    pub fn imports(&self) -> &[Import<'a>] {
        &self.imports
    }

    /// The ordinary field checker must verify each call at its actual
    /// location against this unbiased PLT address.
    pub fn target(&self, file: usize, symbol: usize) -> Option<u64> {
        if let Some(stub) = self.indirect.stub((file, symbol)) {
            return Some(stub);
        }
        if let Some(slot) = self.preemptible.get(&(file, symbol)) {
            return slot.plt;
        }
        let &row = self.references.get(&(file, symbol))?;
        self.imports[row - 1].plt
    }

    /// Before the loader writes S + A, GNU mode seeds the word with
    /// any existing PLT address plus A. LLD mode stores just A.
    pub fn pointer(&self, file: usize, r: &bald_validate_elf::Rela) -> Option<u64> {
        if let Some(&(_, seed)) = self.published_pointers.get(&(file, r.section, r.offset)) {
            return Some(seed);
        }
        let &row = self.imported_pointers.get(&(file, r.symbol))?;
        Some(if self.lld { 0 } else { self.imports[row - 1].plt.unwrap_or(0) })
    }

    pub fn indirect(&self) -> &bald_validate_startup::ifunc::hosted::Plan {
        &self.indirect
    }

    pub fn direct(&self, file: usize, symbol: usize) -> Option<u64> {
        if let Some(stub) = self.indirect.stub((file, symbol)) {
            return Some(stub);
        }
        let &row = self.references.get(&(file, symbol))?;
        self.imports[row - 1].address
    }

    /// The GLOB_DAT or TPOFF64 slot used by a GOT input relocation.
    pub fn got(&self, file: usize, symbol: usize) -> Option<u64> {
        if let Some(slot) = self.indirect.got((file, symbol)) {
            return Some(slot);
        }
        if let Some(slot) = self.preemptible.get(&(file, symbol)) {
            return slot.got;
        }
        let &row = self.references.get(&(file, symbol))?;
        self.imports[row - 1].got
    }
}

pub fn shared_storage(image: &Elf<'_>) -> Result<Vec<bald_validate_copy::Storage>, ReadError> {
    bald_validate_copy::sections(image)
}

pub fn generated(name: &[u8]) -> bool {
    matches!(
        name,
        b".interp"
            | b".dynsym"
            | b".dynstr"
            | b".hash"
            | b".gnu.hash"
            | b".gnu.version"
            | b".gnu.version_r"
            | b".gnu.version_d"
            | b".dynamic"
            | b".plt"
            | b".got.plt"
            | b".got"
            | b".plt.got"
            | b".iplt"
            | b".igot"
            | b".rela.dyn"
            | b".relr.dyn"
            | b".rela.plt"
    )
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn interpreter(image: &Elf<'_>, view: &dynamic::Tables<'_>, expected: Option<&[u8]>) -> Result<(), ReadError> {
    let mut headers = image.segments.iter().enumerate().filter(|(_, p)| p.kind == elf::PT_INTERP);
    let Some(path) = expected else {
        if headers.next().is_some() || view.section(b".interp").is_some() {
            return Err("unexpected ELF interpreter".into());
        }
        return Ok(());
    };
    let s = view.section(b".interp").ok_or("missing interpreter path")?;
    let (index, p) = headers.next().ok_or("missing PT_INTERP")?;
    if headers.next().is_some()
        || image.segments[..index].iter().any(|p| p.kind == elf::PT_LOAD)
        || (p.vaddr, p.offset, p.filesz, p.memsz) != (s.addr, s.offset, s.size, s.size)
        || p.flags != elf::PF_R
        || p.align != 1
        || path.is_empty()
        || path.contains(&0)
        || s.data.strip_suffix(&[0]) != Some(path)
    {
        return Err("wrong PT_INTERP or interpreter path".into());
    }
    Ok(())
}

fn search<'a>(
    view: &mut dynamic::Tables<'a>,
    request: Request<'_>,
    needed: &[usize],
    names: &mut BTreeSet<&'a [u8]>,
) -> Result<(), ReadError> {
    let offsets = view.tags.take_needed();
    if offsets.len() != needed.len() {
        return Err("wrong DT_NEEDED count".into());
    }
    for (offset, &provider) in offsets.into_iter().zip(needed) {
        let actual = dynamic::string(view.strings.data, offset)?;
        if actual != request.libraries[provider].library.soname() {
            return Err(format!("wrong DT_NEEDED name or order at provider {provider}").into());
        }
        names.insert(actual);
    }
    if let Some(path) = request.search {
        let (tag, expected) = match path {
            Search::Rpath(name) => (elf::DT_RPATH, name),
            Search::Runpath(name) => (elf::DT_RUNPATH, name),
        };
        let actual = dynamic::string(view.strings.data, view.tags.take(tag).ok_or("missing library search path")?)?;
        if actual != expected {
            return Err("wrong library search path".into());
        }
        names.insert(actual);
    }
    if view.tags.take(elf::DT_RUNPATH).is_some() || view.tags.take(elf::DT_RPATH).is_some() {
        return Err("unexpected library search path".into());
    }
    Ok(())
}

pub struct Options<'a> {
    pub main: Option<(usize, usize)>,
    pub stub: Option<(u64, u64)>,
    pub reserved: bool,
    pub tls_spare: Option<u64>,
    pub lld: bool,
    pub gc: bool,
    pub mode: bald_validate_pie::Mode,
    pub exports: executable::Exports<'a>,
    pub prior_strings: &'a [u8],
}

/// All direct objects precede the supplied libraries. Call after mapping
/// has been checked and before validating static fields against Client::target.
pub fn check<'a>(
    objects: &[Elf<'_>],
    image: &Elf<'a>,
    address: impl Fn(usize, usize) -> Option<u64>,
    pooled: impl Fn(usize, usize) -> bool,
    request: Request<'_>,
    options: Options<'_>,
) -> Result<Client<'a>, ReadError> {
    let Options { tls_spare, reserved, lld, gc, mode, mut exports, main, stub, prior_strings } = options;
    if main.is_some_and(|id| exports.roots().any(|e| e == id)) {
        return Err(ReadError::Unsupported("exported forwarded main".into()));
    }
    let providers::Scope { loaded, needed, mut expected, resolver } = providers::resolve(
        objects,
        // An object defined in a live merge pool can satisfy another
        // object's undefined reference. Such sections need not have a
        // contiguous base address. Their own relocation tables are forbidden.
        |f, s| address(f, s).is_some() || pooled(f, s),
        request.libraries,
        image.kind == elf::ET_EXEC,
        lld,
        gc,
        reserved,
    )?;
    let primaries =
        expected.values().filter(|s| s.info & 15 == elf::STT_OBJECT && s.direct()).filter_map(|s| s.definition);
    for a in bald_validate_copy::aliases(objects, &loaded, |i| request.libraries[i].library, primaries)? {
        let symbol = providers::Expected {
            info: elf::STB_GLOBAL << 4 | elf::STT_OBJECT,
            definition: Some(a.definition),
            owner: Some(a.owner),
            ..Default::default()
        };
        if expected.insert((a.name, a.version), symbol).is_some() {
            return Err(ReadError::Unsupported("competing COPY alias".into()));
        }
    }
    exports.check_scope(&needed)?;
    let mut published = Vec::new();
    let mut view = dynamic::read(image, generated)?;
    bald_validate_startup::check_tags(image, &mut view.tags)?;
    let mut names = BTreeSet::new();
    interpreter(image, &view, request.interpreter)?;
    search(&mut view, request, &needed, &mut names)?;
    let prefix = bald_validate_tls::shared::hosted::Prefix::read(
        objects,
        image,
        &mut view,
        exports.shared(),
        request.now,
        exports.plugin,
        reserved,
    )?;
    exports.tags(image, &mut view, &mut names, request.now, prefix.static_tls)?;
    let local = dispatch::local_slots(image, &prefix, reserved, stub, tls_spare)?;

    let abi = if mode == bald_validate_pie::Mode::Relr {
        executable::relr_requirement(|i| request.libraries[i].library, &needed)?
    } else {
        None
    };
    let needs = expected.iter().filter_map(|(&(_, version), d)| version.map(|v| (v, d.info >> 4 == elf::STB_WEAK)));
    let versions = dispatch::versions::read(
        &mut view,
        |soname| request.libraries.iter().position(|d| d.library.soname() == soname),
        needs.chain(abi.map(|v| (v, false))),
        lld,
        exports.version_count(),
    )?;
    if let Some((_, name)) = abi {
        names.insert(name);
    }
    // All uses of the helper must form canonical GD/LD pairs. After
    // relaxation an unprovided helper can leave a single unversioned
    // declaration with no PLT/GOT slot or loader write.
    let helper = b"__tls_get_addr".as_slice();
    let mut eliminated = reserved && resolver.is_some() && !expected.keys().any(|(name, _)| *name == helper);
    let mut uses = Vec::new();
    let mut copies = bald_validate_copy::Copies::default();
    let dynamic_fields = [b".rela.plt", b".rela.dyn"]
        .iter()
        .filter_map(|&name| view.section(name))
        .map(|s| s.data.as_chunks::<24>().0.iter().filter(|row| **row != [0; 24]).count())
        .sum::<usize>();
    let mut client = Client {
        needed,
        loaded,
        imports: Vec::new(),
        references: BTreeMap::new(),
        preemptible: BTreeMap::new(),
        imported_pointers: BTreeMap::new(),
        published_pointers: Default::default(),
        dynamic_fields,
        local,
        pie: image.kind == elf::ET_DYN,
        lld,
        scope: binding::Scope::default(),
        tls: Default::default(),
        indirect: bald_validate_startup::ifunc::hosted::check(objects, image, &view, &address, lld, reserved)?,
    };
    for (row, record) in view.symbols.data.as_chunks::<24>().0.iter().enumerate().skip(1) {
        let name = dynamic::string(view.strings.data, word(record))?;
        if !published.is_empty() || expected.is_empty() && exports.len_rows() > 0 {
            exports.consume(image, &address, name, record, versions.index(row)?)?;
            names.insert(name);
            published.push((name, true));
            continue;
        }
        let (index, version) = versions.lookup(row)?;
        let symbol = if name == helper && eliminated && version.is_none() {
            eliminated = false;
            providers::Expected { info: elf::STB_GLOBAL << 4, ..providers::Expected::default() }
        } else if let Some(symbol) = expected.remove(&(name, version)) {
            symbol
        } else {
            return Err(format!("unexpected import or version at row {row}").into());
        };
        let direct = symbol.direct();
        if direct && exports.shared() {
            return Err(ReadError::Unsupported("direct access to hosted library import".into()));
        }
        let value = u64::from_le_bytes(record[8..16].try_into().unwrap());
        let copy = direct && symbol.info & 15 == elf::STT_OBJECT;
        if copy {
            if index == 0 {
                return Err("local COPY symbol".into());
            }
            let (provider, source) = symbol.definition.ok_or("unresolved COPY")?;
            copies.register(row, record, request.libraries[provider].library, (provider, source), symbol.owner)?;
            if symbol.copy_offset >= u64::from_le_bytes(record[16..].try_into().unwrap()) {
                return Err(ReadError::Unsupported("PC-relative reference outside COPY object".into()));
            }
        } else if record[4] != symbol.info
            || record[5..8] != [0; 3]
            || record[16..] != [0; 8]
            || (value != 0) != direct
            || !versions.matches_local(index, symbol.local_version)
        {
            return Err(format!("wrong client symbol metadata at row {row}").into());
        }
        let version = version.map(|(_, name)| name);
        names.insert(name);
        names.extend(version);
        client.imports.push(Import {
            row,
            name,
            version,
            weak: record[4] >> 4 == elf::STB_WEAK,
            definition: symbol.definition,
            tls_offset: symbol.tls_offset,
            address: direct.then_some(value),
            plt: None,
            got: None,
        });
        let mut plt = exports.shared() && resolver.is_some() && name == helper;
        let mut got = false;
        for (file, symbol, access) in symbol.references {
            match access {
                providers::Access::Copy => {}
                providers::Access::Direct | providers::Access::DynamicPointer if copy => {}
                providers::Access::Got if copy => return Err(ReadError::Unsupported("mixed COPY and GOT".into())),
                providers::Access::Got => got = true,
                providers::Access::Plt | providers::Access::Direct => plt = true,
                providers::Access::DynamicPointer => {
                    client.imported_pointers.insert((file, symbol), row);
                }
            }
            client.references.insert((file, symbol), row);
        }
        // For a DSO, the TLS plan consumes every IE, GD or descriptor
        // word. No ordinary GOT slot may remain for that import.
        uses.push((plt, got && !(exports.shared() && symbol.tls_offset.is_some())));
    }
    if exports.len_rows() != 0 {
        return Err("missing executable export".into());
    }
    if !expected.is_empty() {
        return Err("missing client import".into());
    }
    // Removing an export can leave an unused name at its old offset.
    // Every live name above was checked independently of this prefix.
    let fresh = view.strings.data.strip_prefix(prior_strings).unwrap_or(view.strings.data);
    if fresh.split(|&b| b == 0).any(|s| !s.is_empty() && !names.contains(s)) {
        return Err("unexplained client dynamic string".into());
    }
    if exports.shared() {
        client.published_pointers =
            dispatch::published::pointers(objects, image, &address, view.symbols.data, &published)?;
    }
    let (relatives, packed, trailing, mixed) = rebases::check(objects, image, &mut view, &address, mode, &client)?;
    // A replacement may append a new GLOB_DAT after the COPY block.
    // Dispatch verifies that row and the new RX jump independently.
    if stub.is_some() && trailing != 0 {
        return Err(ReadError::Unsupported("new call after pointer relocations".into()));
    }
    let trailing = copies.check(image, &view, trailing + usize::from(stub.is_some()), lld, objects, &address)?;
    client.dynamic_fields += packed;
    let local_count = client.local.len();
    let slots = dispatch::check(
        image,
        &mut view,
        request.now,
        resolver,
        reserved,
        dispatch::Counts { tls_spare, relatives, trailing, iplt: client.indirect.plt_tail, local_count, stub, mixed },
        &prefix,
    )?;
    let helper = client.imports.iter().position(|i| i.name == helper).and_then(|i| slots.get(i)?.plt);
    client.tls = prefix.bind(
        objects,
        image,
        &address,
        (&published, client.imports.len() + 1),
        |f, s| {
            let row = *client.references.get(&(f, s))?;
            let import = client.imports.get(row.checked_sub(1)?)?;
            import.definition?;
            import.tls_offset?;
            Some(row)
        },
        helper,
    )?;
    client.preemptible = dispatch::published::check(
        objects,
        |f, s| address(f, s).is_some(),
        exports.shared(),
        view.symbols.data,
        &published,
        &slots,
        &client.tls,
    )?;
    for (import, slot) in client.imports.iter_mut().zip(slots) {
        if import.address.is_some() && !copies.contains(import.row) && import.address != slot.plt {
            return Err(format!("wrong canonical PLT address for import {}", import.row).into());
        }
        import.plt = slot.plt;
        import.got = slot.got;
    }
    let folded = view.section(b".plt.got");
    let rows = client
        .imports
        .iter()
        .map(|i| {
            (
                i.name,
                i.address.is_some()
                    || folded.is_some_and(|s| i.plt.is_some_and(|va| (s.addr..s.addr + s.size).contains(&va))),
            )
        })
        .chain(published)
        .collect::<Vec<_>>();
    executable::hashes(&view, request.hashes, &rows)?;
    client.scope = binding::check(&client.loaded, |i| request.libraries[i].library, &view, &rows)?;
    if main.is_some()
        && !client.imports.iter().any(|i| {
            i.name == b"__libc_start_main"
                && i.version == Some(b"GLIBC_2.34".as_slice())
                && i.definition.is_some_and(|(lib, _)| request.libraries[lib].library.soname() == b"libc.so.6")
        })
    {
        return Err(ReadError::Unsupported("forwarded main requires glibc startup".into()));
    }
    for (import, mut expected) in client.imports.iter().zip(uses) {
        if expected.0 && stub.is_some_and(|(pc, slot)| import.plt == Some(pc) && import.got == Some(slot)) {
            expected.1 = true;
        }
        if (import.plt.is_some(), import.got.is_some()) != expected {
            return Err(format!("wrong PLT or GOT use for import {}", import.row).into());
        }
    }
    if bald_validate_pie::writes::check(image, &view, request.now)? != client.dynamic_fields {
        return Err("inconsistent dynamic field count".into());
    }
    view.tags.finish()?;
    Ok(client)
}
