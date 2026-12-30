//! MSVC private interfaces on x64 and ARM64. All pointers stay on the calling
//! thread. Only the version-checked loader can construct the first one.
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::{
    Graph, Inputs, Mode, Unit,
    resolver::{Originals, Resolver},
};
use bald_c2_symbols::Symbols;
use bald_c2_toolset::{source, verify::wide};
use rustc_hash::FxHashMap;
use std::ffi::c_void;
use std::path::Path;
use std::ptr;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[repr(C, align(4))]
#[derive(PartialEq)]
struct Guid([u8; 16]);
const GL_CLASS: Guid = Guid([56, 254, 179, 12, 165, 217, 171, 77, 172, 155, 214, 182, 34, 38, 83, 194]);
const HANDLER_ID: Guid = Guid([216, 242, 55, 7, 108, 151, 103, 74, 169, 80, 69, 108, 197, 166, 93, 180]);
const GENERATOR_ID: Guid = Guid([183, 121, 33, 81, 87, 174, 162, 64, 172, 30, 89, 134, 88, 106, 110, 77]);
const EXTENDED_SYMBOL_ID: Guid = Guid([169, 175, 58, 242, 85, 54, 51, 75, 168, 77, 30, 235, 252, 226, 50, 211]);

const DEPENDENCIES_ID: Guid =
    Guid([0x71, 0xa3, 0xc0, 0x14, 0x54, 0x72, 0xb5, 0x4e, 0xb8, 0x6e, 0xc0, 0xd4, 0xdb, 0x84, 0x47, 0x20]);

#[derive(Clone, Copy)]
#[repr(transparent)]
struct Ptr(*mut *const *const c_void);

// SAFETY: slots below are for the specific interface returned by the
// preceding query. Each call spells out the Windows ABI including out pointers.
// C2 returns HRESULTs, except for IUnknown::Release.
macro_rules! call {
    ($this:expr,$slot:expr $(,$arg:expr => $ty:ty)* $(,)?) => {{
        let this=$this;
        type Method=unsafe extern "system" fn(Ptr,$($ty),*)->i32;
        let hr=unsafe{
            let f=std::mem::transmute::<*const c_void,Method>((*this.0).add($slot).read());
            f(this,$($arg),*)
        };
        ensure!(hr>=0,"C2 compiler method {} failed (HRESULT 0x{:08x})",$slot,hr);
    }}
}
mod coff;
mod convert;
mod loader;
mod profile;

// One owning reference, distinct from the borrowed ABI pointer used
// while calling C2. Early returns must release enumerators before their
// parent session, including a cache hit that never enters code generation.
struct Interface(Ptr);

impl std::ops::Deref for Interface {
    type Target = Ptr;
    fn deref(&self) -> &Ptr {
        &self.0
    }
}

impl Drop for Interface {
    fn drop(&mut self) {
        if !self.0.is_null() {
            self.0.release();
        }
    }
}

impl Ptr {
    const NULL: Self = Self(ptr::null_mut());
    fn is_null(self) -> bool {
        self.0.is_null()
    }
    fn checked(self) -> Result<Self> {
        ensure!(!self.is_null(), "missing compiler interface");
        Ok(self)
    }
    fn release(self) {
        // SAFETY: Release is the third IUnknown method on all interfaces.
        unsafe {
            type Release = unsafe extern "system" fn(Ptr) -> u32;
            std::mem::transmute::<*const c_void, Release>((*self.0).add(2).read())(self);
        }
    }
    fn query(self, id: &Guid) -> Result<Interface> {
        let mut p = Self::NULL;
        call!(self,0,id=>&Guid,&mut p=>&mut Ptr);
        p.checked().map(Interface)
    }
    fn get(self, slot: usize) -> Result<Interface> {
        let mut p = Self::NULL;
        call!(self,slot,&mut p=>&mut Ptr);
        p.checked().map(Interface)
    }
    fn indexed(self, slot: usize, i: u32) -> Result<Interface> {
        let mut p = Self::NULL;
        call!(self,slot,i=>u32,&mut p=>&mut Ptr);
        p.checked().map(Interface)
    }
    fn next(self) -> Result<Option<Interface>> {
        let mut p = Self::NULL;
        let mut count = 0;
        call!(self,3,1=>u32,&mut p=>&mut Ptr,&mut count=>&mut u32);
        if count == 0 { Ok(None) } else { Ok(Some(Interface(p.checked()?))) }
    }
    fn value(self, slot: usize) -> Result<u32> {
        let mut n = 0;
        call!(self,slot,&mut n=>&mut u32);
        Ok(n)
    }
    fn bytes<T>(self, read: impl FnOnce(&[u8]) -> T) -> Result<T> {
        let mut data = ptr::null();
        let mut length = 0;
        call!(self,3,&mut data=>&mut *const u8,&mut length=>&mut u32);
        ensure!(length == 0 || !data.is_null(), "null compiler buffer");
        // SAFETY: the buffer owns this span until Release. Never let the
        // slice escape the callback or advance an enumerator while reading.
        let bytes = if length == 0 { &[] } else { unsafe { std::slice::from_raw_parts(data, length as usize) } };
        Ok(read(bytes))
    }
    fn symbols(self, token: *const c_void) -> Result<Interface> {
        let mut symbols = Self::NULL;
        call!(self,5,&mut symbols=>&mut Ptr,token=>*const c_void);
        symbols.checked().map(Interface)
    }
    fn name(self, slot: usize) -> Result<Rc<[u8]>> {
        self.get(slot)?.bytes(|data| Rc::from(trim(data)))
    }
}

fn trim(data: &[u8]) -> &[u8] {
    data.split(|&b| b == 0).next().unwrap_or_default()
}
// C2 asks for a progress sink and handle buffers. Each has an IUnknown
// prefix, but neither transfers ownership. VS 2026 adds the last sink slot.
#[repr(C)]
struct Vtable {
    query: extern "system" fn(*const Host, &Guid, &mut *const Host) -> i32,
    add_ref: extern "system" fn(*const Host) -> u32,
    release: extern "system" fn(*const Host) -> u32,
    report: extern "system" fn(*const Host, *const c_void) -> i32,
    progress: extern "system" fn(*const Host, u32, u32) -> i32,
    type_server: extern "system" fn(*const Host, *const c_void) -> i32,
}
#[repr(C)]
struct Host(&'static Vtable);
extern "system" fn query(this: *const Host, id: &Guid, out: &mut *const Host) -> i32 {
    if *id == PROGRESS_ID {
        *out = this;
        0
    } else {
        *out = ptr::null();
        0x80004002u32 as i32
    }
}
extern "system" fn retain(_: *const Host) -> u32 {
    2
}
extern "system" fn release(_: *const Host) -> u32 {
    1
}
extern "system" fn report(_: *const Host, _: *const c_void) -> i32 {
    0x80004001u32 as i32
}
extern "system" fn progress(_: *const Host, _: u32, _: u32) -> i32 {
    0
}
static HOST: Host = Host(&Vtable { query, add_ref: retain, release, report, progress, type_server: report });
static LAST_PERCENT: AtomicU32 = AtomicU32::new(0);
extern "system" fn status(_: *const Host, done: u32, total: u32) -> i32 {
    use std::io::Write as _;
    // Never panic through a compiler callback, even on a closed pipe.
    if total != 0 && done <= total {
        let percent = (u64::from(done) * 100 / u64::from(total)) as u32;
        if LAST_PERCENT.fetch_max(percent, Relaxed) < percent {
            let _ = writeln!(std::io::stdout().lock(), "LTCG {percent}%");
        }
    }
    0
}
static STATUS: Host = Host(&Vtable { query, add_ref: retain, release, report, progress: status, type_server: report });

#[repr(C)]
struct Handles<'a> {
    vtable: &'static HandleTable,
    values: &'a [*const c_void],
}
#[repr(C)]
struct HandleTable {
    query: extern "system" fn(*const Host, &Guid, &mut *const Host) -> i32,
    add_ref: extern "system" fn(*const Host) -> u32,
    release: extern "system" fn(*const Host) -> u32,
    data: extern "system" fn(&Handles, &mut *const *const c_void, &mut u32) -> i32,
}
extern "system" fn no_interface(_: *const Host, _: &Guid, out: &mut *const Host) -> i32 {
    *out = ptr::null();
    0x80004002u32 as i32
}
extern "system" fn data(this: &Handles, out: &mut *const *const c_void, len: &mut u32) -> i32 {
    let Ok(size) = u32::try_from(std::mem::size_of_val(this.values)) else { return 0x8007000eu32 as i32 };
    *len = size;
    *out = if this.values.is_empty() { ptr::null() } else { this.values.as_ptr() };
    0
}
static TABLE: HandleTable = HandleTable { query: no_interface, add_ref: retain, release, data };

#[derive(Default)]
struct Compilation {
    machine: u16,
    version: [u16; 4],
    gc: bool,
    debug: bool,
    type_server: bool,
    fingerprint: bald_c2_symbols::reuse::Fingerprint,
    symbols: Symbols,
    directives: Vec<u8>,
    paths: FxHashMap<u32, source::Source>,
}
impl Compilation {
    fn dependencies(&mut self, symbol: Ptr, key: *const c_void) -> Result<()> {
        let Ok(info) = symbol.query(&DEPENDENCIES_ID) else {
            self.gc = false;
            self.symbols.disable_gc();
            return Ok(());
        };
        let count = info.value(9)? as usize;
        if count != 0 {
            // The count and fill calls operate on the same current symbol.
            // Slot 10 takes the address of the array pointer, not the array.
            let span = self.symbols.dependencies(key, count)?;
            call!(*info,10,&mut span.as_mut_ptr()=>&mut *mut *const c_void);
        }
        Ok(())
    }

    fn open(
        &mut self,
        handler: Ptr,
        unit: &Unit,
        originals: Option<Originals<'_>>,
        dir: &Path,
    ) -> Result<(Ptr, *const c_void)> {
        // Keep the path and any read guard through code generation. Each
        // selected archive member uses its original offset in the same file.
        let source = match self.paths.entry(unit.input) {
            std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(source::Source::open(dir, originals, unit)?)
            }
        };
        let bytes = source.staged.as_deref().or_else(|| originals?.bytes.get(unit.input as usize).copied());
        let bytes = bytes.context("missing /GL input")?;
        let external = unit.check_producer(bytes, self.version)?;
        self.type_server |= external;
        self.fingerprint.module(unit, bytes, external)?;
        let path = source.path.as_ptr();
        let token = ptr::from_ref(unit.token.as_deref().context("missing IR token")?).cast::<c_void>();
        if self.debug {
            self.symbols.module(token)?;
        }
        let mut object = Ptr::NULL;
        call!(handler,11,path=>*const u16,self.machine=>u16,unit.offset=>u32,unit.size=>u32,
            token=>*const c_void,0=>u32,&mut object=>&mut Ptr,&mut 0=>&mut u32);
        Ok((object.checked()?, token))
    }

    // The /LTCG:OFF library walk needs names, weak fallbacks and
    // directives, but no cross-module handles or duplicate resolution.
    fn select<const PER_FILE: bool>(
        &mut self,
        handler: Ptr,
        graph: &mut Graph,
        unit: &Unit,
        originals: Option<Originals<'_>>,
        dir: &Path,
        object: &mut Ptr,
    ) -> Result<()> {
        if !PER_FILE && unit.code_import {
            for name in &unit.defines {
                self.symbols.import(name.clone())?;
            }
        }
        if !unit.ir {
            return Ok(());
        }
        let token;
        (*object, token) = self.open(handler, unit, originals, dir)?;
        let mut options = Ptr::NULL;
        call!(*object,8,&mut options=>&mut Ptr,token=>*const c_void);
        if !options.is_null() {
            Interface(options).bytes(|bytes| {
                let text = trim(bytes);
                if !PER_FILE {
                    self.directives.push(b' ');
                    self.directives.extend_from_slice(text);
                }
                graph.directives(text)
            })??;
        }
        let symbols = object.symbols(token)?;
        while let Some(symbol) = symbols.next()? {
            let kind = symbol.value(7)?;
            let mut key = ptr::null();
            if !PER_FILE && matches!(kind, 1 | 2 | 4 | 8) {
                call!(*symbol,4,&mut key=>&mut *const c_void);
            }
            if !PER_FILE && (self.gc || self.symbols.has_largest()) && matches!(kind, 2 | 4 | 8) {
                self.dependencies(*symbol, key)?;
            }
            match kind {
                1 => {
                    let name = symbol.name(6)?;
                    if !PER_FILE {
                        self.symbols.reference(name.clone(), key);
                    }
                    graph.ir_reference(name);
                }
                6 | 7 => {
                    let extended = symbol.query(&EXTENDED_SYMBOL_ID)?;
                    let target = extended.name(8)?;
                    if !PER_FILE {
                        self.symbols.weak_target(target.clone());
                    }
                    graph.weak_reference(symbol.name(6)?, if kind == 6 { 1 } else { 2 }, Some(target));
                }
                2 | 4 if PER_FILE => {
                    graph.defined.insert(symbol.name(6)?);
                }
                _ if PER_FILE => {}
                2 | 4 => {
                    let name = symbol.name(6)?;
                    graph.defined.insert(name.clone());
                    let (mut comdat, mut selection) = (0, 0);
                    call!(*symbol,3,&mut comdat=>&mut i32,&mut selection=>&mut u8);
                    // /WHOLEARCHIVE selects the module. Its COMDATs still
                    // participate in /OPT:REF like direct object inputs.
                    self.symbols.define(name, key, kind == 4, if comdat != 0 { selection } else { 0 })?;
                }
                8 => {
                    if self.debug {
                        self.symbols.local_name(symbol.name(6)?);
                    }
                    self.symbols.local(key);
                }
                _ => self.symbols.disable_gc(),
            }
        }
        Ok(())
    }
}

const IMAGE_ID: Guid = Guid([0xb0, 0x0b, 0x47, 0xa9, 0x1f, 0x91, 0xd1, 0x11, 0xa7, 0x12, 0, 0x60, 8, 0x3e, 0x8c, 0x78]);
const PROGRESS_ID: Guid =
    Guid([0x95, 0x14, 0xc2, 0xc0, 0x42, 0x76, 0x6b, 0x4e, 0x81, 0x81, 0x94, 0xca, 0x77, 0x89, 0xb2, 0x41]);

pub(super) fn index(dir: &Path, manifest: &[u8]) -> Result<()> {
    let mut records = Vec::new();
    let mut resolver = bald_c2_inputs::resolver::Companion(dir, None);
    generate(dir, manifest, &mut resolver, &mut |_| {}, Some(&mut records))?;
    std::fs::write(dir.join("index.c2"), records)?;
    Ok(())
}

fn init_pdb(generator: Ptr, pdb: &[u16]) -> Result<()> {
    call!(generator,14,pdb.as_ptr()=>*const u16,&mut ptr::null()=>&mut *const u16);
    Ok(())
}

pub(super) fn generate(
    dir: &Path,
    manifest: &[u8],
    resolver: &mut dyn Resolver,
    phase: &mut dyn FnMut(&'static str),
    index: Option<&mut Vec<u8>>,
) -> Result<super::Generated> {
    let mut inputs = Inputs::parse(manifest)?;
    ensure!(index.is_none() || (inputs.mode == Mode::Link && !inputs.incremental), "invalid C2 index mode");
    let machine = inputs.machine;
    let dll = bald_c2_toolset::compiler(machine)?;
    let pdb = wide(dll.with_file_name("mspdbcore.dll"))?;
    if inputs.mode == Mode::Convert {
        return convert::batch(dir, &inputs, &dll, &pdb);
    }
    let (handler, version) = loader::load(&dll, machine)?;
    let handler = Interface(handler);
    let minor = version[1];
    let generator = handler.query(&GENERATOR_ID)?;
    if minor >= 50 {
        init_pdb(*generator, &pdb).context("initializing mspdbcore.dll beside c2.dll")?;
    }
    let mut options = vec![wide(if inputs.gc { "-optref" } else { "-msilDebug" })?];
    // C2 needs the profile while loading IR. Supplying it only at CodeGen6
    // leaves call-site data incomplete and can crash profile use on C++.
    if let Some((mode, database)) = &inputs.profile {
        profile::append(&mut options, *mode, database)?;
    }
    let timestamp = if inputs.incremental { u32::from(version[3]) } else { 0 };
    if inputs.incremental {
        options.push(wide("-incremental")?);
        let database = dir.join("generated.ipdb");
        let previous = dir.join("previous.iobj");
        if previous.is_file() && !bald_c2_symbols::reuse::compatible_ipdb(&database, version) {
            std::fs::remove_file(&previous)?;
            std::fs::remove_file(&database)?;
        }
        for (flag, path) in [("-ipdb", database), ("-iobj", previous)] {
            let mut option = std::ffi::OsString::from(flag);
            option.push(path);
            options.push(wide(option)?);
        }
        options.push(wide(format!("-tsiobj{timestamp}"))?);
    }
    let argv: Vec<_> = options.iter().map(|s| s.as_ptr()).collect();
    let host = if inputs.mode == Mode::Status {
        LAST_PERCENT.store(0, Relaxed);
        &STATUS
    } else {
        &HOST
    };
    call!(*handler,4,host=>&Host,0=>u32,argv.len() as u32=>u32,argv.as_ptr()=>*const *const u16);
    let debug = inputs.debug;
    let mut job = Compilation { machine, version, gc: inputs.gc, debug, ..Compilation::default() };
    // The first open returns the session's object reference. Later
    // opens share it, even for distinct files and archive members.
    let mut object = Interface(Ptr::NULL);
    if let Some(records) = index {
        // No references, directives or code generation. Each unit's names
        // are terminated by an empty record, including units with no exports.
        for (i, unit) in inputs.units.iter().enumerate() {
            ensure!(unit.ir && unit.offset == 0 && unit.input as usize == i, "invalid /GL index input");
            let (obj, token) = job.open(*handler, unit, None, dir)?;
            object.0 = obj;
            let symbols = obj.symbols(token)?;
            while let Some(symbol) = symbols.next()? {
                if matches!(symbol.value(7)?, 2 | 4) {
                    let name = symbol.name(6)?;
                    ensure!(!name.is_empty(), "empty /GL external name");
                    records.extend_from_slice(&name);
                    records.push(0);
                }
            }
            records.push(0);
        }
        return Ok(super::Generated { selection: Vec::new(), object: None, owners: Vec::new() });
    }
    if inputs.incremental || inputs.profile.is_some() || resolver.transcript().is_some() {
        job.fingerprint = bald_c2_symbols::reuse::Fingerprint::start(&inputs, version, &dll, manifest);
    }
    if resolver.transcript().is_some() {
        job.fingerprint.record(version);
    }
    let mut graph = Graph::new(&inputs, minor < 36)?;
    let mut start = 0;
    loop {
        let originals = resolver.originals();
        let mut select = |i: usize, g: &mut Graph| -> Result<()> {
            let unit = &inputs.units[i];
            if inputs.mode != Mode::Select && !unit.largest.is_empty() {
                job.symbols.native_largest(unit, g);
            }
            // Per-file code generation skips the combined handle table's
            // duplicate check. Check selected imports before Graph::select
            // installs their definitions. Unselected imports remain lazy.
            if inputs.mode == Mode::Select && unit.code_import {
                for name in &unit.defines {
                    ensure!(
                        !g.defined.contains(name),
                        "duplicate symbol {} defined by an object and an import library",
                        String::from_utf8_lossy(name)
                    );
                }
            }
            g.select(i, unit)?;
            if inputs.mode == Mode::Select {
                job.select::<true>(*handler, g, unit, originals, dir, &mut object.0)
            } else {
                job.select::<false>(*handler, g, unit, originals, dir, &mut object.0)
            }
        };
        for (i, unit) in inputs.units.iter().enumerate().skip(start) {
            if unit.eager {
                select(i, &mut graph)?;
            }
        }
        while let Some(i) = graph.next_member(&inputs.units) {
            select(i, &mut graph)?;
        }
        let Some(request) = graph.take_libraries() else { break };
        start = inputs.units.len();
        let response = resolver.libraries(&request)?;
        job.fingerprint.library(&request, &response);
        let extra = Inputs::parse(&response)?;
        ensure!(extra.machine == machine && extra.discover, "invalid C2 library manifest");
        if !extra.units.is_empty() {
            graph.extend(&extra.units);
            inputs.units.extend(extra.units);
        }
    }
    let mut selection = graph.selection(&inputs.units)?;
    if inputs.mode == Mode::Select {
        graph.conversions(&inputs.units, &mut selection);
    }
    if object.is_null() || inputs.mode == Mode::Select {
        return Ok(super::Generated { selection, object: None, owners: Vec::new() });
    }
    if job.fingerprint.lookup(resolver, &graph, job.gc, &selection)? {
        phase("pe-c2-reuse");
        println!("Bald reused the unchanged MSVC LTCG object");
        return Ok(super::Generated { selection, object: None, owners: Vec::new() });
    }
    // Older C2s need the type server for /Zi on full-codegen
    // fallback (/Gy-), including links without an output PDB.
    if minor < 50 && job.type_server {
        init_pdb(*generator, &pdb).context("initializing mspdbcore.dll beside c2.dll")?;
    }
    let lists = job.symbols.resolve(&graph.external, inputs.gc);
    let roots = Handles { vtable: &TABLE, values: &lists.external };
    let imports = Handles { vtable: &TABLE, values: &lists.imported };
    let discarded = Handles { vtable: &TABLE, values: &lists.discarded };
    let arg = wide(if inputs.dll { "-GD" } else { "-GA" })?;
    // The CRT's selected operator new carries /ThrowingNew. A user
    // replacement or nothrownew.obj must not inherit this assumption.
    let throwing = wide("-ThrowingNew")?;
    let args = [arg.as_ptr(), throwing.as_ptr()];
    let args = &args[..1 + usize::from(graph.throwing_new)];
    let (mut code, mut data, mut metadata) = (Ptr::NULL, Ptr::NULL, Ptr::NULL);
    phase("pe-c2-load");
    call!(*generator,15,args.len() as u32=>u32,args.as_ptr()=>*const *const u16,&roots=>&Handles,
        &imports=>&Handles,&discarded=>&Handles,&mut code=>&mut Ptr,&mut data=>&mut Ptr,
        &mut 0=>&mut u32,&mut metadata=>&mut Ptr);
    let (code, data) = (Interface(code), Interface(data));
    phase("pe-c2-codegen");
    let image = object.query(&IMAGE_ID)?;
    let mut owners = lists.owners;
    if owners.needed() {
        let db = dir.join("generated.ipdb");
        if !inputs.incremental || !db.is_file() || bald_c2_symbols::reuse::compatible_ipdb(&db, version) {
            let count = image.value(4)?;
            code.checked()?
                .bytes(|functions| data.checked()?.bytes(|globals| owners.collect(count, functions, globals))?)??;
        }
    }
    let object = coff::write(
        *image,
        machine,
        coff::Directives::Append(&job.directives, !inputs.incremental),
        timestamp,
        inputs.omit_types,
        &mut owners,
    )
    .context("serializing generated COFF")?;
    phase("pe-c2-coff");
    Ok(super::Generated { selection, object: Some(object), owners: owners.finish() })
}
