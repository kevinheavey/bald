#![forbid(unsafe_code)]
//! What each section of an object holds. Each function reads the contents of
//! one section or subsection from its count on, and leaves the rest to the
//! caller. `WasmParse*` in verification/aeneas proves them one by one.
use anyhow::{Context, Result, bail, ensure};
use bald_wasm_binary::binary::Reader;
use bald_wasm_const_expr::global::GlobalRef;
use bald_wasm_object::object::{Chunk, ChunkMeta, Comdat, ComdatKind, Import};
use bald_wasm_types::table_type::TableType;

/// The sections of a file.
pub struct Frames<'a> {
    /// The id of each section.
    pub ids: Vec<u8>,
    /// The contents of each section.
    pub bodies: Vec<&'a [u8]>,
}

/// The sections of a file. `bytes` come after the header.
pub fn frames(bytes: &[u8]) -> Result<Frames<'_>> {
    split(bytes, true)
}

/// The subsections of `linking`. Unknown ones are kept, for a later version
/// of the format.
pub fn subsections(bytes: &[u8]) -> Result<Frames<'_>> {
    split(bytes, false)
}

/// Only the custom sections of a `file` can have the same id.
fn split(bytes: &[u8], file: bool) -> Result<Frames<'_>> {
    let mut r = Reader::new(bytes);
    // Room for all sections of most objects.
    let mut o = Frames { ids: Vec::with_capacity(16), bodies: Vec::with_capacity(16) };
    let mut seen = [false; 256];
    while !r.done() {
        let id = r.byte()?;
        let body = r.blob()?;
        ensure!(!file || id < 14, "unsupported section {id}");
        if !file || id != 0 {
            ensure!(!seen[id as usize], "duplicate {} {id}", if file { "section" } else { "linking subsection" });
            seen[id as usize] = true;
        }
        o.ids.push(id);
        o.bodies.push(body);
    }
    Ok(o)
}

impl<'a> Frames<'a> {
    /// The contents of a section that a file can have only once.
    pub fn known(&self, id: u8) -> Option<&'a [u8]> {
        for (at, &found) in self.ids.iter().enumerate() {
            if found == id {
                return Some(self.bodies[at]);
            }
        }
        None
    }

    /// What `read` makes of a section, if the file has it.
    #[inline(always)]
    pub fn section<T>(&self, id: u8, read: impl FnOnce(&mut Reader<'a>) -> Result<T>) -> Result<Option<T>> {
        match self.known(id) {
            Some(body) => Ok(Some(whole(body, read)?)),
            None => Ok(None),
        }
    }

    /// The number and contents of each custom section.
    pub fn custom(&self) -> impl Iterator<Item = (usize, &'a [u8])> {
        self.bodies.iter().copied().enumerate().filter(|&(at, _)| self.ids[at] == 0)
    }
}

/// Read all of `bytes`.
#[inline(always)]
fn whole<'a, T>(bytes: &'a [u8], read: impl FnOnce(&mut Reader<'a>) -> Result<T>) -> Result<T> {
    let mut s = Reader::new(bytes);
    let value = read(&mut s)?;
    s.finish()?;
    Ok(value)
}

/// What the sections of a file hold, but for types, exports, element segments
/// and custom sections.
pub struct Module<'a> {
    pub imports: Imports<'a>,
    pub functions: Vec<u32>,
    pub tables: Vec<TableType>,
    pub memory64: bool,
    pub tags: Vec<u32>,
    pub globals: Globals<'a>,
    pub code: Vec<Chunk<'a>>,
    pub data: Segments<'a>,
}

pub fn module<'a>(frames: &Frames<'a>) -> Result<Module<'a>> {
    let imports = frames.section(2, imports)?.unwrap_or_default();
    let functions = frames.section(3, functions)?.unwrap_or_default();
    let tables = frames.section(4, tables)?.unwrap_or_default();
    let memory = frames.section(5, memory)?;
    ensure!(imports.memory.is_none() || memory.is_none(), "multiple input memories are unsupported");
    let memory64 = memory.or(imports.memory).unwrap_or(false);
    let tags = frames.section(13, tags)?.unwrap_or_default();
    let globals = frames.section(6, globals)?.unwrap_or_default();
    ensure!(frames.known(8).is_none(), "start functions in objects are not supported");
    let code = frames.section(10, bodies)?.unwrap_or_default();
    let data = frames.section(11, |s| segments(s, memory64))?.unwrap_or_default();
    let count = frames.section(12, |s| s.u32())?;
    ensure!(count.is_none_or(|count| count as usize == data.chunks.len()), "data count mismatch");
    Ok(Module { imports, functions, tables, memory64, tags, globals, code, data })
}

/// The import section, by index space.
#[derive(Default)]
pub struct Imports<'a> {
    pub functions: Vec<Import<'a>>,
    pub globals: Vec<Import<'a>>,
    pub tags: Vec<Import<'a>>,
    pub tables: Vec<Import<'a>>,
    pub table_types: Vec<TableType>,
    /// Whether the imported memory is 64-bit, if there is one.
    pub memory: Option<bool>,
}

pub fn imports<'a>(s: &mut Reader<'a>) -> Result<Imports<'a>> {
    let count = s.u32()?;
    let mut o = Imports::default();
    for _ in 0..count {
        import(s, &mut o)?;
    }
    Ok(o)
}

#[inline(always)]
fn import<'a>(s: &mut Reader<'a>, o: &mut Imports<'a>) -> Result<()> {
    let module = s.name_ref()?;
    let name = s.name_ref()?;
    match s.byte()? {
        0 => {
            let ty = s.u32()?;
            o.functions.push(Import { module, name, ty });
        }
        1 => {
            let ty = TableType::read(s)?;
            o.tables.push(Import { module, name, ty: u32::from(ty.wide) << 2 });
            o.table_types.push(ty);
        }
        2 => {
            ensure!(o.memory.is_none(), "multiple input memories are unsupported");
            o.memory = Some(memory_limits(s, "unsupported input memory limits")?);
        }
        3 => {
            let ty = bald_wasm_value_types::read_global(s)?;
            o.globals.push(Import { module, name, ty });
        }
        4 => {
            ensure!(s.byte()? == 0, "invalid exception tag attribute");
            let ty = s.u32()?;
            o.tags.push(Import { module, name, ty });
        }
        k => bail!("unsupported import kind {k}"),
    }
    Ok(())
}

/// Validate a memory type, returning whether it is 64-bit.
fn memory_limits(s: &mut Reader<'_>, unsupported: &'static str) -> Result<bool> {
    let flags = s.u32()?;
    ensure!(flags & !13 == 0, "{unsupported}");
    let memory64 = flags & 4 != 0;
    let minimum = s.address(memory64)?;
    let maximum = maximum(s, flags, memory64)?;
    let page_bits = page_bits(s, flags)?;
    check_pages(minimum, maximum, if memory64 { 64 } else { 32 }, page_bits)?;
    Ok(memory64)
}

#[inline(always)]
fn maximum(s: &mut Reader<'_>, flags: u32, memory64: bool) -> Result<Option<u64>> {
    if flags & 1 != 0 { Ok(Some(s.address(memory64)?)) } else { Ok(None) }
}

#[inline(always)]
fn page_bits(s: &mut Reader<'_>, flags: u32) -> Result<u32> {
    if flags & 8 == 0 {
        return Ok(16);
    }
    let bits = s.u32()?;
    ensure!(bits < 32, "invalid input memory page size");
    Ok(bits)
}

#[inline(always)]
fn check_pages(minimum: u64, maximum: Option<u64>, address_bits: u32, page_bits: u32) -> Result<()> {
    ensure!(maximum.is_none_or(|max| minimum <= max), "memory minimum exceeds maximum");
    let max_pages = 1u128 << (address_bits - page_bits);
    ensure!(
        u128::from(minimum) <= max_pages && maximum.is_none_or(|max| u128::from(max) <= max_pages),
        "input memory limits exceed the address width"
    );
    Ok(())
}

/// The type of each function.
pub fn functions(s: &mut Reader<'_>) -> Result<Vec<u32>> {
    let count = s.u32()? as usize;
    let mut types = Vec::with_capacity(count.min(s.bytes.len() - s.pos));
    for _ in 0..count {
        types.push(s.u32()?);
    }
    Ok(types)
}

/// The type of each exception tag.
pub fn tags(s: &mut Reader<'_>) -> Result<Vec<u32>> {
    let count = s.u32()?;
    let mut types = Vec::new();
    for _ in 0..count {
        ensure!(s.byte()? == 0, "invalid exception tag attribute");
        types.push(s.u32()?);
    }
    Ok(types)
}

/// The type of each table that the file defines.
pub fn tables(s: &mut Reader<'_>) -> Result<Vec<TableType>> {
    let count = s.u32()?;
    let mut types = Vec::new();
    for _ in 0..count {
        types.push(TableType::read(s)?);
    }
    Ok(types)
}

/// The only memory. Returns whether it is 64-bit.
pub fn memory(s: &mut Reader<'_>) -> Result<bool> {
    ensure!(s.u32()? == 1, "partial objects must have one memory");
    memory_limits(s, "unsupported partial object memory limits")
}

/// The globals that the file defines.
#[derive(Default)]
pub struct Globals<'a> {
    pub types: Vec<u32>,
    pub references: Vec<Vec<GlobalRef>>,
    /// The first values, as the bytes of their expressions.
    pub chunks: Vec<Chunk<'a>>,
}

pub fn globals<'a>(s: &mut Reader<'a>) -> Result<Globals<'a>> {
    let count = s.u32()?;
    let mut o = Globals::default();
    for _ in 0..count {
        o.types.push(bald_wasm_value_types::read_global(s)?);
        let start = s.pos;
        o.references.push(bald_wasm_const_expr::global::read(s)?);
        o.chunks.push(Chunk::new(&s.bytes[start..s.pos], start as u32));
    }
    Ok(o)
}

/// The body of each function.
pub fn bodies<'a>(s: &mut Reader<'a>) -> Result<Vec<Chunk<'a>>> {
    let count = s.u32()? as usize;
    let mut code = Vec::with_capacity(count.min(s.bytes.len() - s.pos));
    for index in 0..count {
        let body = item(s)?;
        check_body(body.bytes).with_context(|| format!("malformed body of function {index}"))?;
        code.push(body);
    }
    Ok(code)
}

/// Bytes with their size before them.
#[inline(always)]
fn item<'a>(s: &mut Reader<'a>) -> Result<Chunk<'a>> {
    let size = s.u32()?;
    let start = s.pos as u32;
    Ok(Chunk::new(s.take(size as usize)?, start))
}

/// Check that a function body starts with a well-formed vector of local
/// declarations, which an assembler-written body without `.functype` lacks
/// (LLD #63811). Its instructions are left to the engine's validation.
fn check_body(body: &[u8]) -> Result<()> {
    let mut r = Reader::new(body);
    for _ in 0..r.u32()? {
        r.u32()?;
        bald_wasm_value_types::read_value(&mut r)?;
    }
    Ok(())
}

/// The data segments.
#[derive(Default)]
pub struct Segments<'a> {
    pub chunks: Vec<Chunk<'a>>,
    pub names: Vec<&'a str>,
    pub strings: Vec<bool>,
    pub passive: Vec<bool>,
}

pub fn segments<'a>(s: &mut Reader<'a>, memory64: bool) -> Result<Segments<'a>> {
    let count = s.u32()? as usize;
    // Even an empty passive segment has a flag and length.
    let capacity = count.min((s.bytes.len() - s.pos) / 2);
    let mut o = Segments {
        chunks: Vec::with_capacity(capacity),
        names: Vec::with_capacity(capacity),
        strings: Vec::with_capacity(capacity),
        passive: Vec::with_capacity(capacity),
    };
    for _ in 0..count {
        let flags = s.u32()?;
        placement(s, flags, memory64)?;
        o.chunks.push(item(s)?);
        o.names.push("");
        o.strings.push(false);
        o.passive.push(flags == 1);
    }
    Ok(o)
}

/// Skip where a segment goes in the object's own memory.
#[inline(always)]
fn placement(s: &mut Reader<'_>, flags: u32, memory64: bool) -> Result<()> {
    match flags {
        0 => data_offset(s, memory64),
        1 => Ok(()),
        2 => {
            ensure!(s.u32()? == 0, "invalid data memory index");
            data_offset(s, memory64)
        }
        _ => bail!("invalid data segment flags"),
    }
}

/// Skip the address of a segment in the object, which means nothing in the output.
#[inline(always)]
fn data_offset(s: &mut Reader<'_>, memory64: bool) -> Result<()> {
    let start = s.pos;
    if s.byte()? == if memory64 { 0x42 } else { 0x41 } {
        constant(s, memory64)?;
        if s.byte()? == 0x0b {
            return Ok(());
        }
    }
    s.pos = start;
    address(s)
}

/// Any constant expression. LLVM writes only numbers.
#[cold]
#[inline(never)]
fn address(s: &mut Reader<'_>) -> Result<()> {
    bald_wasm_const_expr::global::read(s)?;
    Ok(())
}

#[inline(always)]
fn constant(s: &mut Reader<'_>, wide: bool) -> Result<i64> {
    if wide { s.i64() } else { Ok(i64::from(s.i32()?)) }
}

/// Subsection 5 of `linking`: alignment and flags of the segments. Returns
/// their names and which of them hold strings.
pub fn segment_info<'a>(
    sub: &mut Reader<'a>,
    chunks: &mut [Chunk<'_>],
    memory64: bool,
) -> Result<(Vec<&'a str>, Vec<bool>)> {
    ensure!(sub.u32()? as usize == chunks.len(), "segment metadata count mismatch");
    let mut names = Vec::with_capacity(chunks.len());
    let mut strings = Vec::with_capacity(chunks.len());
    #[expect(clippy::needless_range_loop, reason = "Aeneas has no model of iter_mut() beside the pushes")]
    for index in 0..chunks.len() {
        let info = info(sub, memory64)?;
        names.push(info.name);
        strings.push(info.flags & 1 != 0);
        describe(&mut chunks[index], info);
    }
    Ok((names, strings))
}

#[inline(always)]
fn describe(chunk: &mut Chunk<'_>, info: Info<'_>) {
    chunk.alignment_and_flags = info.alignment;
    chunk.tls = info.tls;
    chunk.retain = info.flags & 4 != 0;
}

struct Info<'a> {
    name: &'a str,
    alignment: ChunkMeta,
    flags: u32,
    tls: bool,
}

#[inline(always)]
fn info<'a>(sub: &mut Reader<'a>, memory64: bool) -> Result<Info<'a>> {
    let name = sub.name_ref()?;
    let alignment = ChunkMeta::aligned(sub.u32()?, memory64)?;
    let flags = sub.u32()?;
    // Like wasm-ld, imply TLS from the segment name: LLVM
    // 13 objects and LLD partial links omit the flag.
    let tls = flags & 2 != 0 || name.starts_with(".tdata") || name.starts_with(".tbss");
    Ok(Info { name, alignment, flags, tls })
}

/// Subsection 6 of `linking`: priority and symbol of each constructor.
pub fn constructors(sub: &mut Reader<'_>) -> Result<Vec<(u32, usize)>> {
    let count = sub.u32()?;
    let mut found = Vec::new();
    for _ in 0..count {
        let priority = sub.u32()?;
        found.push((priority, sub.u32()? as usize));
    }
    Ok(found)
}

/// Where the items that a file defines itself stand in each index space.
/// Imports come before them.
#[derive(Clone, Copy)]
pub struct Defined {
    pub imports: usize,
    pub count: usize,
}
impl Defined {
    fn has(self, index: usize) -> bool {
        index >= self.imports && index - self.imports < self.count
    }
}

/// What a COMDAT group can hold.
pub struct Members<'a> {
    pub data: usize,
    pub functions: Defined,
    pub globals: Defined,
    pub tags: Defined,
    /// The ids of all sections.
    pub sections: &'a [u8],
}

/// Subsection 7 of `linking`.
pub fn comdats<'a>(sub: &mut Reader<'a>, t: &Members<'_>) -> Result<Vec<Comdat<'a>>> {
    let count = sub.u32()?;
    let mut groups = Vec::new();
    for _ in 0..count {
        let name = sub.name_ref()?;
        ensure!(sub.u32()? == 0, "invalid COMDAT flags");
        groups.push(Comdat { name, entries: members(sub, t)?, discarded: false });
    }
    Ok(groups)
}

fn members(sub: &mut Reader<'_>, t: &Members<'_>) -> Result<Vec<(ComdatKind, u32)>> {
    let count = sub.u32()?;
    let mut entries = Vec::new();
    for _ in 0..count {
        let kind = sub.byte()?;
        let index = sub.u32()?;
        let kind = member(kind, index as usize, t)
            .with_context(|| format!("unsupported or invalid COMDAT member kind {kind}"))?;
        entries.push((kind, index));
    }
    Ok(entries)
}

fn member(kind: u8, i: usize, t: &Members<'_>) -> Option<ComdatKind> {
    match kind {
        0 if i < t.data => Some(ComdatKind::Data),
        1 if t.functions.has(i) => Some(ComdatKind::Function),
        2 if t.globals.has(i) => Some(ComdatKind::Global),
        3 if t.tags.has(i) => Some(ComdatKind::Tag),
        5 if i < t.sections.len() && t.sections[i] == 0 => Some(ComdatKind::Custom),
        _ => None,
    }
}
