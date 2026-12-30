//! The symbol table of an object's `linking` section.
use crate::object::{Chunk, Import, Object, Symbol};
use anyhow::{Context, Result, bail, ensure};
use bald_wasm_binary::binary::Reader;

#[derive(Default)]
pub(crate) struct Symbols<'a> {
    pub rows: Vec<Symbol<'a>>,
    /// Undefined declarations with an explicit import field or module.
    pub import_constraints: Vec<usize>,
    /// How many of the symbols are tables.
    pub tables: usize,
}

/// An index space: its imports, which come first, and how many items the
/// object defines itself.
#[derive(Clone, Copy)]
struct Space<'o, 'a> {
    imports: &'o [Import<'a>],
    defined: usize,
    /// Where the marks of its imports begin.
    base: usize,
}

/// What symbols refer to.
#[derive(Clone, Copy)]
struct Tables<'o, 'a> {
    functions: Space<'o, 'a>,
    globals: Space<'o, 'a>,
    tags: Space<'o, 'a>,
    tables: Space<'o, 'a>,
    segments: &'o [Chunk<'a>],
    memory64: bool,
    sections: usize,
}

/// Read the symbols of `o`, which has everything that they refer to already.
pub(crate) fn read<'a>(sub: &mut Reader<'a>, o: &Object<'a>, sections: usize) -> Result<Symbols<'a>> {
    let globals = o.imports.len();
    let tags = globals + o.globals.len();
    let tables = tags + o.tag_imports.len();
    read_table(
        sub,
        Tables {
            functions: Space { imports: &o.imports, defined: o.functions.len(), base: 0 },
            globals: Space { imports: &o.globals, defined: o.defined_globals.len(), base: globals },
            tags: Space { imports: &o.tag_imports, defined: o.tags.len(), base: tags },
            tables: Space { imports: &o.tables, defined: o.table_types.len() - o.tables.len(), base: tables },
            segments: &o.data,
            memory64: o.memory64,
            sections,
        },
        tables + o.tables.len(),
    )
}

fn read_table<'a>(sub: &mut Reader<'a>, t: Tables<'_, 'a>, imports: usize) -> Result<Symbols<'a>> {
    let count = sub.u32()? as usize;
    // Every symbol needs at least kind, flags and index/name
    // length. Never reserve from an untrusted count alone.
    let mut rows = Vec::with_capacity(count.min((sub.bytes.len() - sub.pos) / 3));
    let mut import_constraints = Vec::new();
    let mut tables = 0;
    let mut named = vec![false; imports];
    for _ in 0..count {
        let (symbol, constrained) = symbol(sub, t, &mut named)?;
        if constrained {
            import_constraints.push(rows.len());
        }
        if symbol.kind == 5 {
            tables += 1;
        }
        rows.push(symbol);
    }
    Ok(Symbols { rows, import_constraints, tables })
}

/// Read one symbol, and say whether its import has an explicit field or
/// module. `named` marks the imports that gave a symbol its name.
#[inline(always)]
fn symbol<'a>(sub: &mut Reader<'a>, t: Tables<'_, 'a>, named: &mut [bool]) -> Result<(Symbol<'a>, bool)> {
    let kind = sub.byte()?;
    let flags = sub.u32()?;
    ensure!(
        (flags & 3 != 3 || (kind == 1 && flags & 0x10 == 0)) && (flags & 0x200 == 0 || kind == 1),
        "invalid common/absolute symbol flags"
    );
    ensure!(kind != 1 || flags & 0x300 != 0x300, "TLS data symbol cannot be absolute");
    let (symbol, constrained) = body(sub, kind, flags, t, named)?;
    let undefined = flags & 0x10 != 0;
    ensure!(!(undefined && flags & 3 == 2), "undefined local symbol");
    // Only a function or an address can be null.
    ensure!(!(undefined && flags & 3 == 1 && matches!(kind, 2 | 4 | 5)), "undefined weak global, tag or table symbol");
    Ok((symbol, constrained))
}

/// What follows the kind and the flags.
#[inline(always)]
fn body<'a>(
    sub: &mut Reader<'a>,
    kind: u8,
    flags: u32,
    t: Tables<'_, 'a>,
    named: &mut [bool],
) -> Result<(Symbol<'a>, bool)> {
    match kind {
        0 => indexed(sub, kind, flags, t.functions, named),
        1 => Ok((data(sub, flags, t.memory64, t.segments)?, false)),
        2 => indexed(sub, kind, flags, t.globals, named),
        3 => {
            let index = sub.u32()?;
            ensure!((index as usize) < t.sections, "invalid section symbol");
            Ok((Symbol { kind, flags, index, offset: 0, size: 0, alignment: 0, name: "" }, false))
        }
        4 => indexed(sub, kind, flags, t.tags, named),
        5 => indexed(sub, kind, flags, t.tables, named),
        _ => bail!("unsupported symbol kind {kind}"),
    }
}

/// A symbol for an item of an index space.
#[inline(always)]
fn indexed<'a>(
    sub: &mut Reader<'a>,
    kind: u8,
    flags: u32,
    space: Space<'_, 'a>,
    named: &mut [bool],
) -> Result<(Symbol<'a>, bool)> {
    let index = sub.u32()?;
    let at = index as usize;
    let (name, constrained) = if flags & 0x10 == 0 {
        let first = space.imports.len();
        ensure!(at >= first && at - first < space.defined, "invalid defined symbol index");
        (sub.name_ref()?, false)
    } else {
        ensure!(at < space.imports.len(), "invalid imported symbol index");
        let import = &space.imports[at];
        if flags & 0x40 != 0 {
            (sub.name_ref()?, true)
        } else {
            // Two symbols named by one import are one name twice, which
            // LLVM refuses: the output would call through either type.
            let name = import.name;
            ensure!(!std::mem::replace(&mut named[space.base + at], true), "duplicate symbol name {name}");
            (name, import.module != "env")
        }
    };
    Ok((Symbol { kind, flags, index, offset: 0, size: 0, alignment: 0, name }, constrained))
}

/// A symbol for part of a data segment, or for an address.
#[inline(always)]
fn data<'a>(sub: &mut Reader<'a>, flags: u32, memory64: bool, segments: &[Chunk<'a>]) -> Result<Symbol<'a>> {
    let name = sub.name_ref()?;
    let mut symbol = Symbol { kind: 1, flags, index: 0, offset: 0, size: 0, alignment: 0, name };
    if symbol.undefined() {
        return Ok(symbol);
    }
    if symbol.common() {
        symbol.size = sub.address(memory64)?;
        symbol.alignment = u32::from(sub.byte()?);
        ensure!(symbol.alignment < if memory64 { 64 } else { 32 }, "invalid common alignment");
        return Ok(symbol);
    }
    symbol.index = sub.u32()?;
    symbol.offset = sub.address(memory64)?;
    symbol.size = sub.address(memory64)?;
    if !symbol.absolute() {
        let segment = segments.get(symbol.index as usize).context("invalid data symbol segment")?;
        // Like LLVM's reader, bound only the offset:
        // assembly may give a symbol a larger size.
        ensure!(symbol.offset <= segment.bytes.len() as u64, "data symbol out of bounds");
    }
    Ok(symbol)
}
