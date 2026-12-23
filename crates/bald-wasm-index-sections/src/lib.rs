//! The contents of the sections that number a module's types, imports,
//! functions, tables, memories, tags, globals and exports.
//!
//! `count` is the number of rows, which the caller knows before it has them.
#![forbid(unsafe_code)]

use bald_wasm_binary::binary::{memory_type, name, uint};
use bald_wasm_memory_policy::MemoryType;
use bald_wasm_types::table_type::TableType;

pub mod dylink;

/// What is imported. A function or tag has a type index, and a global a packed type.
pub enum Item<'a> {
    Function(u32),
    Table(&'a TableType),
    Memory(MemoryType),
    Global(u32),
    Tag(u32),
}

pub struct Import<'a> {
    pub module: &'a str,
    pub name: &'a str,
    pub item: Item<'a>,
}

impl Import<'_> {
    pub fn write(&self, out: &mut Vec<u8>) {
        name(out, self.module);
        name(out, self.name);
        match self.item {
            Item::Function(ty) => {
                out.push(0);
                uint(out, ty);
            }
            Item::Table(ty) => {
                out.push(1);
                ty.write(out);
            }
            Item::Memory(ty) => {
                out.push(2);
                memory_type(out, ty);
            }
            Item::Global(ty) => {
                out.push(3);
                bald_wasm_value_types::write_global(out, ty);
            }
            Item::Tag(ty) => {
                out.push(4);
                tag(out, ty);
            }
        }
    }
}

/// The groups are already encoded.
pub fn types(out: &mut Vec<u8>, groups: &[Vec<u8>]) {
    uint(out, groups.len() as u32);
    for group in groups {
        out.extend_from_slice(group);
    }
}

pub fn imports<'a>(out: &mut Vec<u8>, count: u32, rows: impl Iterator<Item = Import<'a>>) {
    uint(out, count);
    for row in rows {
        row.write(out);
    }
}

/// The type of each function, or the functions in an element segment.
pub fn indices(out: &mut Vec<u8>, count: u32, rows: impl Iterator<Item = u32>) {
    uint(out, count);
    for row in rows {
        uint(out, row);
    }
}

pub fn tables(out: &mut Vec<u8>, rows: &[TableType]) {
    uint(out, rows.len() as u32);
    for row in rows {
        row.write(out);
    }
}

pub fn memory(out: &mut Vec<u8>, ty: MemoryType) {
    uint(out, 1);
    memory_type(out, ty);
}

/// Every tag is an exception.
fn tag(out: &mut Vec<u8>, ty: u32) {
    out.push(0);
    uint(out, ty);
}

pub fn tags(out: &mut Vec<u8>, count: u32, rows: impl Iterator<Item = u32>) {
    uint(out, count);
    for row in rows {
        tag(out, row);
    }
}

/// An index in an initializer: where its bytes are, and what replaces them.
pub struct Operand {
    pub start: usize,
    pub end: usize,
    /// Heap types are signed numbers.
    pub signed: bool,
    pub index: u32,
}

/// Write a constant expression with other operands, given in order.
pub fn initializer(out: &mut Vec<u8>, source: &[u8], operands: impl Iterator<Item = Operand>) {
    let mut copied = 0;
    for operand in operands {
        out.extend_from_slice(&source[copied..operand.start]);
        if operand.signed {
            bald_binary_write::write_sleb128(out, i64::from(operand.index));
        } else {
            uint(out, operand.index);
        }
        copied = operand.end;
    }
    out.extend_from_slice(&source[copied..]);
}

/// The constant expression that reads a global.
pub fn global_value(out: &mut Vec<u8>, index: u32) {
    out.push(0x23);
    uint(out, index);
    out.push(0x0b);
}

/// `init` is a whole constant expression.
pub fn global(out: &mut Vec<u8>, ty: u32, init: &[u8]) {
    bald_wasm_value_types::write_global(out, ty);
    out.extend_from_slice(init);
}

pub fn globals<'a>(out: &mut Vec<u8>, count: u32, rows: impl Iterator<Item = (u32, &'a [u8])>) {
    uint(out, count);
    for (ty, init) in rows {
        global(out, ty, init);
    }
}

/// Each row has a name, the kind of thing exported and its index.
pub fn exports<'a>(out: &mut Vec<u8>, count: u32, rows: impl Iterator<Item = (&'a str, u8, u32)>) {
    uint(out, count);
    for (label, kind, index) in rows {
        name(out, label);
        out.push(kind);
        uint(out, index);
    }
}

/// An element segment that puts functions into a table. `offset` is a whole constant expression.
pub fn table_functions(out: &mut Vec<u8>, table: u32, offset: &[u8], count: u32, rows: impl Iterator<Item = u32>) {
    // Without a table index, readers that know only one table accept it.
    if table == 0 {
        uint(out, 0);
    } else {
        uint(out, 2);
        uint(out, table);
    }
    out.extend_from_slice(offset);
    if table != 0 {
        out.push(0);
    }
    indices(out, count, rows);
}

/// An element segment that lets code refer to each of the first `count` functions.
pub fn declared_functions(out: &mut Vec<u8>, count: u32) {
    uint(out, 3);
    out.push(0);
    indices(out, count, 0..count);
}
