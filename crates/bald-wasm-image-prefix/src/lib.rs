#![forbid(unsafe_code)]
use anyhow::Result;
use bald_wasm_binary::binary::{section, uint};
use bald_wasm_index_sections::{self as sections, Import, Item};
use bald_wasm_object::object::Object;

mod dylink;

pub struct Prefix<'ctx, 'a> {
    pub opts: &'ctx bald_wasm_options::Options,
    pub inputs: bald_wasm_object::numbering::FinalInputs<'ctx, 'a>,
    pub data: &'ctx [(usize, usize)],
    pub function_layout: &'ctx bald_wasm_memory_types::FinalFunctions,
    pub data_end: u64,
    pub table_size: u64,
    pub libraries: &'ctx [bald_wasm_dso::dso::Library],
    pub exports: &'ctx std::collections::BTreeMap<String, (usize, usize)>,
    pub symbols: &'ctx [(usize, usize)],
    pub dynamic_got: &'ctx std::collections::BTreeMap<(usize, usize), u32>,
    pub types: bald_wasm_types::types::TypeGroups,
    pub imports: &'ctx [(bald_wasm_object::object::Import<'a>, u32)],
    pub global_imports: &'ctx [bald_wasm_object::object::Import<'a>],
    pub tag_imports: &'ctx [(bald_wasm_object::object::Import<'a>, u32)],
    pub import_order: Option<&'ctx [(u8, u32)]>,
    pub tables: &'ctx bald_wasm_tables::tables::Tables<'a>,
    pub memory_type: bald_wasm_memory_policy::MemoryType,
    pub functions: &'ctx [(usize, usize)],
    pub weak_functions: &'ctx [bald_wasm_object::object::Stub],
    pub tls_type: u32,
    pub void_type: u32,
    pub wrappers: &'ctx [(u32, Vec<u8>)],
    pub live_tags: &'ctx std::collections::BTreeSet<(usize, usize)>,
}
fn row<'a>(import: &bald_wasm_object::object::Import<'a>, item: Item<'a>) -> Import<'a> {
    Import { module: import.module, name: import.name, item }
}

/// The start of the module, up to its tags. Also returns scratch space.
pub fn emit(input: Prefix<'_, '_>) -> Result<(Vec<u8>, Vec<u8>)> {
    let mut output = b"\0asm\x01\0\0\0".to_vec();
    let mut p = vec![];
    let memory = &input.opts.memory_interface;
    dylink::write(&input, &mut output, &mut p)?;
    write_types(input.types.groups(), &mut output, &mut p);
    let imports = Imports {
        memory: memory.import(),
        memory_type: input.memory_type,
        tables: &input.tables.imports,
        globals: input.global_imports,
        functions: input.imports,
        tags: input.tag_imports,
        order: input.import_order,
    };
    imports.write(&mut output, &mut p);
    let (objects, type_maps) = (input.inputs.objects(), input.inputs.rows());
    let functions = Functions {
        layout: input.function_layout,
        own: input.functions,
        weak: input.weak_functions,
        wrappers: input.wrappers,
        tls_type: input.tls_type,
        void_type: input.void_type,
        objects,
        type_maps,
    };
    functions.write(&mut output, &mut p);
    write_tables(&input.tables.definitions, &mut output, &mut p);
    if !memory.imported() {
        write_memory(input.memory_type, &mut output, &mut p);
    }
    write_tags(input.live_tags, objects, type_maps, &mut output, &mut p);
    Ok((output, p))
}

/// Everything that the module imports.
#[derive(Clone, Copy)]
struct Imports<'c, 'a> {
    /// The module and name of the memory.
    memory: Option<(&'c str, &'c str)>,
    memory_type: bald_wasm_memory_policy::MemoryType,
    tables: &'c [(bald_wasm_object::object::Import<'a>, bald_wasm_types::table_type::TableType)],
    globals: &'c [bald_wasm_object::object::Import<'a>],
    functions: &'c [(bald_wasm_object::object::Import<'a>, u32)],
    tags: &'c [(bald_wasm_object::object::Import<'a>, u32)],
    /// The order of functions and tags, by kind and index.
    order: Option<&'c [(u8, u32)]>,
}

/// Whether the loader's bases are among the first imports.
fn is_base(import: &bald_wasm_object::object::Import<'_>) -> bool {
    import.module == "env"
        && matches!(import.name, "__stack_pointer" | "__init_stack_pointer" | "__memory_base" | "__table_base")
}

impl Imports<'_, '_> {
    /// Import a function or a tag.
    fn write_ordered(self, kind: u8, index: usize, p: &mut Vec<u8>) {
        if kind == 0 {
            let (import, ty) = &self.functions[index];
            row(import, Item::Function(*ty)).write(p);
        } else {
            let (import, ty) = &self.tags[index];
            row(import, Item::Tag(*ty)).write(p);
        }
    }

    fn count(self) -> u32 {
        self.functions.len() as u32
            + self.globals.len() as u32
            + self.tags.len() as u32
            + u32::from(self.memory.is_some())
            + self.tables.len() as u32
    }

    fn write(self, output: &mut Vec<u8>, p: &mut Vec<u8>) {
        let count = self.count();
        if count == 0 {
            return;
        }
        p.clear();
        uint(p, count);
        // As in wasm-ld: the memory, then the table, the loader's bases,
        // the other imports and the GOT. Indices count each kind separately,
        // so the order of kinds is free.
        if let Some((module, name)) = self.memory {
            Import { module, name, item: Item::Memory(self.memory_type) }.write(p);
        }
        for (import, ty) in self.tables {
            row(import, Item::Table(ty)).write(p);
        }
        let bases = self.globals.iter().take_while(|import| is_base(import)).count();
        write_globals(&self.globals[..bases], p);
        self.write_functions(p);
        write_globals(&self.globals[bases..], p);
        section(output, 2, p);
    }

    fn write_functions(self, p: &mut Vec<u8>) {
        if let Some(order) = self.order {
            for &(kind, index) in order {
                self.write_ordered(kind, index as usize, p);
            }
        } else {
            for (import, ty) in self.functions {
                row(import, Item::Function(*ty)).write(p);
            }
            for (import, ty) in self.tags {
                row(import, Item::Tag(*ty)).write(p);
            }
        }
    }
}

fn write_globals(imports: &[bald_wasm_object::object::Import<'_>], p: &mut Vec<u8>) {
    for import in imports {
        row(import, Item::Global(import.ty)).write(p);
    }
}

/// The functions that the module defines.
#[derive(Clone, Copy)]
struct Functions<'c, 'a> {
    layout: &'c bald_wasm_memory_types::FinalFunctions,
    /// Functions of the inputs.
    own: &'c [(usize, usize)],
    weak: &'c [bald_wasm_object::object::Stub],
    wrappers: &'c [(u32, Vec<u8>)],
    tls_type: u32,
    void_type: u32,
    objects: &'c [Object<'a>],
    type_maps: &'c [Vec<u32>],
}

impl Functions<'_, '_> {
    /// Write the type of each function.
    fn write(self, output: &mut Vec<u8>, p: &mut Vec<u8>) {
        let layout = self.layout;
        // Always offer the constructor dispatcher. Like wasm-ld it is called by
        // startup code, not installed as a start section that could run it twice.
        if layout.function_count == 0 {
            return;
        }
        p.clear();
        uint(p, layout.function_count);
        if layout.ctors_id.is_some() {
            uint(p, self.void_type);
        }
        if layout.tls_id.is_some() {
            uint(p, self.tls_type);
        }
        let (before, after) = self.own.split_at(layout.signature_prefix);
        self.write_own(before, p);
        for stub in self.weak {
            uint(p, stub.ty);
        }
        for _ in 0..layout.runtime_void_count() {
            uint(p, self.void_type);
        }
        self.write_own(after, p);
        for (ty, _) in self.wrappers {
            uint(p, *ty);
        }
        section(output, 3, p);
    }

    /// The types of functions of the inputs.
    fn write_own(self, functions: &[(usize, usize)], p: &mut Vec<u8>) {
        for &(i, ci) in functions {
            uint(p, self.type_maps[i][self.objects[i].functions[ci] as usize]);
        }
    }
}

fn write_tags(
    tags: &std::collections::BTreeSet<(usize, usize)>,
    objects: &[Object<'_>],
    type_maps: &[Vec<u32>],
    output: &mut Vec<u8>,
    p: &mut Vec<u8>,
) {
    if tags.is_empty() {
        return;
    }
    p.clear();
    let rows = tags.iter().map(|&(oi, ti)| type_maps[oi][objects[oi].tags[ti] as usize]);
    sections::tags(p, tags.len() as u32, rows);
    section(output, 13, p);
}

fn write_types(groups: &[Vec<u8>], output: &mut Vec<u8>, p: &mut Vec<u8>) {
    // As in wasm-ld, a module without types or functions has neither section.
    if !groups.is_empty() {
        p.clear();
        sections::types(p, groups);
        section(output, 1, p);
    }
}

fn write_tables(definitions: &[bald_wasm_types::table_type::TableType], output: &mut Vec<u8>, p: &mut Vec<u8>) {
    if !definitions.is_empty() {
        p.clear();
        sections::tables(p, definitions);
        section(output, 4, p);
    }
}

fn write_memory(ty: bald_wasm_memory_policy::MemoryType, output: &mut Vec<u8>, p: &mut Vec<u8>) {
    p.clear();
    sections::memory(p, ty);
    section(output, 5, p);
}
