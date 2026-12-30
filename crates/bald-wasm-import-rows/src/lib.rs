#![forbid(unsafe_code)]
//! The functions, globals and tags that a module imports, and the symbol that each stands for.
use anyhow::Result;
use bald_wasm_binary::Ref;
use bald_wasm_got_module::GotModule;
use bald_wasm_import_identities::{Aliases, FunctionImports};
use bald_wasm_import_names::{ImportNames, preemptible};
use bald_wasm_object::object::{Import, Object, Symbol};
use bald_wasm_options::Options;
use bald_wasm_resolution::link::{function_type_index, import_mismatch};
use bald_wasm_values::numbers::intern;
use bald_wasm_values::values::SymbolValues;
use bald_wasm_wrap::wrap::{import_spelling, output_name};
use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;

/// What an undefined symbol becomes.
#[derive(Clone, Copy)]
pub enum Use {
    /// Nothing here: the linker defines it, or it is an error.
    Other,
    /// A fixed value, such as 0 for what nothing defines.
    Value(u64),
    /// The import with its name that the linker has made itself.
    Own,
    Function,
    /// An import that no call uses, as calls go to a stub.
    UnusedFunction,
    Global,
    Tag,
    /// The global with its address, which a loader sets.
    Address,
}

/// The inputs' symbols and how to spell their imports.
pub struct Symbols<'c, 'a> {
    pub opts: &'c Options,
    pub objects: &'c [Object<'a>],
    pub type_maps: &'c [Vec<u32>],
    pub names: &'c ImportNames<'a>,
    pub pointer_type: u8,
}

impl<'c, 'a> Symbols<'c, 'a> {
    fn get(&self, r: Ref) -> &'c Symbol<'a> {
        &self.objects[r.0].symbols[r.1]
    }

    fn spelled(&self, r: Ref, import: &Import<'a>) -> Import<'a> {
        import_spelling(self.opts, bald_wasm_import_names::spelling(self.names, self.get(r).name, import))
    }

    /// What an import of a function has in the object, and its type here.
    fn function(&self, r: Ref) -> (&'c Import<'a>, u32) {
        let import = &self.objects[r.0].imports[self.get(r).index as usize];
        (import, self.type_maps[r.0][import.ty as usize])
    }

    fn global(&self, r: Ref) -> Result<(&'c Import<'a>, u32)> {
        let import = &self.objects[r.0].globals[self.get(r).index as usize];
        Ok((import, bald_wasm_value_types::remap_value(import.ty, &self.type_maps[r.0])?))
    }

    fn tag(&self, r: Ref) -> (&'c Import<'a>, u32) {
        let import = &self.objects[r.0].tag_imports[self.get(r).index as usize];
        (import, self.type_maps[r.0][import.ty as usize])
    }

    /// The global that a loader sets to the address of a symbol.
    fn address(&self, r: Ref) -> Import<'a> {
        let symbol = self.get(r);
        let module = if symbol.kind == 0 { GotModule::Func } else { GotModule::Mem };
        Import {
            module: module.name(),
            name: output_name(self.opts, symbol.name),
            ty: 0x100 | u32::from(self.pointer_type),
        }
    }
}

/// The number of each import with a module, name and type.
type Ids<'a> = HashMap<(&'a str, &'a str, u32), u32>;

pub struct Rows<'a> {
    /// Each function and its type.
    pub functions: Vec<(Import<'a>, u32)>,
    function_ids: Ids<'a>,
    function_names: FunctionImports<'a>,
    pub globals: Vec<Import<'a>>,
    global_ids: Ids<'a>,
    /// As in wasm-ld, the first reference names the import.
    global_names: HashMap<&'a str, u32>,
    /// The loader's bases and addresses, by module and name.
    loaded: HashMap<(&'a str, &'a str), u32>,
    pub tags: Vec<(Import<'a>, u32)>,
    tag_ids: Ids<'a>,
    tag_names: HashMap<&'a str, u32>,
    /// The number or address of each symbol.
    pub values: SymbolValues,
    /// The global with the address of each symbol that a loader gives one.
    pub addresses: BTreeMap<Ref, u32>,
    /// Functions that are imported with two types.
    pub mismatches: Vec<&'a str>,
}

impl<'a> Rows<'a> {
    pub fn new(values: SymbolValues) -> Self {
        Self {
            functions: Vec::new(),
            function_ids: HashMap::new(),
            function_names: FunctionImports::default(),
            globals: Vec::new(),
            global_ids: HashMap::new(),
            global_names: HashMap::new(),
            loaded: HashMap::new(),
            tags: Vec::new(),
            tag_ids: HashMap::new(),
            tag_names: HashMap::new(),
            values,
            addresses: BTreeMap::new(),
            mismatches: Vec::new(),
        }
    }

    /// Import a function that the linker needs itself.
    pub fn own_function(&mut self, name: &'a str, ty: u32) {
        let index = self.functions.len() as u32;
        self.function_ids.insert(("env", name, ty), index);
        self.function_names.insert(name, (index, ty), None);
        self.functions.push((Import { module: "env", name, ty: 0 }, ty));
    }

    /// Import a global that a loader sets for the whole module.
    pub fn base(&mut self, name: &'a str, ty: u32) {
        self.loaded.insert(("env", name), self.globals.len() as u32);
        self.globals.push(Import { module: "env", name, ty });
    }

    fn function_row(&mut self, symbols: &Symbols<'_, 'a>, r: Ref) -> u32 {
        let (import, ty) = symbols.function(r);
        let import = symbols.spelled(r, import);
        intern(&mut self.function_ids, &mut self.functions, (import.module, import.name, ty), || (import, ty))
    }

    fn function(&mut self, symbols: &Symbols<'_, 'a>, refs: &[Ref], position: usize) -> u32 {
        let r = refs[position];
        let name = symbols.get(r).name;
        let ty = symbols.function(r).1;
        if let Some((index, old)) = self.function_names.get(name, refs, position) {
            if old != ty {
                self.mismatches.push(name);
            }
            index
        } else {
            let index = self.function_row(symbols, r);
            self.function_names.insert(name, (index, ty), Some(position));
            index
        }
    }

    fn global(&mut self, symbols: &Symbols<'_, 'a>, refs: &[Ref], r: Ref) -> Result<u32> {
        let name = symbols.get(r).name;
        let (import, ty) = symbols.global(r)?;
        if let Some(&index) = self.global_names.get(name) {
            if self.globals[index as usize].ty != ty {
                return Err(import_mismatch(symbols.objects, "global import type", refs, r));
            }
            return Ok(index);
        }
        let import = Import { ty, ..symbols.spelled(r, import) };
        let index = intern(&mut self.global_ids, &mut self.globals, (import.module, import.name, ty), || import);
        self.global_names.insert(name, index);
        Ok(index)
    }

    fn tag(&mut self, symbols: &Symbols<'_, 'a>, refs: &[Ref], r: Ref) -> Result<u32> {
        let name = symbols.get(r).name;
        let (import, ty) = symbols.tag(r);
        if let Some(&index) = self.tag_names.get(name) {
            if self.tags[index as usize].1 != ty {
                return Err(import_mismatch(symbols.objects, "tag type", refs, r));
            }
            return Ok(index);
        }
        let import = symbols.spelled(r, import);
        let index = intern(&mut self.tag_ids, &mut self.tags, (import.module, import.name, ty), || (import, ty));
        self.tag_names.insert(name, index);
        Ok(index)
    }

    /// References that go to the import that another one has.
    pub fn aliases(&mut self) -> Aliases {
        std::mem::take(&mut self.function_names).finish()
    }

    /// Import the address of a symbol, and return the number of its global.
    pub fn address(&mut self, symbols: &Symbols<'_, 'a>, r: Ref) -> u32 {
        let import = symbols.address(r);
        let index = intern(&mut self.loaded, &mut self.globals, (import.module, import.name), || import);
        self.addresses.insert(r, index);
        index
    }

    /// Give a symbol its import or value. `position` is its place in `refs`.
    fn add(&mut self, what: Use, symbols: &Symbols<'_, 'a>, refs: &[Ref], position: usize) -> Result<()> {
        let r = refs[position];
        let value = match what {
            Use::Other => return Ok(()),
            Use::Value(value) => value,
            Use::Own | Use::Function => u64::from(self.function(symbols, refs, position)),
            Use::UnusedFunction => {
                self.function_row(symbols, r);
                return Ok(());
            }
            Use::Global => u64::from(self.global(symbols, refs, r)?),
            Use::Tag => u64::from(self.tag(symbols, refs, r)?),
            Use::Address => {
                self.address(symbols, r);
                0
            }
        };
        self.values.insert(r, value);
        Ok(())
    }

    /// Import what the undefined symbols among `refs` need. `decide` says what each becomes.
    pub fn add_undefined(
        &mut self,
        symbols: &Symbols<'_, 'a>,
        refs: &[Ref],
        mut decide: impl FnMut(Ref) -> Result<Use>,
    ) -> Result<()> {
        for position in 0..refs.len() {
            let r = refs[position];
            if symbols.get(r).undefined() {
                let what = decide(r)?;
                self.add(what, symbols, refs, position)?;
            }
        }
        Ok(())
    }

    /// As in wasm-ld, a shared library also imports its public weak globals and tags, for the loader to
    /// override. Returns whether there are such globals.
    pub fn weak_definitions(&mut self, symbols: &Symbols<'_, 'a>, refs: &[Ref]) -> Result<bool> {
        let before = self.globals.len();
        for &r in refs {
            let (o, s) = (&symbols.objects[r.0], symbols.get(r));
            if !matches!(s.kind, 2 | 4) || !preemptible(s) {
                continue;
            }
            let (name, index) = (output_name(symbols.opts, s.name), s.index as usize);
            let types = &symbols.type_maps[r.0];
            if s.kind == 2 {
                let ty = bald_wasm_value_types::remap_value(o.global_types[index - o.globals.len()], types)?;
                self.globals.push(Import { module: "env", name, ty });
            } else {
                let ty = types[o.tags[index - o.tag_imports.len()] as usize];
                self.tags.push((Import { module: "env", name, ty: 0 }, ty));
            }
        }
        Ok(self.globals.len() != before)
    }

    /// The same for functions, but for the names in `suppressed`. A side module exports its weak body, while calls
    /// use the loader's winner. wasm-ld does so even under -Bsymbolic.
    pub fn weak_calls(&mut self, symbols: &Symbols<'_, 'a>, refs: &[Ref], suppressed: &HashSet<String>) -> Result<()> {
        for &r in refs {
            let s = symbols.get(r);
            // A name whose first-seen signature variant lost is wasm-ld's stub,
            // which the loader never binds.
            if s.kind == 0 && preemptible(s) && (suppressed.is_empty() || !suppressed.contains(s.name)) {
                let ty = symbols.type_maps[r.0][function_type_index(symbols.objects, r)? as usize];
                self.functions.push((Import { module: "env", name: output_name(symbols.opts, s.name), ty: 0 }, ty));
            }
        }
        Ok(())
    }
}
