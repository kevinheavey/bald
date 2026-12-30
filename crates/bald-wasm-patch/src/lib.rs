#![forbid(unsafe_code)]
pub mod addresses;
pub mod stores;

use anyhow::{Context, Result, bail, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_compress::compress::locations::{Locations, View};
use bald_wasm_object::object::{Chunk, Reloc, RelocIndex, Symbol};
type Ref = (usize, usize);
#[cold]
fn undefined_tls(kind: u8) -> anyhow::Error {
    let width = if kind == 25 { "64" } else { "" };
    anyhow::anyhow!("relocation R_WASM_MEMORY_ADDR_TLS_SLEB{width} cannot be used against an undefined symbol")
}
#[cold]
fn import_by_address() -> anyhow::Error {
    anyhow::anyhow!("dynamic data import requires a GOT relocation; compile input with -fPIC")
}
#[cold]
fn fixed_address() -> anyhow::Error {
    anyhow::anyhow!("a symbol with a fixed address is at no fixed distance from data that a loader places")
}
/// Data fields whose function offsets must follow the finalized synthetic prefix.
pub type FunctionOffsets = Vec<(usize, usize, Reloc)>;
/// Slot zero still needs the loader's table base in a PIC initializer.
/// A null function address never does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FunctionAddress {
    Null,
    Slot(u64),
}

impl FunctionAddress {
    #[inline]
    fn direct(stub: bool, slot: impl FnOnce() -> Option<u64>) -> Result<Self> {
        if stub { Ok(Self::Null) } else { slot().map(Self::Slot).context("missing function table index") }
    }

    pub fn absolute(self) -> u64 {
        match self {
            Self::Null => 0,
            Self::Slot(slot) => slot,
        }
    }

    pub fn relative(self, base: u32) -> (Option<u32>, u64) {
        match self {
            Self::Null => (None, 0),
            Self::Slot(slot) => (Some(base), slot),
        }
    }
}

#[test]
fn direct_addresses_distinguish_zero_from_null() {
    let absent = FunctionAddress::direct(true, || panic!("unexpected lookup")).unwrap();
    assert_eq!(absent.relative(8), (None, 0));
    let ids = bald_wasm_values::values::TableIndices::new(&[8, 6], 0);
    let direct = |value| FunctionAddress::direct(false, || ids.get(value).copied());
    assert_eq!(direct(8).unwrap().relative(8), (Some(8), 0));
    assert_eq!(direct(6).unwrap().absolute(), 1);
    assert_eq!(direct(9).unwrap_err().to_string(), "missing function table index");
    assert_eq!(FunctionAddress::direct(false, || Some(u64::MAX)).unwrap().absolute(), u64::MAX);
}

/// Concrete image relocation state shared by section and code emitters.
/// Resolution and stub tests are direct methods, so the relocation path
/// makes no indirect calls.
pub struct Patcher<'ctx, 'a> {
    pub opts: &'ctx bald_wasm_options::Options,
    pub inputs: bald_wasm_object::numbering::FinalInputs<'ctx, 'a>,
    pub custom_offsets: &'ctx hashbrown::HashMap<(usize, usize), u32>,
    pub call_imports: &'ctx hashbrown::HashMap<(usize, usize), u32>,
    pub values: &'ctx bald_wasm_values::values::SymbolValues,
    pub dynamic_got: &'ctx std::collections::BTreeMap<(usize, usize), u32>,
    pub got: &'ctx std::collections::BTreeMap<(usize, usize), u32>,
    pub table_ids: &'ctx bald_wasm_values::values::TableIndices,
    pub custom_strings: &'ctx bald_wasm_strings::strings::CustomStrings,
    pub strings: &'ctx bald_wasm_strings::strings::Strings,
    pub address_limit: u64,
    pub tls_base: u64,
    /// Whether debug info locates TLS variables relative to __tls_base: as
    /// in wasm-ld, whenever the output has TLS data, except in PIC output
    /// without shared memory.
    pub tls_debug: bool,
    pub data_addrs: &'ctx bald_ragged_table::RaggedTable<Option<u64>>,
    pub function_ids: &'ctx bald_ragged_table::RaggedTable<Option<u32>>,
    pub defs: &'ctx bald_wasm_definitions::definitions::Definitions<'a>,
    pub resolution_cache: &'ctx bald_wasm_values::values::FrozenResolution,
    pub weak_start: u32,
    /// The end of the stubs of missing functions that have no table
    /// slot (see bald-wasm-image-layout).
    pub weak_end: u32,
    pub signature_stub_ids: &'ctx hashbrown::HashSet<u64>,
    /// Output indices of the linker's synthetic (or, for PIC, imported)
    /// globals, by name.
    pub synthetic_global_indices: &'ctx hashbrown::HashMap<String, u64>,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Tombstone {
    Addend,
    MinusOne,
    MinusTwo,
}
impl Tombstone {
    pub fn value(self, addend: u64) -> u64 {
        match self {
            Self::Addend => addend,
            Self::MinusOne => u64::MAX,
            Self::MinusTwo => u64::MAX - 1,
        }
    }
}
pub fn tombstone(name: &str) -> Tombstone {
    // Minus one would end a range or location list.
    if matches!(name, ".debug_ranges" | ".debug_loc") {
        Tombstone::MinusTwo
    } else if name.starts_with(".debug_") || name.starts_with("llvm.func_attr.") {
        Tombstone::MinusOne
    } else {
        Tombstone::Addend
    }
}
/// Whether a function's offset in this custom section is that of the file's
/// own copy, and not of a definition that replaced it.
pub fn describes_own_code(name: &str) -> bool {
    name.starts_with(".debug_")
}
/// A chunk selected from this link's inputs. Its relocation range and local
/// type indices are meaningful only within the same object.
///
/// ```compile_fail,E0624
/// use bald_wasm_patch::Patcher;
/// use bald_wasm_compress::compress::locations::Locations;
/// fn wrong(p: &Patcher<'_, '_>, offsets: &Locations) {
///     let _ = p.image_fields(0, &p.inputs.objects()[1].code[0], None, offsets, &mut [], None);
/// }
/// ```
pub struct PatchSource<'p, 'ctx, 'a> {
    patcher: &'p Patcher<'ctx, 'a>,
    owner: usize,
    chunk: &'ctx Chunk<'a>,
}
impl PatchSource<'_, '_, '_> {
    #[inline]
    pub fn chunk(&self) -> &Chunk<'_> {
        self.chunk
    }
    #[inline]
    pub fn type_map(&self) -> &[u32] {
        &self.patcher.inputs.rows()[self.owner]
    }
    #[inline]
    pub fn patch(&self, code_offsets: &Locations) -> Result<Vec<u8>> {
        let mut bytes = self.chunk.bytes.to_vec();
        self.in_place(code_offsets, &mut bytes)?;
        Ok(bytes)
    }
    /// The size of the contents.
    #[inline]
    pub fn size(&self) -> usize {
        self.chunk.bytes.len()
    }
    /// Write the patched contents over `bytes`, which has their size.
    #[inline]
    pub fn write(&self, code_offsets: &Locations, bytes: &mut [u8]) -> Result<()> {
        bytes.copy_from_slice(self.chunk.bytes);
        self.in_place(code_offsets, bytes)
    }
    #[inline]
    pub fn in_place(&self, code_offsets: &Locations, bytes: &mut [u8]) -> Result<()> {
        self.patcher.image_fields(self.owner, self.chunk, None, code_offsets, bytes, None)
    }
}
// Invariant in the fresh lifetime introduced by with_customs. It prevents
// mixing inputs from different scopes without a per-contribution pointer.
type Scope<'id> = std::marker::PhantomData<fn(&'id ()) -> &'id ()>;
#[derive(Clone, Copy)]
pub struct CustomSections<'id, 'p, 'a> {
    patcher: &'p Patcher<'p, 'a>,
    scope: Scope<'id>,
}
pub struct CustomSource<'id, 'p, 'a> {
    owner: usize,
    custom: &'p bald_wasm_object::object::Custom<'a>,
    scope: Scope<'id>,
}
impl<'p> CustomSource<'_, 'p, '_> {
    #[inline]
    pub fn name(&self) -> &'p str {
        &self.custom.name
    }
    #[inline]
    pub fn key(&self) -> (usize, usize) {
        (self.owner, self.custom.section)
    }
}
impl<'id, 'p, 'a> CustomSections<'id, 'p, 'a> {
    #[inline]
    pub fn contributions(self) -> impl Iterator<Item = CustomSource<'id, 'p, 'a>> {
        self.patcher
            .inputs
            .objects()
            .iter()
            .enumerate()
            .filter(move |(oi, _)| self.patcher.inputs.active()[*oi])
            .flat_map(move |(owner, obj)| {
                obj.custom.iter().map(move |custom| CustomSource { owner, custom, scope: self.scope })
            })
    }
    #[inline]
    pub fn patch(self, source: &CustomSource<'id, 'p, 'a>, offsets: &Locations) -> Result<Vec<u8>> {
        let (chunk, name) = (&source.custom.chunk, source.name());
        let mut bytes = chunk.bytes.to_vec();
        self.patcher.custom_fields(source.owner, chunk, name, offsets, &mut bytes)?;
        Ok(bytes)
    }
}
impl<'ctx, 'a> Patcher<'ctx, 'a> {
    #[inline]
    pub fn code(&self, owner: usize, ci: usize) -> PatchSource<'_, 'ctx, 'a> {
        PatchSource { patcher: self, owner, chunk: &self.inputs.objects()[owner].code[ci] }
    }
    #[inline]
    pub fn global(&self, owner: usize, gi: usize) -> PatchSource<'_, 'ctx, 'a> {
        PatchSource { patcher: self, owner, chunk: &self.inputs.objects()[owner].defined_globals[gi] }
    }
    /// Bind queued contributions to this patcher's object and type-map tables.
    /// Each queue entry stores just the ordinal and borrowed section.
    ///
    /// ```compile_fail,E0521
    /// use bald_wasm_patch::Patcher;
    /// use bald_wasm_compress::compress::locations::Locations;
    /// fn mix(a: &Patcher<'_, '_>, b: &Patcher<'_, '_>, offsets: &Locations) {
    ///     a.with_customs(|first| {
    ///         let entry = first.contributions().next().unwrap();
    ///         b.with_customs(|second| { let _ = second.patch(&entry, offsets); });
    ///     });
    /// }
    /// ```
    #[inline]
    pub fn with_customs<'p, R>(&'p self, f: impl for<'id> FnOnce(CustomSections<'id, 'p, 'a>) -> R) -> R {
        f(CustomSections { patcher: self, scope: std::marker::PhantomData })
    }
    pub fn resolve(&self, r: Ref) -> Ref {
        self.resolution_cache.resolve(r, || bald_wasm_resolution::link::resolve(self.inputs.objects(), self.defs, r))
    }
    /// The definition a function-offset field of `own`'s object names. In
    /// a custom section (debug information) that is the object's own code,
    /// not a definition that replaced it (a strong one, a `--wrap` wrapper),
    /// and `None` where a signature-mismatch stub took its body's place.
    pub fn offset_target(&self, own: Ref, custom: bool) -> Option<Ref> {
        let object = &self.inputs.objects()[own.0];
        let symbol = &object.symbols[own.1];
        if !custom || symbol.undefined() {
            return Some(self.resolve(own));
        }
        let stubbed = (symbol.index.checked_sub(object.imports.len() as u32))
            .and_then(|ci| self.function_ids[own.0].get(ci as usize).copied().flatten())
            .is_some_and(|id| self.signature_stub_ids.contains(&u64::from(id)));
        (!stubbed).then_some(own)
    }
    pub fn function_value(&self, r: Ref) -> Option<u64> {
        self.call_imports.get(&r).map(|&i| u64::from(i)).or_else(|| self.values.get(&r).copied())
    }
    #[inline]
    pub fn direct_function(&self, value: u64) -> Result<FunctionAddress> {
        FunctionAddress::direct(self.is_stub(value), || self.table_ids.get(value).copied())
    }
    pub fn is_stub(&self, value: u64) -> bool {
        (u64::from(self.weak_start)..u64::from(self.weak_end)).contains(&value)
            || self.signature_stub_ids.contains(&value)
    }
    /// Fill in the fields of a function body, a data segment or a global.
    fn image_fields(
        &self,
        oi: usize,
        c: &Chunk<'_>,
        data_index: Option<usize>,
        code_offsets: &Locations,
        bytes: &mut [u8],
        mut offsets: Option<&mut FunctionOffsets>,
    ) -> Result<()> {
        for r in self.inputs.objects()[oi].relocs(c) {
            let value = if matches!(r.kind, 8 | 9 | 22) {
                let (value, moves) = self.offset(oi, &r, code_offsets)?;
                if moves
                    && let Some(offsets) = offsets.as_deref_mut()
                    && let Some(di) = data_index
                {
                    offsets.push((oi, di, r.clone()));
                }
                value
            } else {
                self.value(oi, &r, data_index)?
            };
            r.store(&mut bytes[r.offset..r.offset + r.width()], value)?;
        }
        Ok(())
    }
    /// The offset in the code section or a custom section that a field of the
    /// image holds, and whether it moves with the functions before it.
    #[cold]
    fn offset(&self, oi: usize, r: &Reloc, code: &Locations) -> Result<(u64, bool)> {
        if r.kind == 9 {
            return Ok((self.section_offset(oi, r).context("relocation to missing custom section")?, false));
        }
        let target = self.resolve((oi, r.index()));
        let object = &self.inputs.objects()[target.0];
        let location = (object.symbols[target.1].index.checked_sub(object.imports.len() as u32))
            .and_then(|ci| code.get((target.0, ci as usize)));
        if self.dynamic_got.contains_key(&target) {
            return Err(import_by_address());
        }
        Ok(match location {
            Some(location) => (location.relocation_address(r.addend)?, true),
            None => (r.addend as u64, false),
        })
    }
    /// The number that a field of code, data (`data_index`) or a global holds.
    /// It is zero where the loader or `__wasm_apply_data_relocs` stores an address.
    #[inline]
    fn value(&self, oi: usize, r: &Reloc, data_index: Option<usize>) -> Result<u64> {
        let index = match r.target() {
            RelocIndex::Type(index) => return Ok(u64::from(self.inputs.rows()[oi][index.0 as usize])),
            RelocIndex::Symbol(index) => index.0 as usize,
        };
        let target = self.resolve((oi, index));
        // A function index in code or data is that of the import which calls
        // go through, if there is one. No address or slot is involved.
        if matches!(r.kind, 0 | 26) {
            return self.function_value(target).context("missing relocation value");
        }
        let symbol = &self.inputs.objects()[target.0].symbols[target.1];
        let (function, undefined, tls) = (symbol.kind == 0, symbol.undefined(), symbol.flags & 0x100 != 0);
        if self.loaded(r.kind, target, undefined, tls, data_index)? {
            return Ok(0);
        }
        let nowhere = matches!(r.kind, 21 | 25) && undefined;
        if nowhere {
            return Err(undefined_tls(r.kind));
        }
        // A weak undefined function that nothing calls has no stub
        // (see bald-wasm-imports); as in wasm-ld, its address is null.
        let Some(value) = self.number(r.kind, target) else {
            ensure!(matches!(r.kind, 1 | 2 | 18 | 19) && function && undefined, "missing relocation value");
            return Ok(0);
        };
        if !self.reachable(r.kind, target, undefined) {
            return Err(import_by_address());
        }
        self.adjusted(oi, r, target, value, data_index, false)
    }
    /// Whether a field for an absolute address has zero because the loader or
    /// `__wasm_apply_data_relocs` stores the address there.
    #[inline]
    fn loaded(&self, kind: u8, target: Ref, undefined: bool, tls: bool, data_index: Option<usize>) -> Result<bool> {
        if !matches!(kind, 2 | 5 | 16 | 19) {
            return Ok(false);
        }
        let imported = self.dynamic_got.contains_key(&target);
        if !self.opts.pic() {
            // As in wasm-ld, non-PIC data takes an imported data or function
            // address at load time, from __wasm_apply_data_relocs.
            return Ok(imported && data_index.is_some());
        }
        ensure!(data_index.is_some(), "absolute dynamic relocation outside data; compile with -fPIC");
        // As in wasm-ld, the word holds the address relative to the module's
        // bases first, or 0 for an imported symbol or a function reached
        // through its GOT entry. A data symbol defined here keeps its own,
        // also if it is reached through its GOT entry.
        if undefined || tls || (imported && matches!(kind, 2 | 19)) {
            return Ok(true);
        }
        if matches!(kind, 5 | 16) {
            return Ok(false);
        }
        let function = self.values.get(&target).copied().context("missing relocation value")?;
        Ok(self.table_ids.get(function).is_none() || self.is_stub(function))
    }
    /// The output number of a symbol. A collected function or data symbol has
    /// none, and a function imported only by address just its GOT entry.
    #[inline]
    fn number(&self, kind: u8, target: Ref) -> Option<u64> {
        if let Some(&value) = self.values.get(&target) {
            return Some(value);
        }
        if matches!(kind, 7 | 13) { self.got.get(&target).map(|&index| u64::from(index)) } else { None }
    }
    /// Whether this type can refer to a symbol that may be an import by address.
    #[inline]
    fn reachable(&self, kind: u8, target: Ref, undefined: bool) -> bool {
        matches!(kind, 7 | 13 | 20)
            || (!undefined && bald_wasm_reloc_field::module_relative(kind))
            || (!undefined && matches!(kind, 5 | 16) && self.opts.pic())
            || !self.dynamic_got.contains_key(&target)
    }
    /// What a SECTION_OFFSET field holds, unless its section is not in the output.
    #[cold]
    fn section_offset(&self, oi: usize, r: &Reloc) -> Option<u64> {
        let section = self.inputs.objects()[oi].symbols[r.index()].index as usize;
        let start = u64::from(*self.custom_offsets.get(&(oi, section))?);
        let merged = u64::try_from(r.addend).ok().and_then(|at| self.custom_strings.address((oi, section), at));
        Some(merged.unwrap_or_else(|| start.wrapping_add(r.addend as u64)))
    }
    /// What a field holds for a symbol with an output value: the GOT entry,
    /// table slot or address that its relocation type asks for.
    #[inline(always)]
    fn adjusted(
        &self,
        oi: usize,
        r: &Reloc,
        target: Ref,
        value: u64,
        data_index: Option<usize>,
        debug: bool,
    ) -> Result<u64> {
        match r.kind {
            7 | 13 => Ok(self.got.get(&target).map_or(value, |&index| u64::from(index))),
            1 | 2 | 12 | 18 | 19 | 24 => self.slot(r.kind, value, debug),
            3..=5 | 11 | 14..=17 | 21 | 23 | 25 | 27 => self.address(oi, r, target, value, data_index, debug),
            _ => Ok(value),
        }
    }
    #[inline]
    fn slot(&self, kind: u8, value: u64, debug: bool) -> Result<u64> {
        // wasm-ld 18 assigns table slots only from code and data
        // relocations and writes 0 for a function without one.
        // Code adds __table_base to a relative index, so a null
        // address is minus that base. wasm-ld writes 0, which then
        // names the first function in the table.
        let slot = if self.is_stub(value) {
            0
        } else {
            match self.table_ids.get(value) {
                Some(&index) => index,
                None if debug => 0,
                None => bail!("missing function table index"),
            }
        };
        Ok(bald_wasm_reloc_field::slot(kind, slot, self.opts.module.table_base))
    }
    /// The address of a merged string is that of its copy. The addend moves
    /// from there, as in wasm-ld: it may reach past the string's end (a loop
    /// bound) into whatever the input put next.
    #[inline]
    fn address(
        &self,
        oi: usize,
        r: &Reloc,
        target: Ref,
        value: u64,
        data_index: Option<usize>,
        debug: bool,
    ) -> Result<u64> {
        let (missing, placed, tls) = self.storage(target);
        if missing {
            return Ok(value);
        }
        let outside = matches!(r.kind, 21 | 25) && placed && !tls && !debug && self.opts.multithreaded();
        if outside {
            return Err(self.outside_tls(oi, r, target));
        }
        // Nothing moves a fixed address with the module.
        let apart = !placed
            && !debug
            && self.opts.pic()
            && bald_wasm_reloc_field::module_relative(r.kind)
            && self.fixed(target);
        if apart {
            return Err(fixed_address());
        }
        // The range applies to the distance and not to the address.
        let number = i128::from(value) + i128::from(r.addend) - self.base(oi, r, data_index, tls && !debug)?;
        bald_wasm_reloc_field::address(r.kind, number, self.address_limit).context("memory relocation overflow")
    }
    /// Whether a symbol is undefined data, whether it is a variable, or part
    /// of one, in a data segment of its file, and whether each thread has its own.
    #[inline]
    fn storage(&self, target: Ref) -> (bool, bool, bool) {
        let object = &self.inputs.objects()[target.0];
        let symbol = &object.symbols[target.1];
        if symbol.kind != 1 || symbol.undefined() {
            return (symbol.kind == 1, false, false);
        }
        if symbol.common() || symbol.absolute() {
            return (false, false, false);
        }
        (false, true, object.data[symbol.index as usize].tls)
    }
    /// Whether a symbol is a number, and so at the same address wherever the module is.
    #[inline]
    fn fixed(&self, target: Ref) -> bool {
        let symbol = &self.inputs.objects()[target.0].symbols[target.1];
        symbol.kind == 1 && symbol.absolute()
    }
    /// What the address in a field counts from.
    #[inline]
    fn base(&self, oi: usize, r: &Reloc, data_index: Option<usize>, tls: bool) -> Result<i128> {
        if matches!(r.kind, 21 | 25) {
            return Ok(i128::from(self.tls_base));
        }
        let block = if tls && self.opts.shared_memory() { i128::from(self.tls_base) } else { 0 };
        if matches!(r.kind, 23 | 27) {
            return Ok(block + i128::from(self.place(oi, data_index, r.offset)?));
        }
        Ok(block)
    }
    /// The address of a field in data.
    fn place(&self, oi: usize, data_index: Option<usize>, offset: usize) -> Result<u64> {
        let di = data_index.context("local-relative memory relocation outside data")?;
        let start = self.data_addrs[oi][di].context("missing data address")?;
        start.checked_add(offset as u64).context("data address overflow")
    }
    #[cold]
    #[inline(never)]
    fn outside_tls(&self, oi: usize, r: &Reloc, target: Ref) -> anyhow::Error {
        let objects = self.inputs.objects();
        let symbol = &objects[target.0].symbols[target.1];
        anyhow::anyhow!(
            "{}: relocation R_WASM_MEMORY_ADDR_TLS_SLEB{} cannot be used against `{}` in non-TLS section: {}",
            member(&objects[oi].name),
            if r.kind == 25 { "64" } else { "" },
            symbol.name,
            bald_wasm_segments::segments::name(
                objects[target.0].data_names[symbol.index as usize],
                false,
                self.opts.module.merge_data_segments
            )
        )
    }
    /// Fill in the fields of a custom section, which may name functions and data
    /// that are not in the output.
    fn custom_fields(
        &self,
        oi: usize,
        c: &Chunk<'_>,
        name: &str,
        code_offsets: &Locations,
        bytes: &mut [u8],
    ) -> Result<()> {
        if describes_own_code(name) {
            self.debug_fields(oi, c, name, code_offsets, bytes)
        } else {
            self.mentions(oi, c, tombstone(name), code_offsets, bytes)
        }
    }
    /// Fill in the fields of a custom section that is no debug information.
    fn mentions(
        &self,
        oi: usize,
        c: &Chunk<'_>,
        tombstone: Tombstone,
        code_offsets: &Locations,
        bytes: &mut [u8],
    ) -> Result<()> {
        for r in self.inputs.objects()[oi].relocs(c) {
            let value = self.mention(oi, &r, tombstone, code_offsets)?;
            r.store(&mut bytes[r.offset..r.offset + r.width()], value)?;
        }
        Ok(())
    }
    fn mention(&self, oi: usize, r: &Reloc, tombstone: Tombstone, code_offsets: &Locations) -> Result<u64> {
        let index = match r.target() {
            RelocIndex::Type(index) => return Ok(u64::from(self.inputs.rows()[oi][index.0 as usize])),
            RelocIndex::Symbol(index) => index.0 as usize,
        };
        let target = self.resolve((oi, index));
        let value = match r.kind {
            8 | 22 => match self.body(target, code_offsets) {
                Some(body) => Some(body.relocation_address(r.addend)?),
                None => None,
            },
            9 => self.section_offset(oi, r),
            _ => self.mentioned(oi, r, target)?,
        };
        // Like wasm-ld, custom-section relocations against dead symbols get
        // the section's tombstone, or their addend when it has none.
        Ok(value.unwrap_or_else(|| tombstone.value(r.addend as u64)))
    }
    /// Where the body of a function is, if the output has it.
    #[inline]
    fn body<'l>(&self, target: Ref, code_offsets: &'l Locations) -> Option<View<'l>> {
        let object = &self.inputs.objects()[target.0];
        let ci = object.symbols[target.1].index.checked_sub(object.imports.len() as u32)?;
        code_offsets.get((target.0, ci as usize))
    }
    /// What a field of a custom section holds for a symbol, unless it is not in the
    /// output. This is not about offsets in the code or in another section.
    #[inline]
    fn mentioned(&self, oi: usize, r: &Reloc, target: Ref) -> Result<Option<u64>> {
        let symbol = &self.inputs.objects()[target.0].symbols[target.1];
        if matches!(r.kind, 21 | 25) && symbol.undefined() {
            return Err(undefined_tls(r.kind));
        }
        // As in wasm-ld, a symbol is live in a custom section when its
        // function or segment is emitted, though nothing references it.
        let value = match self.values.get(&target) {
            Some(&value) => value,
            None => match self.emitted_value(target) {
                Some(value) => value,
                None => return Ok(self.named_global(symbol)),
            },
        };
        let value = self.adjusted(oi, r, target, value, None, true)?;
        // A thread-local variable is located from the start of its block
        // (wasm-ld's getVA).
        let from_block = self.tls_debug
            && matches!(r.kind, 3..=5 | 14..=16)
            && symbol.kind == 1
            && symbol.flags & 0x100 != 0
            && !symbol.undefined();
        Ok(Some(if from_block { value.wrapping_sub(self.tls_base) } else { value }))
    }
    /// A debug-only reference to one of the linker's globals (a frame base)
    /// is not live, but names the global when the output has it for other
    /// reasons. As in current wasm-ld, an absent one (an unused
    /// `__stack_pointer`, or `__tls_base` without shared memory) gets the
    /// tombstone.
    #[cold]
    fn named_global(&self, symbol: &Symbol<'_>) -> Option<u64> {
        let named = symbol.kind == 2
            && symbol.undefined()
            && matches!(symbol.name, "__stack_pointer" | "__memory_base" | "__table_base" | "__tls_base");
        if named { self.synthetic_global_indices.get(symbol.name).copied() } else { None }
    }
    /// Fill in the fields of debug information, which describes the file's own
    /// code, also where another definition replaced it.
    fn debug_fields(
        &self,
        oi: usize,
        c: &Chunk<'_>,
        name: &str,
        code_offsets: &Locations,
        bytes: &mut [u8],
    ) -> Result<()> {
        let tombstone = tombstone(name);
        // A function's length follows its address.
        let lengths = bald_wasm_incr_fingerprint::debug_lengths(name);
        let opts = self.opts;
        let objects = self.inputs.objects();
        // Debug ranges of whole functions cover the room in their bodies.
        // Emitted relocations keep the input's ends, and so their fields do.
        // Scans every body, so only for a section that names a function.
        let slots = std::cell::LazyCell::new(|| {
            let laid_out = !opts.relocatable() && !opts.emit_relocs && !opts.sections.compressed();
            laid_out && bald_wasm_incr_fingerprint::padded(&objects[oi], opts.incremental)
        });
        for r in objects[oi].relocs(c) {
            if !matches!(r.kind, 8 | 22) {
                let value = self.mention(oi, &r, tombstone, code_offsets)?;
                r.store(&mut bytes[r.offset..r.offset + r.width()], value)?;
                continue;
            }
            let mut addend = r.addend;
            let body = self.offset_target((oi, r.index()), true).and_then(|target| {
                let body = self.body(target, code_offsets)?;
                if target.0 == oi && *slots {
                    let object = &objects[oi];
                    let ci = object.symbols[target.1].index as usize - object.imports.len();
                    let len = object.code[ci].bytes.len();
                    let span = bald_wasm_incr_fingerprint::slot(len as u64);
                    addend = bald_wasm_incr_fingerprint::debug_offset(addend, len, span);
                    let at = r.offset + r.width();
                    if lengths
                        && addend == 0
                        && let Some(length) = bald_wasm_incr_fingerprint::debug_length(bytes, at, len, span)
                    {
                        bytes[at..at + 4].copy_from_slice(&length);
                    }
                }
                Some(body)
            });
            let value = match body {
                Some(body) => body.relocation_address(addend)?,
                None => tombstone.value(r.addend as u64),
            };
            r.store(&mut bytes[r.offset..r.offset + r.width()], value)?;
        }
        Ok(())
    }
    /// The address or function index of a defined symbol without an output
    /// value whose function or segment is emitted anyway.
    #[cold]
    #[inline(never)]
    fn emitted_value(&self, (oi, si): (usize, usize)) -> Option<u64> {
        let object = &self.inputs.objects()[oi];
        let symbol = &object.symbols[si];
        if symbol.undefined() || symbol.common() || symbol.absolute() || object.discarded(symbol) {
            return None;
        }
        let index = symbol.index as usize;
        match symbol.kind {
            0 => self.function_ids[oi][index.checked_sub(object.imports.len())?].map(u64::from),
            1 => {
                if object.data_strings[index]
                    && let Some(address) = self.strings.symbol_address(oi, symbol)
                {
                    return Some(address);
                }
                self.data_addrs[oi][index]?.checked_add(symbol.offset)
            }
            _ => None,
        }
    }
    /// Capture only function-offset data relocations during the existing walk.
    pub fn patch_data(
        &self,
        oi: usize,
        di: usize,
        code_offsets: &Locations,
        offsets: &mut FunctionOffsets,
    ) -> Result<Vec<u8>> {
        let chunk = &self.inputs.objects()[oi].data[di];
        let mut bytes = chunk.bytes.to_vec();
        self.image_fields(oi, chunk, Some(di), code_offsets, &mut bytes, Some(offsets))?;
        Ok(bytes)
    }
}

#[test]
fn custom_source_keeps_the_size_of_the_original_queue_entry() {
    assert_eq!(size_of::<CustomSource<'_, '_, '_>>(), size_of::<(usize, &bald_wasm_object::object::Custom<'_>)>());
}

#[test]
fn custom_fallback_distinguishes_addends_and_list_terminators() {
    for (name, want) in
        [(".debug_ranges", u64::MAX - 1), (".debug_loc", u64::MAX - 1), (".debug_info", u64::MAX), ("custom", 7)]
    {
        assert_eq!(tombstone(name).value(7), want);
    }
}
