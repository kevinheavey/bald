#![forbid(unsafe_code)]

use anyhow::{Context, Result, bail, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_compress::compress::locations::Locations;
use bald_wasm_object::object::{Chunk, RelocIndex};
use bald_wasm_reloc_field::RelocEncoding;
type Ref = (usize, usize);
/// Data fields whose function offsets must follow the finalized synthetic prefix.
pub type FunctionOffsets = Vec<(usize, usize, bald_wasm_object::object::Reloc)>;
struct Destination<'a> {
    bytes: &'a mut [u8],
    offsets: Option<&'a mut FunctionOffsets>,
    /// Whether a function's length follows its address in the bytes
    /// (`bald_wasm_incr_fingerprint::debug_lengths`).
    lengths: bool,
}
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
fn direct_addresses_preserve_the_symbol_and_distinguish_zero_from_null() {
    let absent = FunctionAddress::direct(true, || panic!("unexpected lookup")).unwrap();
    assert_eq!(absent.relative(8), (None, 0));
    let ids = bald_wasm_values::values::TableIndices::new(&[8], 7)
        .with_symbols([((1, 1), 0), ((1, 2), 1)].into_iter().collect());
    let direct = |r, value| FunctionAddress::direct(false, || ids.for_symbol(Some(r), value).copied());
    assert_eq!(direct((1, 1), 8).unwrap().relative(8), (Some(8), 0));
    assert_eq!(direct((1, 2), 8).unwrap().absolute(), 1);
    assert_eq!(direct((1, 3), 8).unwrap().absolute(), 7);
    assert_eq!(direct((1, 3), 9).unwrap_err().to_string(), "missing function table index");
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
/// A chunk selected from this link's inputs. Its relocation range and local
/// type indices are meaningful only within the same object.
///
/// ```compile_fail,E0624
/// use bald_wasm_patch::Patcher;
/// use bald_wasm_compress::compress::locations::Locations;
/// fn wrong(p: &Patcher<'_, '_>, offsets: &Locations) {
///     let _ = p.in_place(0, &p.inputs.objects()[1].code[0], None, offsets, &mut [], false);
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
    #[inline]
    pub fn in_place(&self, code_offsets: &Locations, bytes: &mut [u8]) -> Result<()> {
        self.patcher.in_place(self.owner, self.chunk, None, code_offsets, bytes, false)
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
        let lengths = bald_wasm_incr_fingerprint::debug_lengths(name);
        self.patcher.in_place(source.owner, chunk, Some(tombstone(name)), offsets, &mut bytes, lengths)?;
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
    pub fn direct_function(&self, symbol: Ref, value: u64) -> Result<FunctionAddress> {
        FunctionAddress::direct(self.is_stub(value), || self.table_ids.for_symbol(Some(symbol), value).copied())
    }
    pub fn is_stub(&self, value: u64) -> bool {
        (u64::from(self.weak_start)..u64::from(self.weak_end)).contains(&value)
            || self.signature_stub_ids.contains(&value)
    }
    fn in_place(
        &self,
        oi: usize,
        c: &Chunk<'_>,
        tombstone: Option<Tombstone>,
        code_offsets: &Locations,
        bytes: &mut [u8],
        lengths: bool,
    ) -> Result<()> {
        // Applied directly: proving and replaying a retained chunk cost twice
        // the relocation it skips.
        self.apply(oi, c, None, tombstone, code_offsets, Destination { bytes, offsets: None, lengths })
    }
    fn apply(
        &self,
        oi: usize,
        c: &Chunk<'_>,
        data_index: Option<usize>,
        tombstone: Option<Tombstone>,
        code_offsets: &Locations,
        destination: Destination<'_>,
    ) -> Result<()> {
        let Destination { bytes, mut offsets, lengths } = destination;
        let debug = tombstone.is_some();
        let opts = self.opts;
        let objects = self.inputs.objects();
        // Debug ranges of whole functions cover the room in their bodies.
        // Emitted relocations keep the input's ends, and so their fields do.
        // Scans every body, so only for a section that names a function.
        let slots = std::cell::LazyCell::new(|| {
            let laid_out = !opts.relocatable() && !opts.emit_relocs && !opts.sections.compressed();
            debug && laid_out && bald_wasm_incr_fingerprint::padded(&objects[oi], opts.incremental)
        });
        // An object-local projection. A symbol-only chunk need not touch the type map.
        let map_type = |index: bald_wasm_object::object::TypeIndex| u64::from(self.inputs.rows()[oi][index.0 as usize]);
        let custom_offsets = self.custom_offsets;
        let values = self.values;
        let dynamic_got = self.dynamic_got;
        let got = self.got;
        let table_ids = self.table_ids;
        let custom_strings = self.custom_strings;
        let strings = self.strings;
        let address_limit = self.address_limit;
        let tls_base = self.tls_base;
        let data_addrs = self.data_addrs;
        let resolve = |r| self.resolve(r);
        let is_stub = |value| self.is_stub(value);
        for r in objects[oi].relocs(c) {
            // A direct function index has no data address, TLS, or table-slot
            // adjustment. Parsing already checked its kind and field bounds.
            if r.kind == 0
                && !debug
                && let Some(value) = self.function_value(resolve((oi, r.index())))
            {
                let field = &mut bytes[r.offset..r.offset + r.width()];
                r.store(field, value)?;
                continue;
            }
            // A data symbol defined here but reached through its GOT entry.
            let mut preemptible_data = false;
            if opts.pic() && !debug && matches!(r.kind, 2 | 5 | 16 | 19) {
                ensure!(data_index.is_some(), "absolute dynamic relocation outside data; compile with -fPIC");
                // __wasm_apply_data_relocs stores the address. As in wasm-ld,
                // the word holds it relative to the module's bases first, or
                // 0 for an imported symbol or a function reached through
                // its GOT entry. A data symbol defined here keeps its own.
                let target = resolve((oi, r.index()));
                let symbol = &objects[target.0].symbols[target.1];
                preemptible_data = matches!(r.kind, 5 | 16) && !symbol.undefined() && dynamic_got.contains_key(&target);
                if (dynamic_got.contains_key(&target) && !preemptible_data)
                    || symbol.undefined()
                    || symbol.flags & 0x100 != 0
                    || (matches!(r.kind, 2 | 19)
                        && (table_ids.for_symbol(Some(target), values[&target]).is_none() || is_stub(values[&target])))
                {
                    bytes[r.offset..r.offset + r.width()].fill(0);
                    continue;
                }
            }
            let mut dropped = false;
            let (target, value) = match r.target() {
                RelocIndex::Type(index) => (None, Some(map_type(index))),
                RelocIndex::Symbol(index) => {
                    let own = (oi, index.0 as usize);
                    let target = match matches!(r.kind, 8 | 22) {
                        // Debug sections describe their own copy; other sections
                        // follow resolution, as in wasm-ld.
                        true => self
                            .offset_target(own, tombstone.is_some_and(|t| t != Tombstone::Addend))
                            .unwrap_or_else(|| {
                                dropped = true;
                                own
                            }),
                        false => resolve(own),
                    };
                    ensure!(
                        !matches!(r.kind, 21 | 25) || !objects[target.0].symbols[target.1].undefined(),
                        "relocation R_WASM_MEMORY_ADDR_TLS_SLEB{} cannot be used against an undefined symbol",
                        if r.kind == 25 { "64" } else { "" }
                    );
                    // As in wasm-ld, non-PIC data takes an imported data or function
                    // address at load time, from __wasm_apply_data_relocs.
                    if !dynamic_got.is_empty()
                        && !debug
                        && !preemptible_data
                        && data_index.is_some()
                        && matches!(r.kind, 2 | 5 | 16 | 19)
                        && dynamic_got.contains_key(&target)
                    {
                        bytes[r.offset..r.offset + r.width()].fill(0);
                        continue;
                    }
                    // `None` marks a symbol without an output value: a collected
                    // function or data symbol, or (for offsets) an imported function.
                    let value = if matches!(r.kind, 8 | 22) {
                        let obj = &objects[target.0];
                        let ci = obj.symbols[target.1].index.checked_sub(obj.imports.len() as u32);
                        let mut addend = r.addend;
                        let location = ci.filter(|_| !dropped).and_then(|ci| code_offsets.get((target.0, ci as usize)));
                        if let Some(ci) = ci.filter(|_| location.is_some() && target.0 == oi && *slots) {
                            let len = obj.code[ci as usize].bytes.len();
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
                        let value = location.map(|location| location.relocation_address(addend)).transpose()?;
                        if value.is_some()
                            && let Some(offsets) = offsets.as_mut()
                            && let Some(di) = data_index
                        {
                            offsets.push((oi, di, r.clone()));
                        }
                        value
                    } else if r.kind == 0
                        && let Some(&index) = self.call_imports.get(&target)
                    {
                        Some(u64::from(index))
                    } else if r.kind == 9 {
                        let offset = custom_offsets.get(&(oi, objects[oi].symbols[r.index()].index as usize));
                        ensure!(debug || offset.is_some(), "relocation to missing custom section");
                        offset.map(|&offset| u64::from(offset))
                    } else {
                        values.get(&target).copied()
                    };
                    (Some(target), value)
                }
            };
            let field = &mut bytes[r.offset..r.offset + r.width()];
            // As in wasm-ld, a symbol is live in a custom section when its
            // function or segment is emitted, though nothing references it.
            let value = match (value, target) {
                (None, Some(target)) if debug && !dropped => self.emitted_value(target),
                _ => value,
            };
            let mut value = match (value, tombstone) {
                (Some(value), _) => value,
                // Like wasm-ld, custom-section relocations against dead
                // symbols get the section's tombstone, or their addend when
                // it has none. A debug-only reference to one of the linker's
                // globals (a frame base) is not live, but names the global
                // when the output has it for other reasons; as in current
                // wasm-ld, an absent one (an unused __stack_pointer, or
                // __tls_base without shared memory) gets the tombstone.
                (None, Some(tombstone)) => {
                    let index = target
                        .map(|t| &objects[t.0].symbols[t.1])
                        .filter(|symbol| {
                            symbol.kind == 2
                                && symbol.undefined()
                                && matches!(
                                    symbol.name,
                                    "__stack_pointer" | "__memory_base" | "__table_base" | "__tls_base"
                                )
                        })
                        .and_then(|symbol| self.synthetic_global_indices.get(symbol.name));
                    let value = match index {
                        Some(&index) => index,
                        None => tombstone.value(r.addend as u64),
                    };
                    r.store(field, value)?;
                    continue;
                }
                (None, None) if matches!(r.kind, 8 | 22) => r.addend as u64,
                // A function imported only by address has just its GOT entry.
                (None, None)
                    if matches!(r.kind, 7 | 13)
                        && let Some(&index) = target.and_then(|t| got.get(&t)) =>
                {
                    u64::from(index)
                }
                // A weak undefined function that nothing calls has no stub
                // (see bald-wasm-imports); as in wasm-ld, its address is null.
                (None, None)
                    if matches!(r.kind, 1 | 2 | 18 | 19)
                        && target.is_some_and(|t| {
                            let symbol = &objects[t.0].symbols[t.1];
                            symbol.kind == 0 && symbol.undefined()
                        }) =>
                {
                    r.write_value(field, 0)?;
                    continue;
                }
                (None, None) => bail!("missing relocation value"),
            };
            ensure!(
                debug
                    || preemptible_data
                    || !target.is_some_and(|r| dynamic_got.contains_key(&r))
                    || matches!(r.kind, 0 | 7 | 13 | 20)
                    || (bald_wasm_reloc_field::module_relative(r.kind)
                        && target.is_some_and(|r| !objects[r.0].symbols[r.1].undefined())),
                "dynamic data import requires a GOT relocation; compile input with -fPIC"
            );
            if matches!(r.kind, 7 | 13) && target.is_some_and(|r| got.contains_key(&r)) {
                value = u64::from(got[&target.unwrap()]);
            }
            if matches!(r.kind, 1 | 2 | 12 | 18 | 19 | 24) {
                // wasm-ld 18 assigns table slots only from code and data
                // relocations and writes 0 for a function without one.
                // Code adds __table_base to a relative index, so a null
                // address is minus that base. wasm-ld writes 0, which then
                // names the first function in the table.
                let slot = match table_ids.for_symbol(target, value) {
                    Some(&index) if !is_stub(value) => index,
                    None if !debug && !is_stub(value) => bail!("missing function table index"),
                    _ => 0,
                };
                value = bald_wasm_reloc_field::slot(r.kind, slot, opts.module.table_base);
            }
            if matches!(r.kind, 21 | 25)
                && !debug
                && opts.multithreaded()
                && let Some(t) = target
                && let symbol = &objects[t.0].symbols[t.1]
                && symbol.kind == 1
                && !symbol.undefined()
                && !symbol.absolute()
                && !symbol.common()
                && !objects[t.0].data[symbol.index as usize].tls
            {
                bail!(
                    "{}: relocation R_WASM_MEMORY_ADDR_TLS_SLEB{} cannot be used against `{}` in non-TLS section: {}",
                    member(&objects[oi].name),
                    if r.kind == 25 { "64" } else { "" },
                    symbol.name,
                    bald_wasm_segments::segments::name(
                        objects[t.0].data_names[symbol.index as usize],
                        false,
                        opts.module.merge_data_segments
                    )
                );
            }
            if matches!(r.kind, 3..=5 | 9 | 11 | 14..=17 | 21 | 23 | 25 | 27)
                && !target.is_some_and(|target| {
                    let symbol = &objects[target.0].symbols[target.1];
                    symbol.kind == 1 && symbol.undefined()
                })
            {
                let merged = if r.kind == 9 {
                    u64::try_from(r.addend).ok().and_then(|offset| {
                        custom_strings.address((oi, objects[oi].symbols[r.index()].index as usize), offset)
                    })
                } else {
                    target.and_then(|target| {
                        let symbol = &objects[target.0].symbols[target.1];
                        if symbol.kind != 1
                            || symbol.undefined()
                            || symbol.common()
                            || symbol.absolute()
                            || !objects[target.0].data_strings[symbol.index as usize]
                        {
                            return None;
                        }
                        // The addend moves from the symbol's merged address,
                        // as in wasm-ld: it may reach past the string's end
                        // (a loop bound) into whatever the input put next.
                        let address = strings.symbol_address(target.0, symbol)?;
                        u64::try_from(i128::from(address) + i128::from(r.addend)).ok()
                    })
                };
                let n = merged.map_or(i128::from(value) + i128::from(r.addend), i128::from);
                // The range applies to the distance and not to the address.
                let mut base = 0;
                if matches!(r.kind, 21 | 25)
                    || (opts.shared_memory()
                        && !debug
                        && target.is_some_and(|t| {
                            let s = &objects[t.0].symbols[t.1];
                            s.kind == 1
                                && !s.undefined()
                                && !s.absolute()
                                && !s.common()
                                && objects[t.0].data[s.index as usize].tls
                        }))
                {
                    base += i128::from(tls_base);
                }
                if matches!(r.kind, 23 | 27) {
                    let di = data_index.context("local-relative memory relocation outside data")?;
                    let place = data_addrs[oi][di].expect("missing data address") + r.offset as u64;
                    base += i128::from(place);
                }
                value = bald_wasm_reloc_field::address(r.kind, n - base, address_limit)
                    .context("memory relocation overflow")?;
            }
            r.store(field, value)?;
        }
        if debug && self.tls_debug {
            self.tls_relative_debug(oi, c, bytes)?;
        }
        Ok(())
    }
    /// Debug info locates a TLS variable relative to __tls_base (wasm-ld's
    /// getVA). Kept out of the main loop: only debug sections of outputs
    /// with TLS data need it.
    #[cold]
    #[inline(never)]
    fn tls_relative_debug(&self, oi: usize, c: &Chunk<'_>, bytes: &mut [u8]) -> Result<()> {
        for r in self.inputs.objects()[oi].relocs(c) {
            if !matches!(r.kind, 5 | 16) {
                continue;
            }
            let t = self.resolve((oi, r.index()));
            let symbol = &self.inputs.objects()[t.0].symbols[t.1];
            if symbol.kind != 1
                || symbol.flags & 0x100 == 0
                || symbol.undefined()
                || (self.values.get(&t).is_none() && self.emitted_value(t).is_none())
            {
                continue;
            }
            let field = &mut bytes[r.offset..r.offset + r.width()];
            let value = if r.encoding() == RelocEncoding::Fixed32 {
                u64::from(u32::from_le_bytes(field.try_into()?))
            } else {
                u64::from_le_bytes(field.try_into()?)
            };
            r.store(field, value.wrapping_sub(self.tls_base))?;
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
        let destination = Destination { bytes: &mut bytes, offsets: Some(offsets), lengths: false };
        self.apply(oi, chunk, Some(di), None, code_offsets, destination)?;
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
