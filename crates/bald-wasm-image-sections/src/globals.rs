//! The globals that the module defines, and what they start with.
use crate::exports::{Addresses, Global, Row};
use anyhow::{Context, Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_const_expr::global::GlobalRef;
use bald_wasm_index_sections as sections;
use bald_wasm_object::object::Import;
use bald_wasm_options::SyntheticGlobal;
use bald_wasm_patch::Patcher;
use hashbrown::HashSet;

/// The number that a reference in the initial value of a global of object `oi` gets.
fn operand(oi: usize, reference: &GlobalRef, patcher: &Patcher<'_, '_>) -> Result<u32> {
    let objects = patcher.inputs.objects();
    let target = patcher.resolve((oi, objects[oi].initializer_symbol(reference)?));
    let value = if objects[target.0].symbols[target.1].kind == 0 {
        patcher.function_value(target).context("missing initializer function")?
    } else {
        patcher.values[&target]
    };
    Ok(value.try_into()?)
}

/// The bytes of a global's initial value, with its references filled in.
fn initializer(
    (oi, gi): Ref,
    code_offsets: &bald_wasm_compress::compress::locations::Locations,
    patcher: &Patcher<'_, '_>,
) -> Result<Vec<u8>> {
    let object = &patcher.inputs.objects()[oi];
    let source = patcher.global(oi, gi);
    let patched = source.patch(code_offsets)?;
    let relocated: HashSet<_> = object.relocs(source.chunk()).iter().map(|rel| rel.offset).collect();
    let mut operands = Vec::new();
    for reference in &object.global_refs[gi] {
        if relocated.contains(&reference.start) {
            continue;
        }
        let signed = reference.kind == 6;
        let index = if signed {
            *source.type_map().get(reference.index as usize).context("invalid initializer type index")?
        } else {
            operand(oi, reference, patcher)?
        };
        operands.push(sections::Operand { start: reference.start, end: reference.end, signed, index });
    }
    let mut init = Vec::new();
    sections::initializer(&mut init, &patched, operands.into_iter());
    Ok(init)
}

/// One of the inputs' globals, with this module's numbers.
fn copy(
    (oi, gi): Ref,
    code_offsets: &bald_wasm_compress::compress::locations::Locations,
    patcher: &Patcher<'_, '_>,
) -> Result<Global> {
    let init = initializer((oi, gi), code_offsets, patcher)?;
    let ty = patcher.inputs.objects()[oi].global_types[gi];
    Ok((bald_wasm_value_types::remap_value(ty, &patcher.inputs.rows()[oi])?, init))
}

/// Copy the inputs' globals.
pub(crate) fn live(
    live_globals: &[Ref],
    code_offsets: &bald_wasm_compress::compress::locations::Locations,
    patcher: &Patcher<'_, '_>,
    globals: &mut Vec<Global>,
) -> Result<()> {
    for &r in live_globals {
        globals.push(copy(r, code_offsets, patcher)?);
    }
    Ok(())
}

/// The symbols whose addresses are in globals of this module, by the index of the global.
fn address_rows(patcher: &Patcher<'_, '_>) -> Vec<(u32, Ref)> {
    let own = patcher.got.iter().filter(|(r, _)| !patcher.dynamic_got.contains_key(r));
    let mut rows: Vec<_> = own.map(|(&r, &index)| (index, r)).collect();
    rows.sort_unstable();
    rows
}

/// What the global for the address of a symbol starts with, and whether it changes later.
fn address(r: Ref, patcher: &Patcher<'_, '_>) -> Result<(u64, bool)> {
    let opts = patcher.opts;
    let symbol = &patcher.inputs.objects()[r.0].symbols[r.1];
    let value = patcher.values[&r];
    // Each thread sets its own copy's address. A missing one stays null.
    let tls = opts.shared_memory() && symbol.flags & 0x100 != 0 && !symbol.undefined();
    if symbol.kind != 0 {
        return Ok((value, opts.pic() || tls));
    }
    // As in wasm-ld, a stub function's null address is a constant.
    let stub = patcher.is_stub(value);
    Ok((patcher.direct_function(value)?.absolute(), (opts.pic() && !stub) || tls))
}

/// Make the globals that hold addresses for position-independent code.
pub(crate) fn addresses(addresses: Addresses, patcher: &Patcher<'_, '_>, globals: &mut Vec<Global>) -> Result<()> {
    let mut last = None;
    for (index, r) in address_rows(patcher) {
        // Undefined references to one symbol share an entry.
        if last == Some(index) {
            continue;
        }
        last = Some(index);
        let (value, mutable) = address(r, patcher)?;
        addresses.push(globals, value, mutable)?;
    }
    Ok(())
}

/// The addresses and sizes that the linker's own globals hold.
#[derive(Clone, Copy)]
pub(crate) struct Initial {
    pub stack_top: u64,
    pub table_base: u64,
    pub tls_base: u64,
    pub tls_size: u64,
    pub tls_alignment: Option<u32>,
    /// A loader places the module.
    pub pic: bool,
    /// The module sets the base of thread-locals when it starts.
    pub late_tls_base: bool,
}

impl Initial {
    /// Whether the global is mutable, and its value. `mutable` is what the options ask for.
    pub(crate) fn of(self, global: SyntheticGlobal, mutable: bool) -> (bool, u64) {
        match global {
            SyntheticGlobal::StackPointer => (true, self.stack_top),
            // Cooperative threading's immutable initial stack pointer, and
            // the main thread's TLS block, or 0 without TLS, as in wasm-ld.
            SyntheticGlobal::InitStackPointer => (false, self.stack_top),
            // PIC output sets it at startup.
            SyntheticGlobal::InitTlsBase => (true, if self.tls_size == 0 || self.pic { 0 } else { self.tls_base }),
            SyntheticGlobal::MemoryBase => (mutable, 0),
            SyntheticGlobal::TableBase => (mutable, self.table_base),
            // Set at startup with shared memory and for PIC TLS.
            SyntheticGlobal::TlsBase => (mutable, if self.late_tls_base { 0 } else { self.tls_base }),
            SyntheticGlobal::TlsSize => (false, self.tls_size),
            // As in wasm-ld, a TLS segment sets it even when it is empty.
            SyntheticGlobal::TlsAlign => (false, self.tls_alignment.map_or(0, |log2| 1u64 << log2)),
        }
    }
}

/// Refuse mutable globals that cross the module's boundary, if only constants may.
pub(crate) fn check(constant: bool, imports: &[Import<'_>], globals: &[Global], rows: &[Row]) -> Result<()> {
    if !constant {
        return Ok(());
    }
    for import in imports {
        ensure!(
            import.ty & 0x100 == 0 || bald_wasm_got_module::GotModule::of(import.module).is_some(),
            "mutable global imported but 'mutable-globals' feature not present in inputs: `{}`. \
             Use --no-check-features to suppress.",
            import.name
        );
    }
    for (n, _, index) in rows.iter().filter(|(_, kind, _)| *kind == 3) {
        let index = *index as usize;
        let ty = match imports.get(index) {
            Some(import) => import.ty,
            None => globals[index - imports.len()].0,
        };
        ensure!(
            ty & 0x100 == 0,
            "mutable global exported but 'mutable-globals' feature not present in inputs: `{n}`. \
             Use --no-check-features to suppress."
        );
    }
    Ok(())
}

/// Make the linker's own globals, each with whether the options ask for a mutable one.
pub(crate) fn own(
    own: &[(SyntheticGlobal, bool)],
    initial: Initial,
    addresses: Addresses,
    globals: &mut Vec<Global>,
) -> Result<()> {
    for &(global, mutable) in own {
        let (mutable, value) = initial.of(global, mutable);
        addresses.push(globals, value, mutable)?;
    }
    Ok(())
}
