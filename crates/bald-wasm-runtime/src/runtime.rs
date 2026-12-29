//! Startup for shared static memory. Ordinary data is initialized once across
//! instances; TLS templates remain available for runtime-allocated thread areas.
use crate::shared::Address;
use bald_wasm_binary::binary::{Pointer, sint, uint};

#[derive(Clone)]
pub struct Segment {
    pub index: Option<u32>,
    pub address: u64,
    pub size: u32,
    pub tls: bool,
}

pub struct Tls<'a> {
    pub base: u64,
    pub size: u64,
    pub global: u32,
    /// With cooperative threading, `__wasm_set_tls_base`, which sets the
    /// TLS base instead of `global`.
    pub set: Option<u32>,
    pub got: &'a [(u32, u64)],
    pub stores: &'a [(u64, Address)],
}
pub struct Cooperative<'a> {
    tls: &'a Tls<'a>,
    setter: u32,
}
impl Tls<'_> {
    pub fn cooperative(&self) -> Option<Cooperative<'_>> {
        Some(Cooperative { tls: self, setter: self.set? })
    }
    /// The main thread's block in output without PIC, where no loader calls
    /// `__wasm_init_tls` for it: pointers to imported symbols that its
    /// template cannot hold.
    fn main_stores(&self, body: &mut Vec<u8>, memory64: bool) -> Checked<()> {
        for &(offset, value) in self.stores {
            crate::shared::emit_stores(body, &[(self.base + offset, value)], None, memory64)?;
        }
        Ok(())
    }
    fn update_got(&self, body: &mut Vec<u8>, memory64: bool) -> Checked<()> {
        for &(global, offset) in self.got {
            body.push(0x23);
            uint(body, self.global);
            ptr(body, offset, memory64)?;
            body.push(if memory64 { 0x7c } else { 0x6a });
            body.push(0x24);
            uint(body, global);
        }
        Ok(())
    }
}

fn i32(out: &mut Vec<u8>, value: u32) {
    out.push(0x41);
    sint(out, value as i32);
}
type Checked<T> = Result<T, std::num::TryFromIntError>;
#[inline]
fn ptr(out: &mut Vec<u8>, value: u64, memory64: bool) -> Checked<()> {
    Pointer::checked(value, memory64)?.instruction(out);
    Ok(())
}
/// Push `offset`, relative to the `memory_base` global when there is one:
/// as in wasm-ld, the offset, then the base.
fn address(out: &mut Vec<u8>, memory_base: Option<u32>, offset: u64, memory64: bool) -> Checked<()> {
    ptr(out, offset, memory64)?;
    if let Some(base) = memory_base {
        out.push(0x23);
        uint(out, base);
        out.push(if memory64 { 0x7c } else { 0x6a });
    }
    Ok(())
}
fn atomic<const OPCODE: u8>(out: &mut Vec<u8>) {
    out.extend([0xfe, OPCODE, 2, 0]); // natural alignment, no offset
}
fn copy(out: &mut Vec<u8>, index: u32, size: u32) {
    i32(out, 0);
    i32(out, size);
    out.extend([0xfc, 8]); // memory.init
    uint(out, index);
    out.push(0);
}

/// Where start-up code finds the module's data: at fixed addresses, or counted
/// from the global `base` (`__memory_base`).
#[derive(Clone, Copy)]
struct Place {
    memory64: bool,
    base: Option<u32>,
}

pub fn init_memory(
    segments: &[Segment],
    flag: u64,
    tls: &Tls<'_>,
    memory64: bool,
    memory_base: Option<u32>,
) -> Checked<Vec<u8>> {
    let place = Place { memory64, base: memory_base };
    let has_tls = segments.iter().any(|s| s.tls);
    let mut body = prologue(flag, has_tls, place)?;
    claim(&mut body, flag, place)?;
    let tls_set = fill_all(&mut body, segments, tls, place)?;
    if has_tls {
        finish_tls(&mut body, tls, tls_set, place)?;
    }
    publish(&mut body, flag, place)?;
    drop_segments(&mut body, segments);
    body.push(0x0b);
    Ok(body)
}

/// As in wasm-ld, PIC output keeps the flag's address in local 0, and the
/// TLS block's in local 1 while it sets __tls_base.
fn prologue(flag: u64, has_tls: bool, place: Place) -> Checked<Vec<u8>> {
    let mut body = Vec::new();
    if let Some(base) = place.base {
        body.extend([1, 1 + u8::from(has_tls), if place.memory64 { 0x7e } else { 0x7f }]);
        body.push(0x23);
        uint(&mut body, base);
        ptr(&mut body, flag, place.memory64)?;
        body.push(if place.memory64 { 0x7c } else { 0x6a });
        body.extend([0x21, 0]);
    } else {
        body.push(0);
    }
    Ok(body)
}

fn flag_address(body: &mut Vec<u8>, flag: u64, place: Place) -> Checked<()> {
    if place.base.is_some() {
        body.extend([0x20, 0]);
        Ok(())
    } else {
        ptr(body, flag, place.memory64)
    }
}

/// Go on only in the thread that finds the flag unset. This matches the structured
/// atomic-once form recognized by Emscripten's passive segment metadata reader.
/// States are 0 (unclaimed), 1 (busy), 2 (complete).
fn claim(body: &mut Vec<u8>, flag: u64, place: Place) -> Checked<()> {
    body.extend([0x02, 0x40]); // done
    body.extend([0x02, 0x40]); // wait
    body.extend([0x02, 0x40]); // initialize
    flag_address(body, flag, place)?;
    i32(body, 0);
    i32(body, 1);
    atomic::<0x48>(body); // i32.atomic.rmw.cmpxchg
    body.extend([0x0e, 2, 0, 1, 2]); // dispatch old state
    body.push(0x0b); // close initialize
    Ok(())
}

fn fill_all(body: &mut Vec<u8>, segments: &[Segment], tls: &Tls<'_>, place: Place) -> Checked<bool> {
    let mut tls_set = false;
    for segment in segments {
        tls_set = fill(body, segment, tls, tls_set, place)?;
    }
    Ok(tls_set)
}

/// Copy a segment to its address, or clear it. Returns whether __tls_base is set by now:
/// as in wasm-ld, initializing the TLS block also points it there, for the main thread.
fn fill(body: &mut Vec<u8>, segment: &Segment, tls: &Tls<'_>, tls_set: bool, place: Place) -> Checked<bool> {
    address(body, place.base, segment.address, place.memory64)?;
    let sets = segment.tls && segment.address == tls.base && !tls_set;
    if sets {
        keep_base(body, tls, place)?;
    }
    if let Some(index) = segment.index {
        copy(body, index, segment.size);
    } else {
        i32(body, 0);
        ptr(body, segment.size.into(), place.memory64)?;
        body.extend([0xfc, 11, 0]);
    }
    Ok(tls_set || sets)
}

/// Set __tls_base to the block whose address is on the stack, and leave that there.
fn keep_base(body: &mut Vec<u8>, tls: &Tls<'_>, place: Place) -> Checked<()> {
    if place.base.is_some() {
        body.extend([0x22, 1]);
        body.push(0x24);
        uint(body, tls.global);
        body.extend([0x20, 1]);
    } else {
        ptr(body, tls.base, place.memory64)?;
        body.push(0x24);
        uint(body, tls.global);
    }
    Ok(())
}

fn finish_tls(body: &mut Vec<u8>, tls: &Tls<'_>, tls_set: bool, place: Place) -> Checked<()> {
    if !tls_set {
        address(body, place.base, tls.base, place.memory64)?;
        body.push(0x24);
        uint(body, tls.global);
    }
    tls.update_got(body, place.memory64)?;
    if place.base.is_none() {
        tls.main_stores(body, place.memory64)?;
    }
    Ok(())
}

/// Let the other threads go on. They wait until then.
fn publish(body: &mut Vec<u8>, flag: u64, place: Place) -> Checked<()> {
    flag_address(body, flag, place)?;
    i32(body, 2);
    atomic::<0x17>(body); // i32.atomic.store publishes initialized bytes
    flag_address(body, flag, place)?;
    i32(body, u32::MAX);
    atomic::<0>(body); // memory.atomic.notify all waiters
    body.push(0x1a); // drop notify count
    body.extend([0x0c, 1]); // skip wait
    body.push(0x0b); // close wait
    flag_address(body, flag, place)?;
    i32(body, 1);
    body.extend([0x42, 0x7f]); // i64.const -1: infinite timeout
    atomic::<1>(body); // wait, or return immediately if already complete
    body.push(0x1a); // drop status
    body.push(0x0b); // close done
    Ok(())
}

/// Dropping a segment is per instance.
fn drop_segments(body: &mut Vec<u8>, segments: &[Segment]) {
    for segment in segments {
        if !segment.tls
            && let Some(index) = segment.index
        {
            body.extend([0xfc, 9]); // data.drop
            uint(body, index);
        }
    }
}

/// A start function calling each of `functions` in turn.
pub fn start(functions: &[u32]) -> Vec<u8> {
    let mut body = vec![0];
    for &function in functions {
        body.push(0x10);
        uint(&mut body, function);
    }
    body.push(0x0b);
    body
}

/// Recompute from symbols and addends, so repeated application is idempotent.
/// Store addresses are relative to global `base` (`__memory_base`), or
/// absolute without one.
pub fn apply_relocations(
    globals: &[(u32, Address)],
    stores: &[(u64, Address)],
    base: Option<u32>,
    memory64: bool,
) -> Checked<Vec<u8>> {
    let mut body = vec![0]; // no locals
    set_globals(&mut body, globals, memory64)?;
    crate::shared::emit_stores(&mut body, stores, base, memory64)?;
    body.push(0x0b);
    Ok(body)
}

fn set_globals(body: &mut Vec<u8>, globals: &[(u32, Address)], memory64: bool) -> Checked<()> {
    for (index, value) in globals {
        value.emit(body, memory64)?;
        body.push(0x24); // global.set
        uint(body, *index);
    }
    Ok(())
}

pub fn init_tls(segments: &[Segment], tls: &Tls<'_>, memory64: bool) -> Checked<Vec<u8>> {
    let mut body = vec![0];
    if tls.size != 0 {
        fill_block(&mut body, segments, tls, memory64)?;
    }
    if tls.set.is_some() {
        cooperative_fixups(&mut body, tls, memory64)?;
    } else {
        crate::shared::emit_stores(&mut body, tls.stores, Some(tls.global), memory64)?;
    }
    body.push(0x0b);
    Ok(body)
}

/// Fill the thread-local block at the address in local 0, and set the globals that depend on it.
fn fill_block(body: &mut Vec<u8>, segments: &[Segment], tls: &Tls<'_>, memory64: bool) -> Checked<()> {
    set_base(body, tls);
    if tls.set.is_none() {
        tls.update_got(body, memory64)?;
    }
    // Clear alignment gaps and anything left out of the template,
    // including reused allocations, unless one segment covers the block.
    if !covered(segments, tls) {
        clear_block(body, tls.size, memory64)?;
    }
    copy_templates(body, segments, tls.base, memory64)
}

/// Save the allocation address as the TLS base.
fn set_base(body: &mut Vec<u8>, tls: &Tls<'_>) {
    body.extend([0x20, 0]);
    if let Some(set) = tls.set {
        body.push(0x10);
        uint(body, set);
    } else {
        body.push(0x24);
        uint(body, tls.global);
    }
}

/// Whether the only thread-local segment is a template for the whole block.
fn covered(segments: &[Segment], tls: &Tls<'_>) -> bool {
    let mut templates = segments.iter().filter(|s| s.tls);
    let Some(s) = templates.next() else { return false };
    templates.next().is_none() && s.index.is_some() && s.address == tls.base && u64::from(s.size) == tls.size
}

fn clear_block(body: &mut Vec<u8>, size: u64, memory64: bool) -> Checked<()> {
    body.extend([0x20, 0]);
    i32(body, 0);
    ptr(body, size, memory64)?;
    body.extend([0xfc, 11, 0]); // memory.fill
    Ok(())
}

fn copy_templates(body: &mut Vec<u8>, segments: &[Segment], base: u64, memory64: bool) -> Checked<()> {
    for segment in segments {
        copy_template(body, segment, base, memory64)?;
    }
    Ok(())
}

/// Copy the template of a thread-local segment into the block at the address in local 0.
fn copy_template(body: &mut Vec<u8>, segment: &Segment, base: u64, memory64: bool) -> Checked<()> {
    if segment.tls
        && let Some(index) = segment.index
    {
        body.extend([0x20, 0]);
        // As in wasm-ld, the first template goes to the TLS base itself.
        if segment.address != base {
            ptr(body, segment.address - base, memory64)?;
            body.push(if memory64 { 0x7c } else { 0x6a });
        }
        copy(body, index, segment.size);
    }
    Ok(())
}

/// With cooperative threading, a thread's TLS GOT entries and the pointers
/// its block holds are relative to the block address in local 0: there is
/// no TLS base global to read.
fn cooperative_fixups(body: &mut Vec<u8>, tls: &Tls<'_>, memory64: bool) -> Checked<()> {
    let add = if memory64 { 0x7c } else { 0x6a };
    for &(global, offset) in tls.got {
        body.extend([0x20, 0]);
        ptr(body, offset, memory64)?;
        body.extend([add, 0x24]);
        uint(body, global);
    }
    for (offset, value) in tls.stores {
        body.extend([0x20, 0]);
        ptr(body, *offset, memory64)?;
        body.push(add);
        value.emit(body, memory64)?;
        body.push(if memory64 { 0x37 } else { 0x36 }); // pointer store
        uint(body, if memory64 { 3 } else { 2 });
        uint(body, 0);
    }
    Ok(())
}

/// With cooperative threading, the start function copies the main thread's
/// TLS block from its passive template, as each later thread's
/// `__wasm_init_tls` does, and clears imported memory's BSS. Other data
/// stays active.
pub fn init_memory_cooperative(
    segments: &[Segment],
    Cooperative { tls, setter }: Cooperative<'_>,
    clear_bss: bool,
    memory64: bool,
    memory_base: Option<u32>,
) -> Checked<Vec<u8>> {
    let add = if memory64 { 0x7c } else { 0x6a };
    // As in wasm-ld: the address, then the module's base.
    let address = |body: &mut Vec<u8>, offset| -> Checked<()> {
        ptr(body, offset, memory64)?;
        if let Some(base) = memory_base {
            body.push(0x23);
            uint(body, base);
            body.push(add);
        }
        Ok(())
    };
    // PIC output keeps the TLS block's address in a local, and also sets
    // __init_tls_base from it.
    let pic_tls = memory_base.is_some() && segments.iter().any(|s| s.tls && s.index.is_some());
    let mut body = if pic_tls { vec![1, 1, if memory64 { 0x7e } else { 0x7f }] } else { vec![0] };
    for segment in segments {
        match segment.index {
            Some(index) if segment.tls => {
                address(&mut body, segment.address)?;
                if segment.address == tls.base {
                    if pic_tls {
                        body.extend([0x22, 0, 0x20, 0, 0x24]);
                        uint(&mut body, tls.global);
                    } else {
                        address(&mut body, segment.address)?;
                    }
                    body.push(0x10);
                    uint(&mut body, setter);
                    if pic_tls {
                        body.extend([0x20, 0]);
                    }
                }
                copy(&mut body, index, segment.size);
                if pic_tls && segment.address == tls.base {
                    cooperative_fixups(&mut body, tls, memory64)?;
                }
            }
            None if clear_bss && !segment.tls => {
                address(&mut body, segment.address)?;
                i32(&mut body, 0);
                ptr(&mut body, segment.size.into(), memory64)?;
                body.extend([0xfc, 11, 0]);
            }
            _ => {}
        }
    }
    if memory_base.is_none() {
        tls.main_stores(&mut body, memory64)?;
    }
    body.push(0x0b);
    Ok(body)
}

/// Imported, unshared memory may already contain data. Clear only omitted BSS
/// ranges on every instantiation, after the engine applies active segments.
pub fn init_bss(segments: &[Segment], memory64: bool, memory_base: Option<u32>) -> Checked<Vec<u8>> {
    let mut body = vec![0];
    clear_omitted(&mut body, segments, memory64, memory_base)?;
    body.push(0x0b);
    Ok(body)
}

fn clear_omitted(body: &mut Vec<u8>, segments: &[Segment], memory64: bool, memory_base: Option<u32>) -> Checked<()> {
    for segment in segments {
        if segment.index.is_none() {
            address(body, memory_base, segment.address, memory64)?;
            i32(body, 0);
            ptr(body, segment.size.into(), memory64)?;
            body.extend([0xfc, 11, 0]);
        }
    }
    Ok(())
}

#[test]
fn pointer_limits() {
    let n = u64::from(u32::MAX);
    assert!(Pointer::checked(n, false).is_ok());
    assert!(Pointer::checked(n + 1, false).is_err());
    assert!(Pointer::checked(n + 1, true).is_ok());
}

#[test]
fn pointer_instructions_and_expressions_have_distinct_framing() {
    for (value, wide) in [(0, false), (u64::from(u32::MAX), false), (1 << 32, true), (1 << 63, true), (u64::MAX, true)]
    {
        let mut instruction = Vec::new();
        ptr(&mut instruction, value, wide).unwrap();
        assert_eq!(instruction[0], if wide { 0x42 } else { 0x41 });
        if value == u64::MAX || value == u64::from(u32::MAX) {
            assert_eq!(instruction[1..], [0x7f]);
        }
        instruction.push(0x0b);
        let mut expression = Vec::new();
        Pointer::checked(value, wide).unwrap().expression(&mut expression);
        assert_eq!(expression, instruction);
    }
}
#[test]
fn cooperative_bss_has_no_pic_local() {
    let mut tls = Tls { base: 16, size: 0, global: 0, set: None, got: &[], stores: &[] };
    assert!(tls.cooperative().is_none());
    tls.set = Some(0);
    let segment = Segment { index: None, address: 16, size: 8, tls: false };
    let body = init_memory_cooperative(&[segment], tls.cooperative().unwrap(), true, false, Some(0)).unwrap();
    assert_eq!(body[0], 0);
}
