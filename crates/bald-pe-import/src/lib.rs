//! PE import table synthesis: directory, ILTs, IATs and hint/name records
//! for referenced imports, rather than merging an import library's `.idata$N`.

use bald_binary_read::endian::{ByteOrder, Le};
use bstr::{BStr, BString, ByteSlice};
pub mod order;

use bald_error::Diagnostic;
use bald_error_core::ErrorKind;

/// Why a table cannot be planned or encoded. Only [`Diagnostic::from`] formats
/// it, which leaves the arithmetic below for the proofs in `verification/aeneas`.
#[derive(Clone, Copy)]
enum Fault {
    Layout,
    Width(u64),
    Size(u64),
    Buffer { length: usize, planned: usize },
    Offset(&'static str, u64),
    Range(&'static str),
    End { field: &'static str, start: usize, end: usize, planned: usize },
    Address(&'static str),
    Rva(&'static str, u64),
    Entry,
    ImportName,
    DllName,
}

type Checked<T> = std::result::Result<T, Fault>;

impl From<Fault> for Diagnostic {
    #[cold]
    fn from(fault: Fault) -> Self {
        let message = match fault {
            Fault::Layout => {
                return Diagnostic::new(ErrorKind::InvalidInput, "PE import-table layout overflows u64");
            }
            Fault::Width(entry) => format!("invalid PE import thunk width {entry}"),
            Fault::Size(size) => format!("PE import-table size {size:#x} exceeds usize"),
            Fault::Buffer { length, planned } => {
                format!("PE import-table buffer is {length} bytes, but the plan requires {planned}")
            }
            Fault::Offset(field, offset) => format!("PE import {field} offset {offset:#x} exceeds usize"),
            Fault::Range(field) => format!("PE import {field} range overflows usize"),
            Fault::End { field, start, end, planned } => {
                format!("PE import {field} range {start:#x}..{end:#x} exceeds the {planned:#x}-byte table")
            }
            Fault::Address(field) => format!("PE import {field} RVA overflows u64"),
            Fault::Rva(field, value) => format!("PE import {field} RVA {value:#x} exceeds u32"),
            Fault::Entry => "PE import entry offset overflows u64".to_string(),
            Fault::ImportName => "PE import name range overflows usize".to_string(),
            Fault::DllName => "PE DLL name range overflows usize".to_string(),
        };
        Diagnostic::new(ErrorKind::InternalInvariant, message)
    }
}

#[cold]
fn invalid(fault: Fault) -> bald_error_core::Error {
    bald_error::categorize(ErrorKind::InvalidInput, Diagnostic::from(fault))
}

#[cold]
fn broken(fault: Fault) -> bald_error_core::Error {
    bald_error::categorize(ErrorKind::InternalInvariant, Diagnostic::from(fault))
}

fn align_up(value: u64, alignment: u64) -> Checked<u64> {
    bald_arithmetic::checked_align_up_pow2(value, alignment).ok_or(Fault::Layout)
}

fn add(left: u64, right: u64) -> Checked<u64> {
    left.checked_add(right).ok_or(Fault::Layout)
}

/// The size of `count + EXTRA` rows of `width` bytes.
fn bytes_for<const EXTRA: u64>(count: usize, width: u64) -> Checked<u64> {
    let rows = add(count as u64, EXTRA)?;
    rows.checked_mul(width).ok_or(Fault::Layout)
}
use rustc_hash::FxHashMap;

#[derive(Clone)]
pub struct Needed {
    pub dll: BString,
    pub symbol: BString,
    pub name: BString,
    pub hint: u16,
    pub by_ordinal: bool,
}

/// A PE thunk write and the range checked for it must have the same width.
#[derive(Clone, Copy)]
#[repr(u64)]
enum ThunkWidth {
    Pe32 = 4,
    Pe32Plus = 8,
}
impl ThunkWidth {
    fn checked(entry: u64) -> Checked<Self> {
        match entry {
            4 => Ok(Self::Pe32),
            8 => Ok(Self::Pe32Plus),
            _ => Err(Fault::Width(entry)),
        }
    }
}

/// The planned offsets and thunk width stay together through alignment and emission.
///
/// ```compile_fail,E0616
/// let mut table = bald_pe_import::plan(&[], 8).unwrap();
/// table.entry = 0;
/// ```
pub struct Idata {
    pub size: u64,
    pub dir_off: u64,
    pub dir_size: u64,
    pub iat_off: u64,
    pub iat_size: u64,
    pub slot_off: FxHashMap<BString, u64>,
    entry: ThunkWidth,
    dlls: Vec<DllPlan>,
    /// The address tables are a block of their own (`detach_iat`).
    detached: bool,
}

impl Idata {
    /// Size in bytes of each import lookup and address table entry.
    pub const fn entry_width(&self) -> u64 {
        self.entry as u64
    }

    /// Keep pointer tables naturally aligned when the directory joins a section at a four-byte boundary.
    pub fn align_tables(&mut self, base: u64) {
        let Some(first) = self.dlls.first() else {
            return;
        };
        let old = first.ilt_off;
        let desired = (base + self.dir_off + self.dir_size).next_multiple_of(self.entry_width()) - base;
        if desired == old {
            return;
        }
        let shift = |offset: u64| if desired >= old { offset + (desired - old) } else { offset - (old - desired) };
        self.size = shift(self.size);
        if !self.detached {
            self.iat_off = shift(self.iat_off);
            for offset in self.slot_off.values_mut() {
                *offset = shift(*offset);
            }
        }
        for dll in &mut self.dlls {
            dll.ilt_off = shift(dll.ilt_off);
            if !self.detached {
                dll.iat_off = shift(dll.iat_off);
            }
            dll.name_rva_off = shift(dll.name_rva_off);
            for import in &mut dll.imports {
                if !import.by_ordinal {
                    import.hint_name_off = shift(import.hint_name_off);
                }
            }
        }
    }

    /// ARM64EC: take the address tables out into a block of their own, which
    /// lld-link puts at the start of `.rdata`. The table closes up behind
    /// them, and `iat_off`, the slots and each DLL's address table then count
    /// from the block's start; [`write_detached`] writes the block apart.
    pub fn detach_iat(&mut self) {
        if self.detached {
            return;
        }
        let (start, end) = (self.iat_off, self.iat_off + self.iat_size);
        let close = |offset: u64| if offset >= end { offset - self.iat_size } else { offset };
        self.size = close(self.size);
        for dll in &mut self.dlls {
            dll.iat_off -= start;
            dll.name_rva_off = close(dll.name_rva_off);
            for import in dll.imports.iter_mut().filter(|import| !import.by_ordinal) {
                import.hint_name_off = close(import.hint_name_off);
            }
        }
        for offset in self.slot_off.values_mut() {
            *offset -= start;
        }
        self.iat_off = 0;
        self.detached = true;
    }

    /// Each DLL's name and its imports' names, in table order.
    pub fn dlls(&self) -> impl Iterator<Item = (&BStr, impl Iterator<Item = &BStr>)> {
        self.dlls.iter().map(|dll| (dll.name.as_bstr(), dll.imports.iter().map(|import| import.name.as_bstr())))
    }

    /// GNU SORT(*) may interleave synthesized and traditional descriptors.
    pub fn set_descriptor_offset(&mut self, index: usize, offset: u64) {
        self.dlls[index].descriptor_off = offset;
    }

    /// Descriptor payloads exclude the shared directory's null terminator.
    pub fn descriptor_ranges(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.dlls.iter().map(|dll| (dll.descriptor_off, dll.descriptor_off + 20))
    }
}

struct DllPlan {
    descriptor_off: u64,
    name: BString,
    ilt_off: u64,
    iat_off: u64,
    name_rva_off: u64, // offset of the DLL-name string
    imports: Vec<ImportPlan>,
}

struct ImportPlan {
    name: BString,
    hint: u16,
    by_ordinal: bool,
    hint_name_off: u64,
}

#[derive(Eq)]
struct DllKey<'a>(&'a BStr);
impl PartialEq for DllKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0.eq_ignore_ascii_case(other.0)
    }
}
impl std::hash::Hash for DllKey<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        for byte in self.0.as_bytes() {
            state.write_u8(byte.to_ascii_lowercase());
        }
    }
}
/// Each DLL's imports, without regard to the case of its name. `gnu` keeps the
/// given order rather than sorting by symbol.
pub fn group(needed: &[Needed], gnu: bool) -> Vec<(&BStr, Vec<&Needed>)> {
    let mut indices = FxHashMap::default();
    let mut groups: Vec<(&BStr, Vec<&Needed>)> = Vec::new();
    for n in needed {
        let next = groups.len();
        let index = *indices.entry(DllKey(n.dll.as_bstr())).or_insert(next);
        if index == next {
            groups.push((n.dll.as_bstr(), Vec::new()));
        }
        groups[index].1.push(n);
    }
    for (_, imports) in &mut groups {
        if !gnu {
            imports.sort_by(|a, b| a.symbol.cmp(&b.symbol));
        }
    }
    groups
}

fn plan_at(
    groups: &[(&BStr, Vec<&Needed>)],
    dir_off: u64,
    dir_size: u64,
    ilt_off: u64,
    iat_off: u64,
    width: ThunkWidth,
) -> Checked<Idata> {
    let entry = width as u64;
    let mut ilt_cur = ilt_off;
    let mut iat_cur = iat_off;
    let mut slot_off: FxHashMap<BString, u64> = FxHashMap::default();
    let mut dlls: Vec<DllPlan> = Vec::new();
    for (dll, imps) in groups {
        let dll_ilt_off = ilt_cur;
        let dll_iat_off = iat_cur;
        ilt_cur = add(ilt_cur, bytes_for::<1>(imps.len(), entry)?)?;
        for imp in imps {
            slot_off.insert(imp.symbol.clone(), iat_cur);
            iat_cur = add(iat_cur, entry)?;
        }
        iat_cur = add(iat_cur, entry)?; // null terminator
        dlls.push(DllPlan {
            descriptor_off: add(dir_off, bytes_for::<0>(dlls.len(), 20)?)?,
            name: (*dll).to_owned(),
            ilt_off: dll_ilt_off,
            iat_off: dll_iat_off,
            name_rva_off: 0,
            imports: imps
                .iter()
                .map(|import| ImportPlan {
                    name: import.name.clone(),
                    hint: import.hint,
                    by_ordinal: import.by_ordinal,
                    hint_name_off: 0,
                })
                .collect(),
        });
    }
    let iat_size = iat_cur - iat_off;
    // In a synthesized-only table the IAT follows the ILTs. In a mixed table
    // it is inserted among the traditional contributions while the ILTs and
    // strings are appended at `ilt_off`.
    let mut cur = ilt_cur.max(iat_cur).max(add(dir_off, dir_size)?);
    for dll in &mut dlls {
        for import in &mut dll.imports {
            if import.by_ordinal {
                continue;
            }
            import.hint_name_off = cur;
            cur = add(cur, import.name.len() as u64 + 3)?;
            cur = align_up(cur, 2)?;
        }
    }
    // DLL names are byte-aligned StringChunks; hint/name records align to two bytes.
    for d in &mut dlls {
        d.name_rva_off = cur;
        cur = add(cur, d.name.len() as u64 + 1)?;
    }

    Ok(Idata { size: cur, dir_off, dir_size, iat_off, iat_size, slot_off, entry: width, dlls, detached: false })
}

/// Plan the `.idata` layout: import directory, then per-DLL ILTs, then all
/// IATs contiguously (so the IAT data directory can span them), then the
/// hint/name entries and DLL-name strings.
pub fn plan(needed: &[Needed], entry: u64) -> bald_error_core::Result<Idata> {
    plan_inner::<false>(needed, entry).map_err(invalid)
}

pub fn plan_gnu(needed: &[Needed], entry: u64) -> bald_error_core::Result<Idata> {
    plan_inner::<true>(needed, entry).map_err(invalid)
}

fn plan_inner<const GNU: bool>(needed: &[Needed], entry: u64) -> Checked<Idata> {
    let width = ThunkWidth::checked(entry)?;
    // GNU scripts retain the null descriptor and align its end even without imports.
    // Other personalities elide the empty directory.
    if needed.is_empty() {
        return Ok(Idata {
            size: if GNU { align_up(20, entry)? } else { 0 },
            dir_off: 0,
            dir_size: if GNU { align_up(20, entry)? } else { 0 },
            iat_off: 0,
            iat_size: 0,
            slot_off: FxHashMap::default(),
            entry: width,
            dlls: Vec::new(),
            detached: false,
        });
    }
    let groups = group(needed, GNU);

    let dir_size = bytes_for::<1>(groups.len(), 20)?;
    // Lookup and address entries are naturally aligned, as lld-link lays
    // them out: an ARM64 `ldr x` reaches an IAT slot only at a multiple of
    // eight, and an odd number of 20-byte descriptors ends at four.
    let ilt_off = align_up(dir_size, entry)?;
    let ilt_size =
        groups.iter().try_fold(0u64, |size, (_, imports)| add(size, bytes_for::<1>(imports.len(), entry)?))?;
    let iat_off = add(ilt_off, ilt_size)?;
    plan_at(&groups, 0, dir_size, ilt_off, iat_off, width)
}

/// Plan short-import records inside an existing traditional `.idata` output
/// section. `dir_off` points at descriptor slots reserved immediately before
/// the common null descriptor, `iat_off` points at slots reserved immediately
/// after the traditional IAT, and `body_off` is append-only space for the ILTs
/// and strings. `gnu` keeps each DLL's imports in the given (GNU `SORT(*)`)
/// order rather than sorting them by name.
pub fn plan_mixed(
    needed: &[Needed],
    dir_off: u64,
    iat_off: u64,
    body_off: u64,
    entry: u64,
    gnu: bool,
) -> bald_error_core::Result<Idata> {
    plan_mixed_inner(needed, dir_off, iat_off, body_off, entry, gnu)
        .map_err(invalid)
}

fn plan_mixed_inner(
    needed: &[Needed],
    dir_off: u64,
    iat_off: u64,
    body_off: u64,
    entry: u64,
    gnu: bool,
) -> Checked<Idata> {
    let width = ThunkWidth::checked(entry)?;
    let groups = group(needed, gnu);
    let dir_size = bytes_for::<1>(groups.len(), 20)?;
    plan_at(&groups, dir_off, dir_size, body_off, iat_off, width)
}

pub fn write(idata: &Idata, rva: u64) -> bald_error_core::Result<Vec<u8>> {
    write_inner(idata, rva).map_err(broken)
}

fn planned_size(idata: &Idata) -> Checked<usize> {
    usize::try_from(idata.size).map_err(|_| Fault::Size(idata.size))
}

fn write_inner(idata: &Idata, rva: u64) -> Checked<Vec<u8>> {
    let size = planned_size(idata)?;
    let mut fresh = Fresh(vec![0u8; size]);
    visit_writes::<false, _>(idata, rva, (rva, size), size, &mut fresh)?;
    Ok(fresh.0)
}

/// A table whose address tables are detached (`Idata::detach_iat`): the
/// table at `rva`, and the address tables' block at `iat_rva`.
pub fn write_detached(idata: &Idata, rva: u64, iat_rva: u64) -> bald_error_core::Result<(Vec<u8>, Vec<u8>)> {
    let mut apart = write_apart(idata, rva, iat_rva).map_err(broken)?;
    Ok((std::mem::take(&mut apart.table), std::mem::take(&mut apart.iat)))
}

fn write_apart(idata: &Idata, rva: u64, iat_rva: u64) -> Checked<Apart> {
    let size = planned_size(idata)?;
    let iat_size = idata.iat_size as usize;
    let mut apart = Apart { table: vec![0u8; size], iat: vec![0u8; iat_size] };
    visit_writes::<false, _>(idata, rva, (iat_rva, iat_size), size, &mut apart)?;
    Ok(apart)
}

#[derive(Clone, Copy)]
enum ValidatedWrite<'a> {
    Zero(usize, usize),
    U16(usize, u16),
    U32(usize, u32),
    U64(usize, u64),
    Bytes(usize, &'a [u8]),
}

/// Takes the writes of a table in order. `iat` marks those to the address
/// tables, which may be a block of their own.
trait Sink {
    fn put(&mut self, write: ValidatedWrite<'_>, iat: bool);
}

struct Fresh(Vec<u8>);
impl Sink for Fresh {
    #[inline]
    fn put(&mut self, write: ValidatedWrite<'_>, _: bool) {
        apply_validated_write(&mut self.0, write);
    }
}

struct Apart {
    table: Vec<u8>,
    iat: Vec<u8>,
}
impl Sink for Apart {
    #[inline]
    fn put(&mut self, write: ValidatedWrite<'_>, iat: bool) {
        if iat {
            apply_validated_write(&mut self.iat, write);
        } else {
            apply_validated_write(&mut self.table, write);
        }
    }
}

/// Finds out whether a table fits without writing any of it.
struct Rehearsal;
impl Sink for Rehearsal {
    #[inline]
    fn put(&mut self, _: ValidatedWrite<'_>, _: bool) {}
}

/// An output section that already has other contributions.
impl Sink for [u8] {
    #[inline]
    fn put(&mut self, write: ValidatedWrite<'_>, _: bool) {
        apply_validated_write(self, write);
    }
}

fn checked_range(offset: u64, width: usize, planned: usize, field: &'static str) -> Checked<usize> {
    let Ok(start) = usize::try_from(offset) else { return Err(Fault::Offset(field, offset)) };
    let Some(end) = start.checked_add(width) else { return Err(Fault::Range(field)) };
    if end > planned {
        return Err(Fault::End { field, start, end, planned });
    }
    Ok(start)
}

fn encoded_rva(rva: u64, offset: u64, field: &'static str) -> Checked<u32> {
    let Some(value) = rva.checked_add(offset) else { return Err(Fault::Address(field)) };
    let Ok(encoded) = u32::try_from(value) else { return Err(Fault::Rva(field, value)) };
    Ok(encoded)
}

fn visit_overlay<S: Sink + ?Sized>(idata: &Idata, rva: u64, planned: usize, sink: &mut S) -> Checked<()> {
    if idata.dlls.is_empty() {
        return Ok(());
    }
    let null = add(idata.dir_off, bytes_for::<0>(idata.dlls.len(), 20)?)?;
    sink.put(ValidatedWrite::Zero(checked_range(null, 20, planned, "null descriptor")?, 20), false);
    visit_writes::<true, S>(idata, rva, (rva, planned), planned, sink)
}

// Fresh tables are zeroed; only overlays need explicit terminator writes.
// The address tables are at `iat_rva` in a block of `iat_size` bytes.
fn visit_writes<const OVERLAY: bool, S: Sink + ?Sized>(
    idata: &Idata,
    rva: u64,
    (iat_rva, iat_size): (u64, usize),
    planned: usize,
    sink: &mut S,
) -> Checked<()> {
    let width = idata.entry_width();
    for dll in &idata.dlls {
        visit_descriptor(dll, rva, iat_rva, planned, sink)?;
        visit_imports::<OVERLAY, S>(dll, width, rva, iat_size, planned, sink)?;
        visit_ends::<OVERLAY, S>(dll, width, planned, sink)?;
    }
    Ok(())
}

#[inline]
fn visit_descriptor<S: Sink + ?Sized>(
    dll: &DllPlan,
    rva: u64,
    iat_rva: u64,
    planned: usize,
    sink: &mut S,
) -> Checked<()> {
    let descriptor = checked_range(dll.descriptor_off, 20, planned, "descriptor")?;
    let lookup = encoded_rva(rva, dll.ilt_off, "lookup table")?;
    let name = encoded_rva(rva, dll.name_rva_off, "DLL name")?;
    let address = encoded_rva(iat_rva, dll.iat_off, "address table")?;
    sink.put(ValidatedWrite::U32(descriptor, lookup), false);
    sink.put(ValidatedWrite::U32(descriptor + 4, 0), false);
    sink.put(ValidatedWrite::U32(descriptor + 8, 0), false);
    sink.put(ValidatedWrite::U32(descriptor + 12, name), false);
    sink.put(ValidatedWrite::U32(descriptor + 16, address), false);
    Ok(())
}

fn visit_imports<const OVERLAY: bool, S: Sink + ?Sized>(
    dll: &DllPlan,
    width: u64,
    rva: u64,
    iat_size: usize,
    planned: usize,
    sink: &mut S,
) -> Checked<()> {
    for (import_index, import) in dll.imports.iter().enumerate() {
        let Some(entry_offset) = (import_index as u64).checked_mul(width) else { return Err(Fault::Entry) };
        visit_entry(dll, import, entry_offset, width, rva, iat_size, planned, sink)?;
        if !import.by_ordinal {
            visit_hint_name::<OVERLAY, S>(import, planned, sink)?;
        }
    }
    Ok(())
}

/// One import's lookup and address table entries, which start out the same.
#[inline]
#[expect(clippy::too_many_arguments, reason = "the loop's state, split out for the proof")]
fn visit_entry<S: Sink + ?Sized>(
    dll: &DllPlan,
    import: &ImportPlan,
    entry_offset: u64,
    width: u64,
    rva: u64,
    iat_size: usize,
    planned: usize,
    sink: &mut S,
) -> Checked<()> {
    let ilt = checked_range(add(dll.ilt_off, entry_offset)?, width as usize, planned, "lookup entry")?;
    let iat = checked_range(add(dll.iat_off, entry_offset)?, width as usize, iat_size, "address entry")?;
    if width == 4 {
        // The ordinal flag is the entry's top bit, 31 in a PE32 image.
        let entry = if import.by_ordinal {
            (1u32 << 31) | u32::from(import.hint)
        } else {
            encoded_rva(rva, import.hint_name_off, "hint/name")?
        };
        sink.put(ValidatedWrite::U32(ilt, entry), false);
        sink.put(ValidatedWrite::U32(iat, entry), true);
    } else {
        let entry = if import.by_ordinal {
            (1u64 << 63) | u64::from(import.hint)
        } else {
            u64::from(encoded_rva(rva, import.hint_name_off, "hint/name")?)
        };
        sink.put(ValidatedWrite::U64(ilt, entry), false);
        sink.put(ValidatedWrite::U64(iat, entry), true);
    }
    Ok(())
}

#[inline]
fn visit_hint_name<const OVERLAY: bool, S: Sink + ?Sized>(
    import: &ImportPlan,
    planned: usize,
    sink: &mut S,
) -> Checked<()> {
    let name: &[u8] = &import.name;
    let Some(width) = name.len().checked_add(3) else { return Err(Fault::ImportName) };
    let offset = checked_range(import.hint_name_off, width, planned, "hint/name")?;
    sink.put(ValidatedWrite::U16(offset, import.hint), false);
    sink.put(ValidatedWrite::Bytes(offset + 2, name), false);
    if OVERLAY {
        sink.put(ValidatedWrite::Zero(offset + 2 + name.len(), 1), false);
    }
    Ok(())
}

/// A DLL's name and the null entries that end its tables.
#[inline]
fn visit_ends<const OVERLAY: bool, S: Sink + ?Sized>(
    dll: &DllPlan,
    width: u64,
    planned: usize,
    sink: &mut S,
) -> Checked<()> {
    let name: &[u8] = &dll.name;
    let Some(name_width) = name.len().checked_add(1) else { return Err(Fault::DllName) };
    let offset = checked_range(dll.name_rva_off, name_width, planned, "DLL name")?;
    sink.put(ValidatedWrite::Bytes(offset, name), false);
    if OVERLAY {
        sink.put(ValidatedWrite::Zero(offset + name.len(), 1), false);
        let end = bytes_for::<0>(dll.imports.len(), width)?;
        let lookup = checked_range(add(dll.ilt_off, end)?, width as usize, planned, "null thunk")?;
        sink.put(ValidatedWrite::Zero(lookup, width as usize), false);
        let address = checked_range(add(dll.iat_off, end)?, width as usize, planned, "null thunk")?;
        sink.put(ValidatedWrite::Zero(address, width as usize), true);
    }
    Ok(())
}

#[inline]
fn apply_validated_write(buf: &mut [u8], write: ValidatedWrite<'_>) {
    match write {
        ValidatedWrite::Zero(offset, length) => buf[offset..offset + length].fill(0),
        ValidatedWrite::U16(offset, value) => Le::put_at::<u16>(buf, offset, value),
        ValidatedWrite::U32(offset, value) => Le::put_at::<u32>(buf, offset, value),
        ValidatedWrite::U64(offset, value) => Le::put_at::<u64>(buf, offset, value),
        ValidatedWrite::Bytes(offset, bytes) => buf[offset..offset + bytes.len()].copy_from_slice(bytes),
    }
}

/// Overlay a planned import table onto an existing output section. This is
/// used for a mixed table, where traditional COFF contributions already
/// occupy the surrounding bytes.
pub fn write_into(idata: &Idata, rva: u64, buf: &mut [u8]) -> bald_error_core::Result<()> {
    write_into_inner(idata, rva, buf).map_err(broken)
}

fn write_into_inner(idata: &Idata, rva: u64, buf: &mut [u8]) -> Checked<()> {
    let planned = planned_size(idata)?;
    if buf.len() < planned {
        return Err(Fault::Buffer { length: buf.len(), planned });
    }
    // Mixed `.idata` may already contain traditional contributions, so mutate
    // only after every offset and RVA of the plan is known to fit.
    visit_overlay(idata, rva, planned, &mut Rehearsal)?;
    visit_overlay(idata, rva, planned, buf)
}
