//! Synthesis of the PE export table (`.edata`) for DLL output. Exports come
//! from `/EXPORT:` directives in the objects' `.drectve` sections (what
//! `__declspec(dllexport)` produces).

use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::Diagnostic;
use bald_error_core::ErrorKind;
use bstr::{BString, ByteSlice};
use std::sync::Arc;

type DiagnosticResult<T> = std::result::Result<T, Diagnostic>;

#[cold]
fn malformed(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorKind::InvalidInput, message)
}

#[cold]
fn invariant(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorKind::InternalInvariant, message)
}

/// The offset past a NUL-terminated `text` placed at `offset`.
fn after_string(offset: u64, text: &[u8]) -> DiagnosticResult<u64> {
    let end = offset.checked_add(text.len() as u64).and_then(|end| end.checked_add(1));
    end.ok_or_else(|| malformed("PE export-table layout overflows u64"))
}
use rustc_hash::FxHashMap;

pub struct Entry {
    /// The name the name table lists.
    pub name: BString,
    /// The key of the export's RVA in `write`'s map, when not `name`
    /// (and the export does not forward).
    pub target: Option<BString>,
    pub ordinal: u16,
    pub noname: bool,
    pub forwarder: Option<BString>,
}

#[derive(Debug)]
struct NamePlan<N> {
    name: N,
    name_off: u64,
    ordinal_index: u16,
}

#[derive(Clone, Debug)]
struct FunctionPlan<N> {
    name: N,
    destination: Destination,
}
#[derive(Clone, Debug)]
enum Destination {
    Local(Option<Box<[u8]>>),
    Forward { name: BString, offset: u64 },
}

type Name = Arc<[u8]>;
/// A row of the address table. A hole of a sparse ordinal range is `None`.
type Row = Option<FunctionPlan<Name>>;

/// The offset layout of a planned `.edata`, RVA-independent until `write`.
/// `N` holds an export's name.
#[derive(Debug)]
pub struct Edata<N = Arc<[u8]>> {
    pub size: u64,
    dir_off: u64,
    eat_off: u64,
    nameptr_off: u64,
    ord_off: u64,
    base_ordinal: u16,
    /// One public name per occupied EAT slot; holes in a sparse explicit
    /// ordinal range remain `None` and serialize as zero RVAs.
    functions: Vec<Option<FunctionPlan<N>>>,
    /// Named exports only, sorted for the loader's binary search. NONAME
    /// exports still occupy `functions` but deliberately do not appear here.
    names: Vec<NamePlan<N>>,
    dllname_off: u64,
    dllname: BString,
}

impl Edata {
    /// The offset of an ordinal's export-address-table cell.
    pub fn cell_offset(&self, ordinal: u16) -> Option<u64> {
        let index = ordinal.checked_sub(self.base_ordinal)?;
        (usize::from(index) < self.functions.len()).then(|| self.eat_off + u64::from(index) * 4)
    }

    /// Look up the RVA of each export by what `key` gives for the name the
    /// table lists (an ARM64EC export's thunk), when it is not a forwarder.
    pub fn rekey(&mut self, key: impl Fn(&[u8]) -> Option<Box<[u8]>>) {
        for function in self.functions.iter_mut().flatten() {
            if let Destination::Local(target) = &mut function.destination
                && let Some(key) = key(&function.name)
            {
                *target = Some(key);
            }
        }
    }
}

/// Plan `.edata`: a possibly sparse export-address table covering the lowest
/// through highest ordinal, followed by the lexically sorted name tables and
/// their strings.
pub fn plan(exports: &[Entry], dll_name: impl AsRef<[u8]>) -> bald_error_core::Result<Edata> {
    plan_with::<false>(exports, dll_name)
}

/// [`plan`], letting the name table list a name more than once when
/// `duplicate_names`, as GNU ld lists a `.def` file's `name == other`
/// beside an export of `other`.
pub fn plan_with<const DUPLICATE_NAMES: bool>(
    exports: &[Entry],
    dll_name: impl AsRef<[u8]>,
) -> bald_error_core::Result<Edata> {
    let dll_name = dll_name.as_ref();
    validate_strings(exports, dll_name)
        .and_then(|()| plan_inner::<false>(exports, dll_name, DUPLICATE_NAMES))
        .map_err(|diagnostic| bald_error::categorize(ErrorKind::InvalidInput, diagnostic))
}

/// LLD places the DLL name immediately after IMAGE_EXPORT_DIRECTORY.
pub fn plan_lld(exports: &[Entry], dll_name: impl AsRef<[u8]>) -> bald_error_core::Result<Edata> {
    let dll_name = dll_name.as_ref();
    validate_strings(exports, dll_name)
        .and_then(|()| plan_inner::<true>(exports, dll_name, false))
        .map_err(|diagnostic| bald_error::categorize(ErrorKind::InvalidInput, diagnostic))
}

// Validate borrowed source strings once, before the allocation/copy loops.
#[inline(never)]
fn validate_strings(exports: &[Entry], dll_name: &[u8]) -> DiagnosticResult<()> {
    let invalid = |text: &[u8]| text.is_empty() || text.contains(&0);
    if invalid(dll_name)
        || exports.iter().any(|entry| invalid(&entry.name) || entry.forwarder.as_ref().is_some_and(|s| invalid(s)))
    {
        return Err(malformed("PE export-table strings must be nonempty and NUL-free"));
    }
    Ok(())
}

fn plan_inner<const DLL_FIRST: bool>(
    exports: &[Entry],
    dll_name: &[u8],
    duplicate_names: bool,
) -> DiagnosticResult<Edata> {
    let (base_ordinal, function_count) = ordinal_range(exports);
    let mut functions = functions_by_ordinal(exports, base_ordinal, function_count)?;

    let mut named: Vec<&Entry> = exports.iter().filter(|entry| !entry.noname).collect();
    named.sort_by(|a, b| a.name.cmp(&b.name));
    refuse_repeats(&named, duplicate_names)?;

    // Ordinals are distinct u16s, so neither count exceeds 65536 and the
    // tables cannot overflow. Every table size is even: the strings that
    // follow need no alignment.
    let dir_off = 0u64;
    let eat_off = address_table_offset::<DLL_FIRST>(dll_name)?;
    let nameptr_off = eat_off + 4 * function_count as u64;
    let ord_off = nameptr_off + 4 * named.len() as u64;
    let strings = ord_off + 2 * named.len() as u64;
    let (names, forwarders) = place_names(&named, &functions, base_ordinal, strings)?;
    let end = place_forwarders(&mut functions, forwarders)?;
    let (dllname_off, size) = place_dll_name::<DLL_FIRST>(end, dll_name)?;

    Ok(Edata {
        size,
        dir_off,
        eat_off,
        nameptr_off,
        ord_off,
        base_ordinal,
        functions,
        names,
        dllname_off,
        dllname: dll_name.into(),
    })
}

fn refuse_repeats(named: &[&Entry], allowed: bool) -> DiagnosticResult<()> {
    if allowed {
        return Ok(());
    }
    if named.windows(2).any(|pair| pair[0].name == pair[1].name) {
        return Err(malformed("duplicate PE export name"));
    }
    Ok(())
}

/// The address table follows the 40-byte directory, or LLD's DLL name after that.
fn address_table_offset<const DLL_FIRST: bool>(dll_name: &[u8]) -> DiagnosticResult<u64> {
    if DLL_FIRST { after_string(40, dll_name) } else { Ok(40) }
}

/// Where the DLL name goes, and the size of the table, whose other strings end at `end`.
fn place_dll_name<const DLL_FIRST: bool>(end: u64, dll_name: &[u8]) -> DiagnosticResult<(u64, u64)> {
    if DLL_FIRST {
        return Ok((40, end));
    }
    Ok((end, after_string(end, dll_name)?))
}

/// The lowest ordinal, and how many the address table covers from there on.
fn ordinal_range(exports: &[Entry]) -> (u16, usize) {
    if exports.is_empty() {
        return (1, 0);
    }
    let (mut base, mut last) = (u16::MAX, 0);
    for entry in exports {
        base = base.min(entry.ordinal);
        last = last.max(entry.ordinal);
    }
    (base, usize::from(last - base) + 1)
}

/// The address table's rows, without the offsets of forwarders.
fn functions_by_ordinal(exports: &[Entry], base_ordinal: u16, count: usize) -> DiagnosticResult<Vec<Row>> {
    let mut functions = vec![None; count];
    for entry in exports {
        let index = usize::from(entry.ordinal - base_ordinal);
        if functions[index].is_some() {
            return Err(repeated_ordinal(entry.ordinal));
        }
        functions[index] = Some(FunctionPlan {
            name: Arc::from(entry.name.as_slice()),
            destination: match &entry.forwarder {
                Some(name) => Destination::Forward { name: name.clone(), offset: 0 },
                None => Destination::Local(entry.target.as_ref().map(|s| Box::from(s.as_slice()))),
            },
        });
    }
    Ok(functions)
}

#[cold]
fn repeated_ordinal(ordinal: u16) -> Diagnostic {
    malformed(format!("duplicate PE export ordinal {ordinal}"))
}

/// The name table's rows, with their strings from `cur` on, and the offset past those.
fn place_names(
    named: &[&Entry],
    functions: &[Row],
    base_ordinal: u16,
    mut cur: u64,
) -> DiagnosticResult<(Vec<NamePlan<Name>>, u64)> {
    let mut names = Vec::new();
    for entry in named {
        let ordinal_index = entry.ordinal - base_ordinal;
        names.push(NamePlan {
            // The address and name tables own the same immutable string.
            name: Arc::clone(&functions[usize::from(ordinal_index)].as_ref().unwrap().name),
            name_off: cur,
            ordinal_index,
        });
        cur = after_string(cur, &entry.name)?;
    }
    Ok((names, cur))
}

/// Put the forwarders' strings from `cur` on, and return the offset past them.
/// Forwarder RVAs are recognized because they point back inside the export
/// directory's advertised byte range. Keep every destination string in
/// this same synthesized section and remember its section-relative offset.
fn place_forwarders(functions: &mut [Row], mut cur: u64) -> DiagnosticResult<u64> {
    for function in functions {
        if let Some(FunctionPlan { destination: Destination::Forward { name, offset }, .. }) = function {
            *offset = cur;
            cur = after_string(cur, name)?;
        }
    }
    Ok(cur)
}

/// Serialize `.edata` at image RVA `rva`; `rva_of` gives each export's
/// target's RVA.
pub fn write(ed: &Edata, rva: u64, rva_of: &FxHashMap<BString, u64>) -> bald_error_core::Result<Vec<u8>> {
    write_inner(ed, rva, rva_of).map_err(|diagnostic| bald_error::categorize(ErrorKind::InternalInvariant, diagnostic))
}

fn write_inner(ed: &Edata, rva: u64, rva_of: &FxHashMap<BString, u64>) -> DiagnosticResult<Vec<u8>> {
    encode(ed, rva, &addresses(ed, rva_of)?).map_err(Diagnostic::from)
}

/// The RVA of each address-table row's target, zero for a hole or a forwarder.
fn addresses(ed: &Edata, rva_of: &FxHashMap<BString, u64>) -> DiagnosticResult<Vec<u32>> {
    let mut addresses = Vec::with_capacity(ed.functions.len());
    for function in &ed.functions {
        let address = match function {
            Some(FunctionPlan { name, destination: Destination::Local(target) }) => {
                address(name, target.as_deref(), rva_of)?
            }
            _ => 0,
        };
        addresses.push(address);
    }
    Ok(addresses)
}

fn address(name: &[u8], target: Option<&[u8]>, rva_of: &FxHashMap<BString, u64>) -> DiagnosticResult<u32> {
    let Some(&rva) = rva_of.get(target.unwrap_or(name).as_bstr()) else {
        return Err(unresolved(name));
    };
    u32::try_from(rva).map_err(|_| far(name))
}

#[cold]
fn unresolved(name: &[u8]) -> Diagnostic {
    invariant(format!("PE export `{}` has no resolved target RVA", name.as_bstr()))
}

#[cold]
fn far(name: &[u8]) -> Diagnostic {
    invariant(format!("PE export `{}` target RVA exceeds u32", name.as_bstr()))
}

/// Why a planned table cannot be encoded. Only [`Diagnostic::from`] formats
/// it, which leaves [`encode`] to the proof in `verification/aeneas`.
#[derive(Clone, Copy)]
enum Fault {
    Functions,
    Names,
    Size(u64),
    Offset(&'static str, u64),
    Range(&'static str),
    End { field: &'static str, start: usize, end: usize, size: usize },
    Address(&'static str),
    Rva(&'static str, u64),
}

impl From<Fault> for Diagnostic {
    #[cold]
    fn from(fault: Fault) -> Self {
        invariant(match fault {
            Fault::Functions => "PE export count exceeds u32".to_string(),
            Fault::Names => "PE named-export count exceeds u32".to_string(),
            Fault::Size(size) => format!("PE export-table size {size:#x} exceeds usize"),
            Fault::Offset(field, offset) => format!("PE export {field} offset {offset:#x} exceeds usize"),
            Fault::Range(field) => format!("PE export {field} range overflows usize"),
            Fault::End { field, start, end, size } => {
                format!("PE export {field} range {start:#x}..{end:#x} exceeds the {size:#x}-byte table")
            }
            Fault::Address(field) => format!("PE export {field} RVA overflows u64"),
            Fault::Rva(field, value) => format!("PE export {field} RVA {value:#x} exceeds u32"),
        })
    }
}

/// The start of a field, if its `width` bytes are inside a table of `size` bytes.
fn range(offset: u64, width: usize, size: usize, field: &'static str) -> Result<usize, Fault> {
    let Ok(start) = usize::try_from(offset) else { return Err(Fault::Offset(field, offset)) };
    let Some(end) = start.checked_add(width) else { return Err(Fault::Range(field)) };
    if end > size {
        return Err(Fault::End { field, start, end, size });
    }
    Ok(start)
}

/// The start of a table of `count` rows of `width` bytes.
fn rows(offset: u64, count: usize, width: usize, size: usize, field: &'static str) -> Result<usize, Fault> {
    let Some(width) = count.checked_mul(width) else { return Err(Fault::Range(field)) };
    range(offset, width, size, field)
}

fn encoded_rva(rva: u64, offset: u64, field: &'static str) -> Result<u32, Fault> {
    let Some(value) = rva.checked_add(offset) else { return Err(Fault::Address(field)) };
    let Ok(encoded) = u32::try_from(value) else { return Err(Fault::Rva(field, value)) };
    Ok(encoded)
}

/// Write `text`. The table is zeroed, so the byte after it ends it.
fn put_string(buf: &mut [u8], offset: u64, text: &[u8], field: &'static str) -> Result<(), Fault> {
    let Some(width) = text.len().checked_add(1) else { return Err(Fault::Range(field)) };
    let at = range(offset, width, buf.len(), field)?;
    buf[at..at + text.len()].copy_from_slice(text);
    Ok(())
}

/// Serialize the table. `addresses` has the RVA of each function that is
/// neither a hole nor a forwarder.
fn encode<N: AsRef<[u8]>>(ed: &Edata<N>, rva: u64, addresses: &[u32]) -> Result<Vec<u8>, Fault> {
    let Ok(function_count) = u32::try_from(ed.functions.len()) else { return Err(Fault::Functions) };
    let Ok(name_count) = u32::try_from(ed.names.len()) else { return Err(Fault::Names) };
    let Ok(size) = usize::try_from(ed.size) else { return Err(Fault::Size(ed.size)) };

    let directory = range(ed.dir_off, 40, size, "directory")?;
    let dllname_rva = encoded_rva(rva, ed.dllname_off, "DLL name")?;
    let eat_rva = encoded_rva(rva, ed.eat_off, "address table")?;
    let nameptr_rva = encoded_rva(rva, ed.nameptr_off, "name-pointer table")?;
    let ordinal_rva = encoded_rva(rva, ed.ord_off, "ordinal table")?;
    let eat = rows(ed.eat_off, ed.functions.len(), 4, size, "address table")?;
    let nameptr = rows(ed.nameptr_off, ed.names.len(), 4, size, "name-pointer table")?;
    let ordinal = rows(ed.ord_off, ed.names.len(), 2, size, "ordinal table")?;

    let mut buf = vec![0u8; size];
    // IMAGE_EXPORT_DIRECTORY.
    Le::put_at::<u32>(&mut buf[..], directory + 12, dllname_rva); // Name
    Le::put_at::<u32>(&mut buf[..], directory + 16, u32::from(ed.base_ordinal)); // Base ordinal
    Le::put_at::<u32>(&mut buf[..], directory + 20, function_count); // NumberOfFunctions
    Le::put_at::<u32>(&mut buf[..], directory + 24, name_count); // NumberOfNames
    Le::put_at::<u32>(&mut buf[..], directory + 28, eat_rva); // AddressOfFunctions
    Le::put_at::<u32>(&mut buf[..], directory + 32, nameptr_rva); // AddressOfNames
    Le::put_at::<u32>(&mut buf[..], directory + 36, ordinal_rva); // AddressOfNameOrdinals

    for (i, function) in ed.functions.iter().enumerate() {
        let value = match function {
            Some(FunctionPlan { destination: Destination::Forward { name, offset }, .. }) => {
                put_string(&mut buf, *offset, name, "forwarder")?;
                encoded_rva(rva, *offset, "forwarder")?
            }
            Some(FunctionPlan { destination: Destination::Local(_), .. }) => addresses[i],
            None => 0,
        };
        Le::put_at::<u32>(&mut buf[..], eat + i * 4, value);
    }
    for (i, name) in ed.names.iter().enumerate() {
        Le::put_at::<u32>(&mut buf[..], nameptr + i * 4, encoded_rva(rva, name.name_off, "name")?);
        Le::put_at::<u16>(&mut buf[..], ordinal + i * 2, name.ordinal_index);
        put_string(&mut buf, name.name_off, name.name.as_ref(), "name")?;
    }
    put_string(&mut buf, ed.dllname_off, &ed.dllname, "DLL name")?;
    Ok(buf)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entries() -> Vec<Entry> {
        vec![
            Entry { name: BString::from("answer"), target: None, ordinal: 2, noname: false, forwarder: None },
            Entry {
                name: "forwarded".to_string().into(),
                target: None,
                ordinal: 4,
                noname: false,
                forwarder: Some("other.target".to_string().into()),
            },
        ]
    }

    #[test]
    fn writes_sparse_local_and_forwarded_exports() {
        let plan = plan(&entries(), "sample.dll").unwrap();
        let mut rvas = FxHashMap::default();
        rvas.insert(BString::from("answer"), 0x2000);
        let bytes = write(&plan, 0x3000, &rvas).unwrap();
        let get32 = |offset: usize| Le::get_at::<u32>(&bytes, offset);

        assert_eq!(get32(16), 2, "base ordinal");
        assert_eq!(get32(20), 3, "sparse EAT covers ordinals 2 through 4");
        assert_eq!(get32(24), 2, "both exports are named");
        let eat = usize::try_from(plan.eat_off).unwrap();
        assert_eq!(get32(eat), 0x2000);
        assert_eq!(get32(eat + 4), 0, "ordinal 3 remains a hole");
        assert_eq!(
            get32(eat + 8),
            0x3000
                + u32::try_from(match &plan.functions[2].as_ref().unwrap().destination {
                    super::Destination::Forward { offset, .. } => *offset,
                    super::Destination::Local(_) => panic!(),
                })
                .unwrap()
        );
    }

    #[test]
    fn missing_or_oversized_target_rvas_are_errors() {
        let plan = plan(&entries(), "sample.dll").unwrap();
        let error = write(&plan, 0x3000, &FxHashMap::default()).unwrap_err();
        assert!(error.to_string().contains("no resolved target RVA"), "{error}");

        let mut rvas = FxHashMap::default();
        rvas.insert(BString::from("answer"), u64::from(u32::MAX) + 1);
        let error = write(&plan, 0x3000, &rvas).unwrap_err();
        assert!(error.to_string().contains("target RVA"), "{error}");
    }

    #[test]
    fn table_rvas_must_fit_pe_fields() {
        let plan = plan(&entries(), "sample.dll").unwrap();
        let mut rvas = FxHashMap::default();
        rvas.insert(BString::from("answer"), 0x2000);
        let error = write(&plan, u64::from(u32::MAX), &rvas).unwrap_err();
        assert!(error.to_string().contains("exceeds u32"), "{error}");
    }

    #[test]
    fn noname_exports_stay_out_of_the_name_tables() {
        let plan = plan(
            &[Entry {
                name: "ordinal_only".to_string().into(),
                target: None,
                ordinal: 7,
                noname: true,
                forwarder: None,
            }],
            "sample.dll",
        )
        .unwrap();
        let mut rvas = FxHashMap::default();
        rvas.insert(BString::from("ordinal_only"), 0x2000);
        let bytes = write(&plan, 0x3000, &rvas).unwrap();
        assert_eq!(Le::get_at::<u32>(&bytes, 24), 0);
    }

    #[test]
    fn duplicate_ordinals_are_rejected_during_planning() {
        let entries = [
            Entry { name: "first".to_string().into(), target: None, ordinal: 4, noname: false, forwarder: None },
            Entry { name: "second".to_string().into(), target: None, ordinal: 4, noname: false, forwarder: None },
        ];
        let error = plan(&entries, "sample.dll").err().unwrap();
        assert!(error.to_string().contains("duplicate PE export ordinal 4"), "{error}");
    }
}
