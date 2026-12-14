//! Explain x86-64 constructor and destructor arrays. Derive their
//! address order from the ordered inputs, including grouped contributions.
//! Ordinary relocation checks then establish the exact pointer at every slot.
#![forbid(unsafe_code)]

pub mod crt;
pub mod ifunc;

use bald_validate_elf::{Elf, ReadError, Section, dynamic};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

type Id = (usize, usize);
type Placement = (Id, usize, u64);
const ARRAYS: [(&[u8], u32); 3] = [
    (b".preinit_array", elf::SHT_PREINIT_ARRAY),
    (b".init_array", elf::SHT_INIT_ARRAY),
    (b".fini_array", elf::SHT_FINI_ARRAY),
];
const RETAIN: u64 = elf::SHF_GNU_RETAIN as u64;

/// Winning array sections are GC roots. Their relocations retain hooks.
pub fn is_array(section: &Section<'_>) -> bool {
    ARRAYS.iter().any(|&(_, kind)| section.kind == kind)
}

/// Output sections accounted for here rather than by ordinary placement.
pub fn generated(name: &[u8]) -> bool {
    bald_validate_elf::is_identifier(name) || name == b".tm_clone_table" || ARRAYS.iter().any(|&(base, _)| name == base)
}

/// Bind loader hooks to the independently placed sections. Ordinary
/// field checks cover each array entry, including PIE runtime writes.
pub fn check_tags(image: &Elf<'_>, tags: &mut dynamic::Tags) -> Result<(), ReadError> {
    for (name, pointer, size) in [
        (b".init".as_slice(), elf::DT_INIT, None),
        (b".fini", elf::DT_FINI, None),
        (b".preinit_array", elf::DT_PREINIT_ARRAY, Some(elf::DT_PREINIT_ARRAYSZ)),
        (b".init_array", elf::DT_INIT_ARRAY, Some(elf::DT_INIT_ARRAYSZ)),
        (b".fini_array", elf::DT_FINI_ARRAY, Some(elf::DT_FINI_ARRAYSZ)),
    ] {
        let mut sections = image.sections.iter().filter(|s| s.name == name);
        let section = sections.next();
        if sections.next().is_some()
            || section.is_some_and(|s| s.size == 0 || s.flags & 2 == 0)
            || tags.take(pointer) != section.map(|s| s.addr)
            || size.is_some_and(|tag| tags.take(tag) != section.map(|s| s.size))
        {
            return Err(format!("wrong dynamic startup tags for {}", String::from_utf8_lossy(name)).into());
        }
    }
    Ok(())
}

fn priority(name: &[u8], base: &[u8]) -> Option<u32> {
    if name == base {
        // Unsuffixed sections follow even an explicit priority of 65535.
        return Some(65536);
    }
    if base == b".preinit_array" {
        return None;
    }
    let digits = name.strip_prefix(base)?.strip_prefix(b".")?;
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let number = digits.iter().try_fold(0u16, |n, d| n.checked_mul(10)?.checked_add(u16::from(d - b'0')))?;
    Some(u32::from(number))
}

#[derive(Clone, Copy)]
struct Contribution {
    id: Id,
    priority: u32,
    size: u64,
    align: u64,
    retain: bool,
}

fn inventory(objects: &[Elf<'_>], discarded: &BTreeSet<Id>) -> Result<[Vec<Contribution>; 3], ReadError> {
    let mut arrays = [Vec::new(), Vec::new(), Vec::new()];
    for (file, obj) in objects.iter().enumerate() {
        let mut offsets = BTreeMap::<usize, Vec<u64>>::new();
        for r in &obj.relas {
            if obj.sections.get(r.section).is_some_and(is_array) {
                if r.kind != elf::R_X86_64_64 || r.symbol == 0 {
                    return Err(ReadError::Unsupported("expected a relocated 64-bit hook pointer".into()));
                }
                offsets.entry(r.section).or_default().push(r.offset);
            }
        }
        for (index, s) in obj.sections.iter().enumerate() {
            let Some(phase) = ARRAYS.iter().position(|&(_, kind)| kind == s.kind) else { continue };
            let id = (file, index);
            let priority = priority(s.name, ARRAYS[phase].0)
                .ok_or_else(|| ReadError::Unsupported(format!("startup section name or priority at {id:?}")))?;
            if s.flags & !(RETAIN | u64::from(elf::SHF_GROUP)) != 3
                || s.size == 0
                || !s.size.is_multiple_of(8)
                || s.size != s.data.len() as u64
                || !matches!(s.align, 1 | 2 | 4 | 8)
                || !matches!(s.entsize, 0 | 8)
                || s.info != 0
                || s.link != 0
            {
                return Err(ReadError::Unsupported(format!("invalid startup section {id:?}")));
            }
            // Clang leaves sh_entsize zero, but all slots must still be
            // covered exactly once. RELA rows may occur in any order.
            let mut fields = offsets.remove(&index).unwrap_or_default();
            fields.sort_unstable();
            if fields.len() as u64 != s.size / 8 || fields.iter().enumerate().any(|(i, &v)| v != i as u64 * 8) {
                return Err(ReadError::Unsupported(format!("expected one relocation per startup slot at {id:?}")));
            }
            if !discarded.contains(&id) {
                arrays[phase].push(Contribution {
                    id,
                    priority,
                    size: s.size,
                    align: s.align,
                    retain: s.flags & RETAIN != 0,
                });
            }
        }
    }
    Ok(arrays)
}

// Shared objects reaching startup validation have already passed the
// dedicated hosted mapping check. No executable can have a null entry.
fn hosted(image: &Elf<'_>) -> bool {
    dynamic::is_client(image) || image.kind == elf::ET_DYN && image.entry == 0
}

/// The discarded set here contains COMDAT losers only. Every surviving
/// input array must be accounted for even when GC is enabled. Return
/// (input ID, output section, address) for the ordinary field checker.
pub fn locate(objects: &[Elf<'_>], image: &Elf<'_>, discarded: &BTreeSet<Id>) -> Result<Vec<Placement>, ReadError> {
    if hosted(image) {
        // Only the default .init/.fini entry convention is supported.
        // Rule out a displaced _init or _fini even in a stripped client.
        for (symbol, section) in [(b"_init", b".init"), (b"_fini", b".fini")] {
            let first = objects.iter().enumerate().find_map(|(file, obj)| {
                obj.sections
                    .iter()
                    .enumerate()
                    .find(|&(i, s)| s.name == section && s.size != 0 && !discarded.contains(&(file, i)))
                    .map(|(i, _)| (file, i))
            });
            let mut labels = objects.iter().enumerate().flat_map(|(file, obj)| {
                obj.symbols
                    .iter()
                    .filter(move |s| s.name == symbol && s.bind != 0 && s.section != 0)
                    .map(move |s| (file, s))
            });
            if labels.next().is_some_and(|(file, s)| Some((file, s.section)) != first || s.value != 0)
                || labels.next().is_some()
            {
                return Err(ReadError::Unsupported("nondefault dynamic startup entry".into()));
            }
        }
    }
    let arrays = inventory(objects, discarded)?;
    let mut placements = Vec::new();
    let mut previous_end = None;
    for ((name, kind), mut parts) in ARRAYS.into_iter().zip(arrays) {
        let mut outputs = image.sections.iter().enumerate().filter(|(_, s)| s.name == name || s.kind == kind);
        let Some((index, output)) = outputs.next() else {
            if parts.is_empty() {
                continue;
            }
            return Err(format!("missing {}", String::from_utf8_lossy(name)).into());
        };
        if image.kind != elf::ET_EXEC && !hosted(image) {
            return Err(ReadError::Unsupported("startup arrays require an executable".into()));
        }
        if parts.is_empty()
            || outputs.next().is_some()
            || output.kind != kind
            || output.name != name
            || output.flags & !RETAIN != 3
            || output.flags & RETAIN != 0 && !parts.iter().any(|p| p.retain)
            || output.entsize != 8
            || output.info != 0
            || output.link != 0
            || output.size != output.data.len() as u64
            || !output.addr.is_multiple_of(8)
            || parts.iter().any(|p| p.align > output.align)
            || previous_end.is_some_and(|end| end != output.addr)
        {
            return Err(format!("wrong output metadata or order for {}", String::from_utf8_lossy(name)).into());
        }
        // Both arrays are stored in ascending priority order. A runtime
        // traverses .fini_array in reverse. Preserve object and section
        // order for ties, including the unsuffixed tail.
        parts.sort_by_key(|p| p.priority);
        let mut cursor = output.addr;
        for part in parts {
            placements.push((part.id, index, cursor));
            cursor = cursor.checked_add(part.size).ok_or("startup address overflow")?;
        }
        if cursor - output.addr != output.size {
            return Err(format!("wrong {} extent", String::from_utf8_lossy(name)).into());
        }
        previous_end = Some(cursor);
        let text = image
            .sections
            .iter()
            .find(|s| s.name == b".text" && s.flags & !RETAIN == 6)
            .ok_or("missing startup code")?;
        for entry in output.data.as_chunks::<8>().0 {
            let addr = u64::from_le_bytes(*entry);
            if addr < text.addr || addr - text.addr >= text.size {
                return Err(format!("startup pointer outside .text at {addr:#x}").into());
            }
        }
    }
    Ok(placements)
}

/// Bounds of startup arrays, read-only registries and mapped headers.
pub fn is_boundary(name: &[u8]) -> bool {
    registry_name(name).is_some() || startup_boundary(name)
}

pub fn is_data_limit(name: &[u8]) -> bool {
    matches!(name, b"_edata" | b"__bss_start" | b"_end")
}

pub fn registry_name(name: &[u8]) -> Option<&[u8]> {
    let section = name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_"))?;
    bald_validate_elf::is_identifier(section).then_some(section)
}

fn startup_boundary(name: &[u8]) -> bool {
    boundary(name).is_some() || ifunc::boundary(name) || name == b"__ehdr_start"
}

fn boundary(name: &[u8]) -> Option<(usize, bool)> {
    let name = name.strip_prefix(b"__")?;
    let (family, end) = match name.strip_suffix(b"_start") {
        Some(family) => (family, false),
        None => (name.strip_suffix(b"_end")?, true),
    };
    ARRAYS.iter().position(|&(base, _)| family == &base[1..]).map(|index| (index, end))
}

struct Bound {
    value: u64,
    section: usize,
    alternate: Option<usize>,
}

fn bound(
    image: &Elf<'_>,
    driver: Option<bald_validate_invocation::Driver>,
    phase: usize,
    end: bool,
) -> Result<Bound, ReadError> {
    use bald_validate_invocation::Driver;
    let sections = || image.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0 && s.size != 0);
    let arrays = ARRAYS.map(|(name, _)| sections().find(|(_, s)| s.name == name));
    if let Some((section, s)) = arrays[phase] {
        let value = s.addr.checked_add(if end { s.size } else { 0 }).ok_or("startup boundary overflow")?;
        return Ok(Bound { value, section, alternate: None });
    }
    // A missing array has coincident bounds. In LLD mode Bald attaches
    // them to .text at the image base. GNU mode follows script order.
    if driver == Some(Driver::Lld) {
        let section = sections().find(|(_, s)| s.name == b".text").ok_or("missing .text")?.0;
        let load =
            image.segments.iter().find(|p| p.kind == elf::PT_LOAD && p.offset == 0).ok_or("missing header load")?;
        return Ok(Bound { value: load.vaddr, section, alternate: None });
    }
    if let Some(&(section, next)) = arrays[phase + 1..].iter().flatten().next() {
        return Ok(Bound { value: next.addr, section, alternate: None });
    }
    let writable = sections().filter(|(_, s)| s.flags & 1 != 0 && !is_array(s)).min_by_key(|(_, s)| s.addr);
    if let Some(&(section, prev)) = arrays[..phase].iter().flatten().next_back() {
        let value = prev.addr.checked_add(prev.size).ok_or("startup boundary overflow")?;
        // GNU ld may label the next section if it shares this address.
        let alternate = writable.filter(|(_, next)| driver.is_none() && next.addr == value).map(|(i, _)| i);
        return Ok(Bound { value, section, alternate });
    }
    let (last, ro) = sections().filter(|(_, s)| s.flags & 1 == 0).max_by_key(|(_, s)| s.addr).ok_or("missing code")?;
    if let Some((section, rw)) = writable {
        let alternate = (driver.is_none() && rw.kind == elf::SHT_NOBITS).then_some(last);
        return Ok(Bound { value: rw.addr, section, alternate });
    }
    let value =
        ro.addr.checked_add(ro.size).and_then(|v| v.checked_next_multiple_of(4096)).ok_or("startup page overflow")?;
    Ok(Bound { value, section: usize::from(elf::SHN_ABS), alternate: driver.is_none().then_some(last) })
}

// __ehdr_start addresses the mapped ELF header. Its section index is
// the first allocated section, which may begin well after the header.
fn header(image: &Elf<'_>) -> Result<Bound, ReadError> {
    let load = image
        .segments
        .iter()
        .find(|p| p.kind == elf::PT_LOAD && p.offset == 0 && p.filesz >= 64)
        .ok_or("missing ELF header mapping")?;
    let (section, _) = image
        .sections
        .iter()
        .enumerate()
        .filter(|(_, s)| s.flags & 2 != 0 && s.size != 0)
        .min_by_key(|(_, s)| s.addr)
        .ok_or("missing ELF header anchor")?;
    Ok(Bound { section, value: load.vaddr, alternate: None })
}

/// Resolve requested symbols from already checked mappings and placements.
/// Never use the output symbol table to choose a relocation target.
pub fn boundaries<'a>(
    objects: &[Elf<'a>],
    image: &Elf<'_>,
    driver: Option<bald_validate_invocation::Driver>,
    stripped: bool,
) -> Result<BTreeMap<&'a [u8], u64>, ReadError> {
    let mut expected = BTreeMap::new();
    for symbol in objects.iter().flat_map(|obj| &obj.symbols) {
        if !startup_boundary(symbol.name) {
            continue;
        }
        if image.kind != elf::ET_EXEC && !dynamic::is_client(image)
            || dynamic::is_client(image) && ifunc::boundary(symbol.name)
            || !matches!(symbol.bind, elf::STB_GLOBAL | elf::STB_WEAK)
            || !matches!(symbol.vis, elf::STV_DEFAULT | elf::STV_HIDDEN)
            || (symbol.section, symbol.kind, symbol.value, symbol.size) != (0, 0, 0, 0)
        {
            return Err(ReadError::Unsupported("expected an undefined startup boundary".into()));
        }
        if let std::collections::btree_map::Entry::Vacant(entry) = expected.entry(symbol.name) {
            entry.insert(match boundary(symbol.name) {
                Some((phase, end)) => bound(image, driver, phase, end)?,
                None if symbol.name == b"__ehdr_start" => header(image)?,
                None => ifunc::bound(image, symbol.name)?,
            });
        }
    }
    let mut seen = BTreeSet::new();
    let visibility =
        if driver == Some(bald_validate_invocation::Driver::Lld) { elf::STV_HIDDEN } else { elf::STV_DEFAULT };
    for s in image.symbols.iter().filter(|s| startup_boundary(s.name)) {
        let mark = expected.get(s.name).ok_or("unrequested startup boundary")?;
        if stripped
            || !seen.insert(s.name)
            || (s.bind, s.kind, s.vis, s.size, s.value) != (0, 0, visibility, 0, mark.value)
            || (s.section != mark.section && Some(s.section) != mark.alternate)
        {
            return Err(format!("invalid output boundary {}", String::from_utf8_lossy(s.name)).into());
        }
    }
    if !stripped && seen.len() != expected.len() {
        return Err("missing startup boundary".into());
    }
    Ok(expected.into_iter().map(|(name, mark)| (name, mark.value)).collect())
}

/// Check the result of the selected objects' GNU stack declarations,
/// including those whose code does not survive GC. Without captured argv
/// an image may follow either supported driver convention.
pub fn check_stack(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    driver: Option<bald_validate_invocation::Driver>,
    execstack: Option<bool>,
) -> Result<(), ReadError> {
    stack_policy(objects, image, driver, execstack, false)
}

pub fn stack_policy(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    driver: Option<bald_validate_invocation::Driver>,
    execstack: Option<bool>,
    retained: bool,
) -> Result<(), ReadError> {
    use bald_validate_invocation::Driver;
    let mut marked = 0;
    let mut executable = false;
    for (file, obj) in objects.iter().enumerate() {
        let mut notes = obj.sections.iter().enumerate().filter(|(_, s)| s.name == b".note.GNU-stack");
        let Some((index, s)) = notes.next() else { continue };
        if notes.next().is_some()
            || s.kind != elf::SHT_PROGBITS
            || s.flags & !u64::from(elf::SHF_EXECINSTR) != 0
            || s.size != 0
            || s.entsize != 0
            || s.link != 0
            || s.info != 0
            || obj.relas.iter().any(|r| r.section == index)
        {
            return Err(ReadError::Unsupported(format!("input {file}: malformed .note.GNU-stack")));
        }
        marked += 1;
        executable |= s.flags != 0;
    }
    let mut stacks = image.segments.iter().filter(|p| p.kind == elf::PT_GNU_STACK);
    let actual = match stacks.next() {
        None => None,
        Some(p) if p.offset == 0 && p.vaddr == 0 && p.filesz == 0 && p.memsz == 0 => Some((p.flags, p.align)),
        Some(_) => return Err("invalid PT_GNU_STACK extent".into()),
    };
    // GNU ld --emit-relocs can retain the empty marker in ET_EXEC.
    let mut markers = image.sections.iter().filter(|s| s.name == b".note.GNU-stack");
    if stacks.next().is_some()
        || markers.next().is_some_and(|s| {
            !retained
                || marked == 0
                || executable
                || execstack == Some(true)
                || (s.kind, s.flags, s.size, s.align, s.entsize, s.link, s.info) != (1, 0, 0, 1, 0, 0, 0)
                || markers.next().is_some()
        })
    {
        return Err("duplicate or unconsumed GNU stack declaration".into());
    }
    let flags = |exec: bool| elf::PF_R | elf::PF_W | if exec { elf::PF_X } else { 0 };
    // Bald's GNU mode uses a missing marker to request execution when
    // mixed with marked inputs. With no markers it omits the header.
    let gnu = execstack.or((marked != 0).then_some(executable || marked < objects.len()));
    let gnu_ok = actual == gnu.map(|exec| (flags(exec), 16));
    // LLD mode always emits a stack header. If an input explicitly
    // requests execution, Bald requires -z execstack to link it.
    let lld_ok = (!executable || execstack == Some(true)) && actual == Some((flags(execstack.unwrap_or(false)), 0));
    // Recent GNU ld can default unmarked inputs to a non-executable
    // stack instead. This alternative never applies to captured argv.
    let modern_gnu = execstack.is_none() && marked != 0 && actual == Some((flags(executable), 16));
    let valid = match driver {
        Some(Driver::Gnu) => gnu_ok,
        Some(Driver::Lld) => lld_ok,
        None => gnu_ok || lld_ok || modern_gnu,
    };
    if !valid {
        return Err("PT_GNU_STACK disagrees with inputs or selected stack policy".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::priority;

    #[test]
    fn priorities_are_decimal_and_default_follows_all_explicit_values() {
        let init = |name| priority(name, b".init_array");
        assert_eq!(init(b".init_array"), Some(65536));
        assert_eq!(init(b".init_array.65535"), Some(65535));
        assert_eq!(init(b".init_array.00000"), Some(0));
        assert_eq!(init(b".init_array.00101"), Some(101));
        assert_eq!(init(b".init_array.101"), Some(101));
        for bad in [b"".as_slice(), b"+2", b"42a", b"2.3", b"65536", b"10000000000", b"\xff"] {
            assert_eq!(priority(&[b".init_array.", bad].concat(), b".init_array"), None);
        }
        assert_eq!(priority(b".preinit_array.1", b".preinit_array"), None);
        assert_eq!(priority(b".init_array.1", b".fini_array"), None);
    }
}
