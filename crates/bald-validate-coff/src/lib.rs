//! AMD64 COFF objects and archive members. All offsets, field widths, addends and symbol
//! identities come from the objects, before looking at the linked image.
pub mod archive;
mod codeview;
pub mod implib;
mod optimize;
use anyhow::{Context, Result, bail, ensure};
use bald_validate_coff_policy::Defaults;
use object::pe;
use object::read::coff::{CoffFile, ImageSymbol};
use object::{LittleEndian as LE, Object, ObjectSection, SectionFlags};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Id(pub usize, pub usize); // object ordinal, one-based section index

#[derive(Clone, Copy, Debug)]
enum Target<'a> {
    Global(&'a str),
    Local(Id, usize),
}

#[derive(Debug)]
struct Field<'a> {
    at: usize,
    typ: u16,
    target: Target<'a>,
}

impl Field<'_> {
    fn end(&self) -> usize {
        self.at + if self.typ == pe::IMAGE_REL_AMD64_ADDR64 { 8 } else { 4 }
    }
}

pub struct Part<'a> {
    pub id: Id,
    pub name: &'a str,
    pub len: usize,
    pub alignment: usize,
    pub checksum: u32,
    pub comdat: bool,
    parent: Option<Id>,
    pub pooled: Option<usize>,
    data: Cow<'a, [u8]>,
    fields: Vec<Field<'a>>,
}

impl Part<'_> {
    pub fn kind(&self) -> &str {
        self.name.split('$').next().unwrap()
    }

    // For a reserved gap, derive the start from a literal byte before
    // the first field. A relocated word must never locate its own target.
    pub fn anchor(&self, pad: u8) -> Option<usize> {
        self.data[..self.fields.first().map_or(self.data.len(), |f| f.at)].iter().position(|&b| b != pad)
    }

    /// A read-only jump table can start with hundreds of relocation
    /// fields. Use a later literal run without examining any encoded address.
    pub fn interior_literal(&self, pad: u8) -> Option<(usize, &[u8])> {
        let mut longest = None;
        let mut end = 0;
        for boundary in self.fields.iter().map(|f| (f.at, f.end())).chain([(self.data.len(), self.data.len())]) {
            let bytes = &self.data[end..boundary.0];
            if bytes.len() >= 4
                && bytes.iter().any(|&b| b != pad)
                && longest.is_none_or(|(_, s): (usize, &[u8])| bytes.len() > s.len())
            {
                longest = Some((end, bytes));
            }
            end = boundary.1;
        }
        longest
    }

    pub fn check_literals(&self, bytes: &[u8]) -> Result<()> {
        ensure!(bytes.len() == self.len, "contribution length");
        if self.kind() == ".bss" {
            ensure!(bytes.iter().all(|&x| x == 0), "nonzero BSS");
            return Ok(());
        }
        let mut end = 0;
        for field in &self.fields {
            ensure!(bytes[end..field.at] == self.data[end..field.at], "literal bytes before {:#x}", field.at);
            end = field.end();
        }
        ensure!(bytes[end..] == self.data[end..], "literal bytes from {end:#x}");
        Ok(())
    }

    pub fn function_start(&self, places: &BTreeMap<Id, usize>) -> Result<usize> {
        ensure!(self.kind() == ".pdata", "not a runtime function");
        let Target::Local(id, offset) = self.fields[0].target else { bail!("nonlocal runtime function") };
        Ok(*places.get(&id).context("missing function section")?
            + offset
            + u32::from_le_bytes(self.data[..4].try_into()?) as usize)
    }

    pub fn field_count(&self) -> usize {
        self.fields.len()
    }
}

#[derive(Default)]
pub struct Inputs<'a> {
    pub parts: Vec<Part<'a>>,
    pub discarded: usize,
    pub aliases: usize,
    pub constructors: usize,
    pub pool_size: usize,
    pub codeview: bool,
    definitions: BTreeMap<&'a str, (Id, usize)>,
    selected: BTreeMap<&'a str, u8>,
}

impl<'a> Inputs<'a> {
    pub fn parse(objects: &'a [Vec<u8>]) -> Result<Self> {
        Self::read(objects, objects.len(), &[])
    }

    pub fn read(objects: &'a [Vec<u8>], direct: usize, defaults: &[String]) -> Result<Self> {
        let mut inputs = Self::default();
        let mut policy = (!defaults.is_empty()).then(Defaults::default);
        for (i, bytes) in objects.iter().enumerate() {
            inputs.object(i, bytes, i < direct, policy.as_mut()).with_context(|| format!("object {i}"))?;
        }
        if let Some(policy) = policy {
            for key in ["main", "mainCRTStartup"] {
                let &(id, _) = inputs.definitions.get(key).with_context(|| format!("missing console {key}"))?;
                ensure!(
                    inputs.parts.iter().any(|p| p.id == id && p.kind() == ".text"),
                    "non-code console symbol {key}"
                );
            }
            inputs.aliases = policy.alias_count();
            policy.bind(defaults, &mut inputs.definitions)?;
            inputs.initializers()?;
        }
        ensure!(!inputs.parts.is_empty(), "no input contributions");
        // Stable sort leaves equal subsection suffixes in command-line order.
        inputs.parts.sort_by_key(|p| p.name);
        if let Some(&(id, start)) = inputs.definitions.get("_tls_used") {
            // The linker writes the template alignment into Characteristics
            // even when this field started as zero. Derive that one permitted
            // literal change entirely from the object sections.
            let align = inputs
                .parts
                .iter()
                .filter(|p| p.kind() == ".tls")
                .map(|p| p.alignment)
                .max()
                .context("missing TLS template")?;
            let part = inputs.parts.iter_mut().find(|p| p.id == id).context("missing TLS directory")?;
            ensure!(part.kind() == ".rdata" && start + 40 <= part.len, "invalid TLS record");
            let entries = part.fields.iter().filter(|f| f.end() > start && f.at < start + 40);
            ensure!(
                entries.map(|f| (f.at, f.typ)).eq((0..4).map(|i| (start + i * 8, pe::IMAGE_REL_AMD64_ADDR64))),
                "TLS pointer relocations"
            );
            let value = ((1 + align.ilog2()) << 20).to_le_bytes();
            let field = &mut part.data.to_mut()[start + 36..start + 40];
            ensure!(field == [0; 4] || field == value, "unexpected TLS characteristics");
            field.copy_from_slice(&value);
        }
        Ok(inputs)
    }

    fn initializers(&mut self) -> Result<()> {
        let mut bounds = BTreeSet::from(["__xc_a", "__xc_z", "__xi_a", "__xi_z"]);
        for p in self.parts.iter().filter(|p| p.kind() == ".CRT") {
            ensure!(!p.comdat && p.alignment == 8 && p.len == 8 && p.data.as_ref() == [0; 8], "expected CRT pointer");
            let key = match p.name {
                ".CRT$XCA" => "__xc_a",
                ".CRT$XCZ" => "__xc_z",
                ".CRT$XIA" => "__xi_a",
                ".CRT$XIZ" => "__xi_z",
                ".CRT$XCU" => {
                    let [Field { target: Target::Local(id, off), typ: pe::IMAGE_REL_AMD64_ADDR64, .. }] = p.fields[..]
                    else {
                        bail!("expected local constructor pointer")
                    };
                    ensure!(
                        id.0 == p.id.0 && self.parts.iter().any(|f| f.id == id && f.kind() == ".text" && off < f.len),
                        "constructor target"
                    );
                    self.constructors += 1;
                    continue;
                }
                _ => bail!("unsupported CRT subsection"),
            };
            ensure!(
                bounds.remove(key) && p.fields.is_empty() && self.definitions.get(key) == Some(&(p.id, 0)),
                "CRT sentinel {key}"
            );
        }
        ensure!(bounds.is_empty(), "missing CRT sentinels");
        Ok(())
    }

    fn object(
        &mut self,
        index: usize,
        bytes: &'a [u8],
        direct: bool,
        mut policy: Option<&mut Defaults<'a>>,
    ) -> Result<()> {
        let obj: CoffFile = CoffFile::parse(bytes)?;
        let h = obj.coff_header();
        ensure!(
            h.machine.get(LE) == pe::IMAGE_FILE_MACHINE_AMD64 && h.size_of_optional_header.get(LE) == 0,
            "expected AMD64 COFF"
        );
        let id = |n| Id(index, n);
        let table = obj.coff_symbol_table();
        let mut targets = BTreeMap::new();
        let mut externals = BTreeMap::new();
        let mut selection = BTreeMap::new();
        let mut count = 0;
        for (i, s) in table.iter() {
            count = i.0 + 1 + usize::from(s.number_of_aux_symbols());
            let n = s.section_number();
            ensure!(n <= i32::from(h.number_of_sections.get(LE)), "bad symbol section");
            let offset = s.value() as usize;
            match s.storage_class() {
                pe::IMAGE_SYM_CLASS_EXTERNAL => {
                    ensure!(n > 0 || (n == 0 && offset == 0), "common or absolute external");
                    let name = str::from_utf8(s.name(table.strings())?)?;
                    ensure!(!name.is_empty(), "empty external");
                    targets.insert(i.0, Target::Global(name));
                    if n > 0 {
                        externals.entry(n as usize).or_insert_with(Vec::new).push((name, offset));
                    }
                }
                pe::IMAGE_SYM_CLASS_WEAK_EXTERNAL if !direct => {
                    let (key, target) = bald_validate_coff_policy::weak(&obj, i)?;
                    policy.as_deref_mut().context("weak external outside default libraries")?.alias(key, target)?;
                    targets.insert(i.0, Target::Global(key));
                }
                pe::IMAGE_SYM_CLASS_STATIC if n > 0 => {
                    let n = n as usize;
                    targets.insert(i.0, Target::Local(id(n), offset));
                    if s.number_of_aux_symbols() == 1 && s.typ() == 0 {
                        let aux = table.aux_section(i)?;
                        if aux.selection != 0 {
                            ensure!(
                                selection.insert(n, (aux.selection, usize::from(aux.number.get(LE)))).is_none(),
                                "duplicate selection"
                            );
                        }
                    }
                }
                pe::IMAGE_SYM_CLASS_STATIC | pe::IMAGE_SYM_CLASS_FILE | pe::IMAGE_SYM_CLASS_LABEL => {}
                other => bail!("unsupported COFF storage class {other}"),
            }
        }
        ensure!(count == h.number_of_symbols.get(LE) as usize, "truncated auxiliary records");

        let mut lost = BTreeSet::new();
        for (&n, &(rule, _)) in &selection {
            if rule == pe::IMAGE_COMDAT_SELECT_ASSOCIATIVE {
                continue;
            }
            let [(key, 0)] = externals.get(&n).context("missing COMDAT key")?.as_slice() else {
                bail!("expected one COMDAT leader at offset zero")
            };
            ensure!(
                matches!(rule, pe::IMAGE_COMDAT_SELECT_ANY | pe::IMAGE_COMDAT_SELECT_NODUPLICATES),
                "unsupported COMDAT rule {rule}"
            );
            if let Some(prior) = self.selected.insert(key, rule) {
                ensure!(prior == rule && rule == pe::IMAGE_COMDAT_SELECT_ANY, "duplicate NODUPLICATES leader");
                lost.insert(n);
            }
        }
        for (&n, &(rule, parent)) in &selection {
            if rule == pe::IMAGE_COMDAT_SELECT_ASSOCIATIVE {
                ensure!(selection.get(&parent).is_some_and(|p| p.0 != rule), "invalid associative parent");
                if lost.contains(&parent) {
                    lost.insert(n);
                }
            }
        }

        for section in obj.sections() {
            let n = section.index().0;
            let name = section.name()?;
            let SectionFlags::Coff { characteristics: flags } = section.flags() else { bail!("expected COFF") };
            ensure!(
                (flags & pe::IMAGE_SCN_LNK_COMDAT != 0) == selection.contains_key(&n),
                "missing or unexpected COMDAT selection"
            );
            let kind = name.split('$').next().unwrap();
            if matches!(name, ".debug$S" | ".debug$T") && flags & !pe::IMAGE_SCN_LNK_COMDAT == 0x42300040 {
                self.codeview |= name != ".debug$S"
                    || flags != 0x42300040
                    || !section.coff_relocations()?.is_empty()
                    || !codeview::compiler_only(section.data()?);
                continue;
            }
            if name == ".llvm_addrsig" && flags & pe::IMAGE_SCN_LNK_REMOVE != 0 {
                continue;
            }
            if name == ".drectve" {
                ensure!(flags == 0x100a00 && section.coff_relocations()?.is_empty(), "directive section flags");
                policy.as_deref_mut().context("directives require --defaults")?.directives(section.data()?, direct)?;
                continue;
            }
            let expected = match kind {
                ".CRT" if policy.is_some() => {
                    if name == ".CRT$XCU" {
                        0x40000040
                    } else {
                        0xc0000040
                    }
                }
                ".text" => 0x60000020,
                ".rdata" | ".xdata" | ".pdata" => 0x40000040,
                ".data" | ".tls" => 0xc0000040,
                ".bss" => 0xc0000080,
                _ => bail!("unsupported section {name}"),
            };
            ensure!(
                flags & !(pe::IMAGE_SCN_ALIGN_MASK | pe::IMAGE_SCN_LNK_COMDAT) == expected,
                "unsupported flags for {name}"
            );
            if lost.contains(&n) {
                self.discarded += 1;
                continue;
            }
            let len = section.size() as usize;
            let data = section.data()?;
            ensure!(len == data.len() || kind == ".bss", "truncated contribution");
            for &(key, offset) in externals.get(&n).into_iter().flatten() {
                ensure!(offset < len, "definition outside {name}");
                ensure!(self.definitions.insert(key, (id(n), offset)).is_none(), "multiple definitions of {key}");
            }
            let mut fields = Vec::new();
            for r in section.coff_relocations()? {
                let typ = r.typ.get(LE);
                ensure!(matches!(typ, 1 | 3..=9), "unsupported AMD64 relocation {typ}");
                let at = r.virtual_address.get(LE) as usize;
                let target =
                    *targets.get(&(r.symbol_table_index.get(LE) as usize)).context("invalid relocation target")?;
                fields.push(Field { at, typ, target });
            }
            fields.sort_by_key(|f| f.at);
            let mut end = 0;
            for f in &fields {
                ensure!(f.at >= end && f.end() <= data.len(), "overlapping or out-of-bounds relocation");
                end = f.end();
            }
            if len == 0 {
                continue;
            }
            if kind == ".pdata" {
                ensure!(
                    len == fields.len() * 4 && len.is_multiple_of(12) && fields.iter().all(|f| f.typ == 3),
                    "expected complete RUNTIME_FUNCTION records"
                );
            }
            self.parts.push(Part {
                id: id(n),
                pooled: None,
                comdat: selection.contains_key(&n),
                parent: selection
                    .get(&n)
                    .and_then(|&(rule, parent)| (rule == pe::IMAGE_COMDAT_SELECT_ASSOCIATIVE).then_some(id(parent))),
                name,
                len,
                alignment: section.align() as usize,
                // DBI stores an uncomplemented CRC, seeded with zero, of the
                // original contribution (including any implicit addends).
                checksum: if kind == ".bss" {
                    u32::MAX
                } else {
                    let mut crc = crc32fast::Hasher::new_with_initial(u32::MAX);
                    crc.update(data);
                    !crc.finalize()
                },
                data: data.into(),
                fields,
            });
        }
        Ok(())
    }

    pub fn definitions(&self, placements: &BTreeMap<Id, usize>) -> Result<BTreeMap<&'a str, usize>> {
        self.definitions
            .iter()
            .map(|(&name, &(id, offset))| {
                Ok((name, *placements.get(&id).context("missing global contribution")? + offset))
            })
            .collect()
    }

    // Imports and static providers must be disjoint in the defaults profile.
    // The archive pass can then reason about the two subsequences separately.
    pub fn check_provider(&self, names: &[String]) -> Result<()> {
        for name in names {
            for spelling in [name.as_str(), &format!("__imp_{name}")] {
                ensure!(!self.definitions.contains_key(spelling), "competing default provider {spelling}");
            }
        }
        Ok(())
    }

    pub fn imports(&self) -> BTreeSet<&'a str> {
        self.parts
            .iter()
            .flat_map(|p| &p.fields)
            .filter_map(|field| match field.target {
                Target::Global(name) if !self.definitions.contains_key(name) => Some(name),
                Target::Global(_) | Target::Local(..) => None,
            })
            .collect()
    }

    /// Check each encoded field against its own object addend and target.
    /// The returned RVAs are the complete expected loader fixup set.
    pub fn check_fields(
        &self,
        base: u64,
        placements: &BTreeMap<Id, usize>,
        symbols: &BTreeMap<&str, usize>,
        mut read: impl FnMut(usize, usize) -> Result<u64>,
    ) -> Result<BTreeMap<usize, u64>> {
        let mut fixups = BTreeMap::new();
        for part in &self.parts {
            let start = *placements.get(&part.id).context("missing contribution")?;
            for f in &part.fields {
                let target = match f.target {
                    Target::Global(key) => *symbols.get(key).with_context(|| format!("unresolved {key}"))?,
                    Target::Local(id, off) => *placements.get(&id).context("missing local contribution")? + off,
                };
                let site = start + f.at;
                let bytes = &part.data[f.at..f.end()];
                let expected = if f.typ == pe::IMAGE_REL_AMD64_ADDR64 {
                    let offset = (target as u64).wrapping_add(u64::from_le_bytes(bytes.try_into()?));
                    ensure!(fixups.insert(site, offset).is_none(), "duplicate DIR64");
                    base.wrapping_add(offset)
                } else {
                    let value = target as i64 + i64::from(i32::from_le_bytes(bytes.try_into()?));
                    if f.typ == pe::IMAGE_REL_AMD64_ADDR32NB {
                        u64::from(u32::try_from(value)?)
                    } else {
                        // REL32_N measures from the end of the field plus N trailing bytes.
                        let displacement = value - site as i64 - i64::from(f.typ);
                        u64::from(i32::try_from(displacement)? as u32)
                    }
                };
                let actual = read(site, bytes.len())?;
                ensure!(
                    actual == expected,
                    "{:?} {}+{:#x} relocation {:?}: {actual:#x}, expected {expected:#x}",
                    part.id,
                    part.name,
                    f.at,
                    f.target
                );
            }
        }
        Ok(fixups)
    }
}
