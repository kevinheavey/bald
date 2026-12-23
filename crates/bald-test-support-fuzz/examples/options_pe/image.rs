//! What a finished image says about each item, in terms that do not depend on layout.
use crate::options_pe::model::{Kind, MAGIC, Machine, Model};
use anyhow::{Context, Result, bail};
use serde_json::Value;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// Facts by name. Two linkers should agree on all of them.
pub type Report = BTreeMap<String, String>;

struct Section {
    name: String,
    start: u64,
    size: u64,
    offset: usize,
    stored: u64,
    flags: u32,
}

pub struct Image<'a> {
    model: &'a Model,
    /// Whether LLD wrote it.
    lld: bool,
    bytes: &'a [u8],
    view: Value,
    sections: Vec<Section>,
    base: u64,
    slots: BTreeMap<u64, String>,
    relocations: BTreeSet<u64>,
    /// Where the zero-initialized names are.
    zeros: RefCell<BTreeMap<String, u64>>,
    faults: RefCell<BTreeSet<String>>,
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    bytes.get(at..at + 4).map_or(0, |b| u32::from_le_bytes(b.try_into().unwrap()))
}
fn u16_at(bytes: &[u8], at: usize) -> u32 {
    u32_at(bytes, at) & 0xffff
}

impl<'a> Image<'a> {
    pub fn new(model: &'a Model, lld: bool, bytes: &'a [u8], view: Value) -> Result<Self> {
        let pe = u32_at(bytes, 0x3c) as usize;
        let table = pe + 24 + u16_at(bytes, pe + 20) as usize;
        let sections = (0..u16_at(bytes, pe + 6) as usize)
            .map(|i| {
                let at = table + 40 * i;
                let mut name = bytes[at..at + 8].split(|&b| b == 0).next().unwrap_or_default();
                // A long name is in the string table, after the symbols.
                let long = name.strip_prefix(b"/").and_then(|n| std::str::from_utf8(n).ok()?.parse::<usize>().ok());
                if let Some(offset) = long {
                    let strings = u32_at(bytes, pe + 12) as usize + 18 * u32_at(bytes, pe + 16) as usize;
                    let text = bytes.get(strings + offset..).unwrap_or_default();
                    name = text.split(|&b| b == 0).next().unwrap_or_default();
                }
                let size = u32_at(bytes, at + 8);
                let stored = u32_at(bytes, at + 16);
                Section {
                    name: String::from_utf8_lossy(name).into_owned(),
                    start: u32_at(bytes, at + 12).into(),
                    size: if size == 0 { stored } else { size }.into(),
                    offset: u32_at(bytes, at + 20) as usize,
                    stored: stored.into(),
                    flags: u32_at(bytes, at + 36),
                }
            })
            .collect();
        let mut slots = BTreeMap::new();
        for import in view["imports"].as_array().context("no imports")? {
            for slot in import[2].as_array().context("no slots")? {
                let delayed = if import[1] == true { " delayed" } else { "" };
                slots.insert(
                    slot[0].as_u64().context("bad slot")?,
                    format!("{}!{}{delayed}", import[0].as_str().unwrap_or_default(), slot[1][0]),
                );
            }
        }
        let relocations =
            view["relocations"].as_array().context("no relocations")?.iter().filter_map(|x| x[0].as_u64()).collect();
        let base = view["base"].as_u64().context("no base")?;
        Ok(Self {
            model,
            lld,
            bytes,
            sections,
            base,
            slots,
            relocations,
            view,
            zeros: RefCell::default(),
            faults: RefCell::default(),
        })
    }

    fn fault(&self, message: String) {
        self.faults.borrow_mut().insert(message);
    }

    fn section(&self, rva: u64) -> Option<&Section> {
        self.sections.iter().find(|s| (s.start..s.start + s.size).contains(&rva))
    }

    fn read(&self, rva: u64, n: usize) -> Option<Vec<u8>> {
        if n == 0 {
            return Some(Vec::new());
        }
        let s = self.section(rva)?;
        let delta = rva - s.start;
        if delta + n as u64 > s.size {
            return None;
        }
        Some(
            (delta..delta + n as u64)
                .map(|d| if d < s.stored { self.bytes.get(s.offset + d as usize).copied().unwrap_or(0) } else { 0 })
                .collect(),
        )
    }
    fn number(&self, rva: u64, n: usize) -> Option<u64> {
        let mut wide = self.read(rva, n)?;
        wide.resize(8, 0);
        Some(u64::from_le_bytes(wide.try_into().unwrap()))
    }

    fn item_at(&self, rva: u64) -> Option<u32> {
        let head = self.read(rva, 8)?;
        let id = u32_at(&head, 4);
        (head.starts_with(MAGIC) && self.model.items.contains_key(&id)).then_some(id)
    }

    /// Where a jump through an import slot or a range extension leads.
    fn thunk(&self, rva: u64) -> Option<(bool, u64)> {
        let code = self.read(rva, 6)?;
        match self.model.machine {
            Machine::X64 if code.starts_with(&[0xff, 0x25]) => {
                Some((true, (rva + 6).wrapping_add_signed((u32_at(&code, 2) as i32).into())))
            }
            Machine::X86 if code.starts_with(&[0xff, 0x25]) => {
                Some((true, u64::from(u32_at(&code, 2)).wrapping_sub(self.base)))
            }
            Machine::Arm64 => {
                let code = self.read(rva, 12)?;
                let (page, low, jump) = (u32_at(&code, 0), u32_at(&code, 4), u32_at(&code, 8));
                if page & 0x9f00_001f != 0x9000_0010 || jump != 0xd61f_0200 {
                    return None;
                }
                let page = page_target(page, rva);
                match low & 0xffc0_03ff {
                    0xf940_0210 => Some((true, page + u64::from(low >> 10 & 0xfff) * 8)),
                    0x9100_0210 => Some((false, page + u64::from(low >> 10 & 0xfff))),
                    _ => None,
                }
            }
            Machine::X64 | Machine::X86 => None,
        }
    }

    /// Say what is at an address without saying where that is.
    fn describe(&self, rva: u64) -> String {
        if rva == 0 {
            return "the image base".into();
        }
        if let Some(name) = self.slots.get(&rva) {
            return format!("slot of {name}");
        }
        if let Some(id) = self.item_at(rva) {
            return format!("item {id}");
        }
        if let Some((through, target)) = self.thunk(rva) {
            if !through {
                return self.describe(target);
            }
            return match self.slots.get(&target) {
                Some(name) => format!("thunk of {name}"),
                None => "thunk through no slot".into(),
            };
        }
        // A pointer that stands in for the import slot of the image's own symbol.
        if let Some(value) = self.number(rva, self.model.machine.width())
            && let Some(target) = value.checked_sub(self.base)
            && let Some(id) = self.item_at(target)
        {
            if self.view["characteristics"].as_u64().unwrap_or(0) & 1 == 0 && !self.relocations.contains(&rva) {
                self.fault(format!("the pointer to item {id} has no base relocation"));
            }
            return format!("pointer to item {id}");
        }
        match self.section(rva) {
            Some(s) => format!("something in {}", s.name),
            None => format!("outside every section {:#x}", rva as i64),
        }
    }

    fn target(&self, rva: u64, name: &str) -> String {
        if let Some(&size) = self.model.zeros.get(name) {
            match self.section(rva) {
                Some(s) if rva + u64::from(size) <= s.start + s.size => {
                    let from = (rva - s.start).min(s.stored) as usize;
                    let to = (rva - s.start + u64::from(size)).min(s.stored) as usize;
                    if self.bytes[s.offset + from..s.offset + to].iter().any(|&b| b != 0) {
                        self.fault(format!("{name} is not zero"));
                    }
                }
                _ => self.fault(format!("{name} is not in one section")),
            }
            if self.section(rva).is_some_and(|s| s.flags & 0x8000_0000 == 0) {
                self.fault(format!("{name} is read-only"));
            }
            let first = *self.zeros.borrow_mut().entry(name.to_owned()).or_insert(rva);
            if first != rva {
                self.fault(format!("{name} is in two places"));
            }
            return format!("zeros {name}");
        }
        self.describe(rva)
    }

    fn reference(&self, at: u64, x: &crate::options_pe::model::Ref) -> String {
        let field = |n: usize| self.number(at, n).unwrap_or(0);
        let fixed = self.view["characteristics"].as_u64().unwrap_or(0) & 1 != 0;
        let rva = match x.kind {
            // Zero can be out of reach, or depend on the image base.
            Kind::Page | Kind::Relative(_) | Kind::Branch | Kind::Rva if x.target == "missing" => {
                return "nothing".into();
            }
            Kind::Pointer => {
                let value = field(self.model.machine.width());
                let rva = value.wrapping_sub(self.base);
                let inside = rva <= self.view["imageSize"].as_u64().unwrap_or(0);
                if self.relocations.contains(&at) != (inside && !fixed) {
                    self.fault(format!(
                        "the pointer to {} {} a base relocation",
                        x.target,
                        if inside { "lacks" } else { "should not have" }
                    ));
                }
                if !inside {
                    return format!("absolute {value:#x}");
                }
                rva
            }
            Kind::Rva => field(4),
            Kind::Relative(after) => (at + 4 + u64::from(after)).wrapping_add_signed((field(4) as u32 as i32).into()),
            Kind::Section => {
                let number = field(2) as usize;
                let Some(s) = number.checked_sub(1).and_then(|n| self.sections.get(n)) else {
                    return format!("section {number}, offset {:#x}", self.number(at + 4, 4).unwrap_or(0));
                };
                s.start + self.number(at + 4, 4).unwrap_or(0)
            }
            Kind::Thread => {
                let Some(start) = self.template() else { return "a thread-local without a template".into() };
                start + field(4)
            }
            Kind::Page => {
                let add = self.number(at + 4, 4).unwrap_or(0) as u32;
                page_target(field(4) as u32, at) + u64::from(add >> 10 & 0xfff)
            }
            Kind::Branch => at.wrapping_add_signed(((field(4) as u32) << 6) as i32 as i64 >> 4),
        };
        self.target(rva.wrapping_sub(x.addend.into()), &x.target)
    }

    /// The start of the thread-local template.
    fn template(&self) -> Option<u64> {
        let directory = &self.view["directories"][9];
        let at = directory[0].as_u64().filter(|&a| a != 0)?;
        self.number(at, self.model.machine.width())?.checked_sub(self.base)
    }

    /// Everything to compare. `runtime` is what PeLinkRuntimeReplay prints.
    pub fn report(&self, runtime: &str) -> Result<Report> {
        let mut report = Report::new();
        for key in [
            "machine",
            "library",
            "subsystem",
            "characteristics",
            "protections",
            "sectionAlign",
            "fileAlign",
            "stack",
            "heap",
            "base",
            "exportName",
        ] {
            report.insert(key.into(), self.view[key].to_string());
        }
        let pe = u32_at(self.bytes, 0x3c) as usize;
        report.insert("timestamp".into(), u32_at(self.bytes, pe + 8).to_string());
        report.insert("versions".into(), format!("{:x?}", &self.bytes[pe + 24 + 40..pe + 24 + 56]));
        report.insert("checksum".into(), (u32_at(self.bytes, pe + 24 + 64) != 0).to_string());
        report.insert("entry".into(), self.view["entry"].as_u64().map_or("none".into(), |a| self.describe(a)));
        self.items(&mut report);
        self.tables(&mut report);
        self.runtime(runtime, &mut report)?;
        if let Some(fault) = self.faults.borrow().first() {
            bail!("{fault}");
        }
        Ok(report)
    }

    fn items(&self, report: &mut Report) {
        let mut ranges = Vec::new();
        for s in &self.sections {
            let stored = (s.stored.min(s.size)) as usize;
            let data = self.bytes.get(s.offset..s.offset + stored).unwrap_or_default();
            let mut order: BTreeMap<&str, Vec<u32>> = BTreeMap::new();
            let mut at = 0;
            while let Some(found) = data[at..].windows(4).position(|w| w == MAGIC) {
                let start = at + found;
                at = start + 4;
                let rva = s.start + start as u64;
                let Some(id) = self.item_at(rva) else { continue };
                let item = &self.model.items[&id];
                // LLD does not align past the image's section alignment.
                let page = self.view["sectionAlign"].as_u64().unwrap_or(0);
                let align = if self.lld { page.min(item.align.into()) } else { item.align.into() };
                if !rva.is_multiple_of(align) {
                    self.fault(format!("item {id} is misaligned"));
                }
                let text: Vec<String> = item.refs.iter().map(|x| self.reference(rva + x.offset as u64, x)).collect();
                let mut found = self.read(rva, item.data.len()).unwrap_or_default();
                let mut expected = item.data.clone();
                for x in &item.refs {
                    let length = match x.kind {
                        Kind::Pointer => self.model.machine.width(),
                        Kind::Section | Kind::Page => 8,
                        Kind::Rva | Kind::Relative(_) | Kind::Thread | Kind::Branch => 4,
                    };
                    for bytes in [&mut found, &mut expected] {
                        if let Some(field) = bytes.get_mut(x.offset..x.offset + length) {
                            field.fill(0);
                        }
                    }
                }
                if found != expected {
                    self.fault(format!("the bytes of item {id} are not its object's"));
                }
                ranges.push((rva, item.data.len() as u64, format!("item {id}")));
                let place = format!("{} {:x}", s.name, s.flags & 0xfe00_0020);
                let key = format!("item {id}");
                let value = format!("in {place}: {}", text.join("; "));
                if let Some(old) = report.insert(key, value.clone())
                    && old != value
                {
                    self.fault(format!("two copies of item {id} differ: {old} and {value}"));
                }
                // The order of merged sections among themselves is free.
                if !item.comdat
                    && let Some((group, _)) = item.section.split_once('$')
                {
                    order.entry(group).or_default().push(id);
                }
            }
            for (group, ids) in order {
                report.insert(format!("order of {group}$ in {}", s.name), format!("{ids:?}"));
            }
        }
        ranges.extend(self.zeros.borrow().iter().map(|(name, &at)| (at, self.model.zeros[name].into(), name.clone())));
        ranges.extend(self.slots.iter().map(|(&at, name)| (at, self.model.machine.width() as u64, name.clone())));
        ranges.sort();
        for pair in ranges.windows(2) {
            if pair[0].0 + pair[0].1 > pair[1].0 {
                self.fault(format!("{} overlaps {}", pair[0].2, pair[1].2));
            }
        }
    }

    fn tables(&self, report: &mut Report) {
        let mut imports: BTreeMap<String, BTreeSet<&str>> = BTreeMap::new();
        for name in self.slots.values() {
            let (dll, symbol) = name.split_once('!').unwrap_or((name, ""));
            imports.entry(format!("imports of {dll}")).or_default().insert(symbol);
        }
        report.extend(imports.into_iter().map(|(dll, names)| (dll, format!("{names:?}"))));
        for x in self.view["exports"].as_array().into_iter().flatten() {
            let target = x[2].as_u64().map_or_else(|| x[2].to_string(), |rva| self.export(rva));
            report.insert(format!("export {}", x[0]), format!("{} {target}", x[1]));
        }
    }

    fn export(&self, rva: u64) -> String {
        for (name, &at) in self.zeros.borrow().iter() {
            if at == rva {
                return format!("zeros {name}");
            }
        }
        self.describe(rva)
    }

    fn runtime(&self, text: &str, report: &mut Report) -> Result<()> {
        let mut functions = BTreeSet::new();
        for line in text.lines() {
            let (key, rest) = line.split_once(' ').unwrap_or((line, ""));
            let numbers: Vec<u64> = rest.split(' ').filter_map(|x| x.parse().ok()).collect();
            match key {
                // Only Bald describes the code that loads delayed DLLs on ARM64.
                "function" if self.model.machine == Machine::Arm64 && self.item_at(numbers[0]).is_none() => {}
                "function" => {
                    functions.insert(format!("{} for {}", self.describe(numbers[0]), numbers[1] - numbers[0]));
                }
                "tls" => {
                    let what = format!("zeros {} align {}", numbers[3], numbers[4]);
                    report.insert(key.into(), what);
                }
                "callbacks" => {
                    let called: Vec<_> = numbers.iter().map(|&a| self.describe(a)).collect();
                    report.insert(key.into(), called.join("; "));
                }
                "config" => {
                    report.insert(
                        key.into(),
                        format!("size {} dependent {} flags {:x}", numbers[0], numbers[1], numbers[3]),
                    );
                }
                "handlers" | "functions" | "imports" | "jumps" | "continuations" => {
                    let set: BTreeSet<_> = numbers.iter().map(|&a| self.describe(a)).collect();
                    report.insert(format!("guard {key}"), format!("{set:?}"));
                }
                "resource" => {
                    // Everything but the address, which is third from the end.
                    let mut words: Vec<_> = rest.split(' ').collect();
                    let at = words.len().checked_sub(3).context("short resource line")?;
                    let (address, size) = (words[at].parse()?, words[at + 1].parse()?);
                    words.remove(at);
                    let data = self.read(address, size).context("a resource is outside its section")?;
                    report.insert(format!("resource {}", words.join(" ")), format!("{data:02x?}"));
                }
                _ => {}
            }
        }
        if !functions.is_empty() {
            report.insert("unwind".into(), format!("{functions:#?}"));
        }
        Ok(())
    }
}

/// The page that an ADRP at an address gives.
fn page_target(code: u32, at: u64) -> u64 {
    let pages = (code >> 5 & 0x7ffff) << 2 | (code >> 29 & 3);
    (at & !0xfff).wrapping_add_signed(i64::from((pages << 11) as i32 >> 11) << 12)
}
