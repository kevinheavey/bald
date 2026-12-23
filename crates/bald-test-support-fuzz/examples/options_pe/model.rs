//! Objects made of numbered items that refer to each other.
use crate::pe_shared::coff::{COMDAT, EXTERNAL, Object, STATIC, Section, WEAK_EXTERNAL, section_symbol};
use anyhow::Result;
use bald_test_support_fuzz::Rng;
use std::collections::{BTreeMap, BTreeSet};

pub const MAGIC: &[u8; 4] = b"BaLd";
pub const CODE: u32 = 0x6000_0020;
pub const CONST: u32 = 0x4000_0040;
pub const DATA: u32 = 0xc000_0040;
pub const ZEROS: u32 = 0xc000_0080;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Machine {
    X64,
    Arm64,
    X86,
}

impl Machine {
    pub fn named(arch: &str) -> Self {
        match arch {
            "x64" => Self::X64,
            "arm64" => Self::Arm64,
            _ => Self::X86,
        }
    }
    pub fn code(self) -> u16 {
        match self {
            Self::X64 => 0x8664,
            Self::Arm64 => 0xaa64,
            Self::X86 => 0x14c,
        }
    }
    pub fn width(self) -> usize {
        if self == Self::X86 { 4 } else { 8 }
    }
    /// The symbol of a C name.
    pub fn symbol(self, name: &str) -> String {
        if self == Self::X86 { format!("_{name}") } else { name.to_owned() }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Pointer,
    Rva,
    /// A distance from the field, which is followed by this many bytes.
    Relative(u8),
    /// A section number, then an offset in that section.
    Section,
    /// The offset alone, of a thread-local.
    Thread,
    /// ADRP and ADD.
    Page,
    Branch,
}

#[derive(Clone, Debug)]
pub struct Ref {
    pub offset: usize,
    pub kind: Kind,
    pub target: String,
    pub addend: u32,
}

#[derive(Clone, Debug)]
pub struct Item {
    pub id: u32,
    /// The section name, and whether other contributions may be moved around it.
    pub section: String,
    pub comdat: bool,
    pub align: u32,
    pub data: Vec<u8>,
    pub refs: Vec<Ref>,
}

/// An archive or object on the command line.
pub struct File {
    pub name: String,
    pub objects: Vec<Object>,
}

pub struct Library {
    pub dll: String,
    /// Name, ordinal, and whether it is DATA or NONAME.
    pub exports: Vec<(String, u32, &'static str)>,
}

pub struct Model {
    pub machine: Machine,
    pub items: BTreeMap<u32, Item>,
    /// Names of zero-initialized storage and their sizes.
    pub zeros: BTreeMap<String, u32>,
    pub objects: Vec<Object>,
    pub libraries: Vec<Library>,
    /// External names of code and of data.
    pub functions: Vec<String>,
    pub variables: Vec<String>,
    pub features: BTreeSet<&'static str>,
    next: u32,
    /// Every name that an object may refer to.
    names: Vec<String>,
    threads: Vec<String>,
}

fn align_bits(align: u32) -> u32 {
    (align.trailing_zeros() + 1) << 20
}

struct Shape {
    section: String,
    characteristics: u32,
    align: u32,
}

impl Model {
    fn data_section(&self, r: &mut Rng, custom: &[&str]) -> Shape {
        let section = match r.below(10) {
            0..=2 => ".data".into(),
            3 => format!(".data${}", r.choice(&["a", "b", "zz"])),
            4 | 5 => ".rdata".into(),
            6 => format!(".rdata${}", r.choice(&["a", "r", "zzz"])),
            _ => {
                let name = r.choice(custom);
                match r.below(3) {
                    0 => name.to_owned(),
                    _ => format!("{name}${}", r.choice(&["a", "b", "m", "z", "10", "9"])),
                }
            }
        };
        let characteristics = if section.starts_with(".rdata") || section.starts_with(".ro") { CONST } else { DATA };
        Shape { section, characteristics, align: r.choice(&[1, 4, 8, 8, 16, 16, 64, 512, 4096, 8192]) }
    }
    fn code_section(&self, r: &mut Rng) -> Shape {
        let section = r.choice(&[".text", ".text", ".text$mn", ".text$x", ".text$a", ".code"]).to_owned();
        let align = if self.machine == Machine::Arm64 { r.choice(&[4, 8, 16]) } else { r.choice(&[1, 4, 16, 16, 64]) };
        Shape { section, characteristics: CODE, align }
    }

    fn refs(&mut self, r: &mut Rng, count: usize, code: bool, locals: &[String], data: &mut Vec<u8>) -> Vec<Ref> {
        let machine = self.machine;
        let mut refs = Vec::new();
        for _ in 0..count {
            while !data.len().is_multiple_of(8) {
                data.push(0xcc);
            }
            if machine != Machine::Arm64 && r.chance(0.1) {
                data.push(0xcc);
            }
            let thread = !self.threads.is_empty() && r.chance(0.1);
            let kinds: &[Kind] = match machine {
                _ if thread => &[Kind::Thread],
                Machine::Arm64 if code => &[Kind::Pointer, Kind::Rva, Kind::Section, Kind::Page, Kind::Branch],
                Machine::Arm64 => &[Kind::Pointer, Kind::Pointer, Kind::Rva, Kind::Section, Kind::Relative(0)],
                Machine::X64 => {
                    &[Kind::Pointer, Kind::Pointer, Kind::Rva, Kind::Section, Kind::Relative(0), Kind::Relative(3)]
                }
                Machine::X86 => &[Kind::Pointer, Kind::Pointer, Kind::Rva, Kind::Section, Kind::Relative(0)],
            };
            let mut kind = r.choice(kinds);
            let target = if thread {
                r.choice(&self.threads)
            } else if !locals.is_empty() && kind != Kind::Branch && r.chance(0.2) {
                r.choice(locals)
            } else {
                r.choice(&self.names)
            };
            // Branches lead to code alone, as data need not be aligned for it.
            if kind == Kind::Branch && !self.functions.contains(&target) || target.starts_with("absolute") {
                kind = Kind::Pointer;
            }
            let bare = target.contains("ImageBase") || !target.contains("it");
            let kind = if bare && kind == Kind::Section { Kind::Pointer } else { kind };
            // Imports and absolute values have no bytes to point into.
            let own = target.contains("it") && !target.contains("__imp_");
            let addend: u32 = if own && kind != Kind::Branch { r.choice(&[0, 0, 0, 1, 4, 7]) } else { 0 };
            let offset = data.len();
            match kind {
                Kind::Pointer => {
                    data.extend_from_slice(&u64::from(addend).to_le_bytes()[..machine.width()]);
                }
                Kind::Rva | Kind::Thread => data.extend_from_slice(&addend.to_le_bytes()),
                Kind::Relative(after) => {
                    data.extend_from_slice(&addend.to_le_bytes());
                    data.extend(std::iter::repeat_n(0xcc, usize::from(after)));
                }
                Kind::Section => {
                    data.extend_from_slice(&[0; 4]);
                    data.extend_from_slice(&addend.to_le_bytes());
                }
                Kind::Page => {
                    data.extend_from_slice(&(0x9000_0000 | (addend & 3) << 29 | addend >> 2 << 5).to_le_bytes());
                    data.extend_from_slice(&(0x9100_0000 | addend << 10).to_le_bytes());
                }
                Kind::Branch => data.extend_from_slice(&0x1400_0000u32.to_le_bytes()),
            }
            refs.push(Ref { offset, kind, target, addend });
        }
        refs
    }

    fn relocations(&self, refs: &[Ref], base: usize) -> Vec<(u32, String, u16)> {
        let mut out = Vec::new();
        for x in refs {
            let at = (base + x.offset) as u32;
            let kinds: &[(u32, u16)] = match (self.machine, x.kind) {
                (Machine::X64, Kind::Pointer) => &[(0, 1)],
                (Machine::X64, Kind::Rva) => &[(0, 3)],
                (Machine::X64, Kind::Relative(after)) => &[(0, [4, 5, 6, 7, 8, 9][usize::from(after)])],
                (Machine::X64, Kind::Section) => &[(0, 10), (4, 11)],
                (Machine::X64, _) => &[(0, 11)],
                (Machine::X86, Kind::Pointer) => &[(0, 6)],
                (Machine::X86, Kind::Rva) => &[(0, 7)],
                (Machine::X86, Kind::Relative(_)) => &[(0, 20)],
                (Machine::X86, Kind::Section) => &[(0, 10), (4, 11)],
                (Machine::X86, _) => &[(0, 11)],
                (Machine::Arm64, Kind::Pointer) => &[(0, 14)],
                (Machine::Arm64, Kind::Rva) => &[(0, 2)],
                (Machine::Arm64, Kind::Relative(_)) => &[(0, 17)],
                (Machine::Arm64, Kind::Section) => &[(0, 13), (4, 8)],
                (Machine::Arm64, Kind::Thread) => &[(0, 8)],
                (Machine::Arm64, Kind::Page) => &[(0, 4), (4, 6)],
                (Machine::Arm64, Kind::Branch) => &[(0, 3)],
            };
            out.extend(kinds.iter().map(|&(delta, kind)| (at + delta, x.target.clone(), kind)));
        }
        out
    }

    /// The bytes of a new item: a mark, its number, references and filler.
    fn item(&mut self, r: &mut Rng, shape: &Shape, locals: &[String]) -> Item {
        self.next += 1;
        let id = self.next;
        let mut data = MAGIC.to_vec();
        data.extend_from_slice(&id.to_le_bytes());
        let thread = shape.section.starts_with(".tls");
        let mut count = if thread { 0 } else { r.choice(&[0, 1, 2, 3, 5]) };
        // The section header counts up to 0xfffe relocations itself.
        if !thread && r.chance(0.003) {
            self.features.insert("many relocations");
            count = r.choice(&[0xfffe, 0xffff, 0x10000]);
        }
        let refs = self.refs(r, count, shape.characteristics & 0x20 != 0, locals, &mut data);
        let size = r.choice(&[0, 0, 0, 12, 40, 0x1f8, 0x200, 0xff8, 0x1000, 0x1004, 9000]);
        while data.len() < size || !data.len().is_multiple_of(4) {
            data.push((id as u8).wrapping_mul(7).wrapping_add(data.len() as u8));
        }
        Item { id, section: shape.section.clone(), comdat: false, align: shape.align, data, refs }
    }

    /// Unwind records of a function, in sections that follow it if it is a COMDAT.
    fn unwind(&self, object: &mut Object, name: &str, size: usize, section: i32, comdat: bool) {
        let extra = if comdat { COMDAT } else { 0 };
        let mut add = |name: &str, data: Vec<u8>, relocations: Vec<(u32, String, u16)>| {
            object.push(Section {
                name: name.into(),
                data,
                characteristics: CONST | extra | align_bits(4),
                relocations,
                selection: if comdat { 5 } else { 0 },
                associate: if comdat { section } else { 0 },
                ..Section::default()
            })
        };
        if self.machine == Machine::Arm64 {
            let packed = 1 | (size as u32 / 4) << 2 | 1 << 23;
            let mut row = vec![0; 4];
            row.extend_from_slice(&packed.to_le_bytes());
            add(".pdata", row, vec![(0, name.into(), 2)]);
        } else {
            // One small allocation of the stack in the first four bytes.
            let info = add(".xdata", vec![1, 4, 1, 0, 4, 0x42, 0, 0], vec![]);
            let mut row = vec![0; 4];
            row.extend_from_slice(&(size as u32).to_le_bytes());
            row.extend_from_slice(&[0; 4]);
            add(".pdata", row, vec![(0, name.into(), 3), (4, name.into(), 3), (8, section_symbol(info), 3)]);
        }
    }

    fn object(&mut self, r: &mut Rng, number: usize, plan: &[Planned], custom: &[&str]) -> Object {
        let machine = self.machine;
        let mut object = Object::new(machine.code());
        object.big = r.chance(0.1);
        let locals: Vec<String> = plan.iter().filter(|p| p.local).map(|p| p.name.clone()).collect();
        let mut leaders: Vec<i32> = Vec::new();
        for p in plan {
            let class = if p.local { STATIC } else { EXTERNAL };
            let shape = match p.what {
                What::Code => self.code_section(r),
                What::Data => self.data_section(r, custom),
                What::Thread => Shape {
                    section: r.choice(&[".tls$", ".tls$a", ".tls$m"]).into(),
                    characteristics: DATA,
                    align: r.choice(&[1, 4, 8, 16, 32]),
                },
                What::Zero(size) => {
                    if r.chance(0.5) && !p.local {
                        object.symbol(&p.name, size, 0, EXTERNAL, None);
                    } else {
                        let section = object.push(Section {
                            name: r.choice(&[".bss", ".bss", ".bss$a", ".zeros"]).into(),
                            zeros: size,
                            characteristics: ZEROS | align_bits(r.choice(&[1, 8, 16, 4096])),
                            ..Section::default()
                        });
                        object.symbol(&p.name, 0, section, class, None);
                    }
                    continue;
                }
            };
            if shape.align > 4096 {
                self.features.insert("coarse");
            }
            let mut item = self.item(r, &shape, &locals);
            // Now and then two items share a section.
            let mut lead = 0;
            if let Some(selection) = p.selection {
                item.comdat = true;
                if selection == 4 {
                    // Exact matches must be equal, relocations included.
                    item.data.truncate(8);
                    item.refs.clear();
                    item.data[4..8].copy_from_slice(&p.shared.to_le_bytes());
                    item.id = p.shared;
                    item.align = 1;
                } else if selection == 3 {
                    item.data.truncate(8);
                    item.refs.clear();
                }
            } else if r.chance(0.2) {
                lead = (shape.align as usize * r.int(1, 3)).next_multiple_of(4);
                item.align = 1;
            }
            let mut data = vec![0x90; lead];
            data.extend_from_slice(&item.data);
            let mut section = Section {
                name: shape.section.clone(),
                data,
                characteristics: shape.characteristics
                    | align_bits(shape.align)
                    | if p.selection.is_some() { COMDAT } else { 0 },
                relocations: self.relocations(&item.refs, lead),
                selection: p.selection.unwrap_or(0),
                ..Section::default()
            };
            if p.selection == Some(5) {
                match leaders.last() {
                    Some(&leader) => section.associate = leader,
                    None => section.selection = 2,
                }
            }
            let number = object.push(section);
            if p.selection.is_some_and(|s| s != 5) {
                leaders.push(number);
            }
            object.symbol(&p.name, lead as u32, number, class, None);
            if p.what == What::Code
                && machine != Machine::X86
                && p.selection != Some(5)
                && item.data.len() < 8000
                && r.chance(0.5)
            {
                self.features.insert("unwind");
                self.unwind(&mut object, &p.name, item.data.len(), number, p.selection.is_some());
            }
            self.items.insert(item.id, item);
        }
        // Declare what the relocations name.
        let wanted: BTreeSet<String> =
            object.sections.iter().flat_map(|s| &s.relocations).map(|x| x.1.clone()).collect();
        for name in wanted {
            if name.starts_with('\u{1}') || object.has(&name) {
                continue;
            }
            object.symbol(&name, 0, 0, EXTERNAL, None);
        }
        let _ = number;
        object
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum What {
    Code,
    Data,
    Zero(u32),
    Thread,
}

#[derive(Clone)]
struct Planned {
    name: String,
    what: What,
    local: bool,
    selection: Option<u8>,
    /// The number that exact copies share.
    shared: u32,
}

impl Model {
    pub fn generate(machine: Machine, r: &mut Rng) -> Result<Self> {
        let mut m = Self {
            machine,
            items: BTreeMap::new(),
            zeros: BTreeMap::new(),
            objects: Vec::new(),
            libraries: Vec::new(),
            functions: Vec::new(),
            variables: Vec::new(),
            features: BTreeSet::new(),
            next: 1000,
            names: Vec::new(),
            threads: Vec::new(),
        };
        for i in 0..r.choice(&[0, 1, 1, 2, 3]) {
            let mut exports = Vec::new();
            for j in 0..r.int(1, 4) {
                let kind = r.choice(&["", "", "", "DATA", "NONAME"]);
                let ordinal = if kind == "NONAME" || r.chance(0.2) { (10 * i + j + 1) as u32 } else { 0 };
                exports.push((format!("d{i}f{j}"), ordinal, kind));
                m.names.push(format!("__imp_{}", machine.symbol(&format!("d{i}f{j}"))));
                if kind != "DATA" {
                    m.names.push(machine.symbol(&format!("d{i}f{j}")));
                }
            }
            m.libraries.push(Library { dll: format!("{}{i}.dll", r.choice(&["dep", "Lib", "x-y.z"])), exports });
            m.features.insert("imports");
        }
        let tls = r.chance(0.4);
        let count = r.int(1, 5);
        let mut plans: Vec<Vec<Planned>> = vec![Vec::new(); count + 1];
        let mut number = 0;
        for (o, plan) in plans.iter_mut().enumerate().skip(1) {
            for _ in 0..r.int(1, 7) {
                number += 1;
                let what = match r.below(10) {
                    0..=3 => What::Code,
                    4..=7 => What::Data,
                    8 => What::Zero(r.choice(&[1, 4, 8, 24, 100, 4096, 70000, 0x0300_0000])),
                    _ if tls => What::Thread,
                    _ => What::Data,
                };
                let local = r.chance(0.25);
                let name = machine.symbol(&format!("{}it{number}", if local { "l" } else { "" }));
                let selection = matches!(what, What::Code | What::Data).then(|| r.choice(&[0, 0, 1, 2, 2, 5]));
                let selection = selection.filter(|&s| s != 0);
                match what {
                    What::Zero(size) => {
                        m.zeros.insert(name.clone(), size);
                        m.features.insert("zeros");
                    }
                    What::Thread => {
                        m.features.insert("tls");
                    }
                    What::Code | What::Data => {}
                }
                if !local && what == What::Thread {
                    m.threads.push(name.clone());
                } else if !local {
                    match what {
                        What::Code => m.functions.push(name.clone()),
                        What::Data => m.variables.push(name.clone()),
                        What::Zero(_) | What::Thread => {}
                    }
                    m.names.push(name.clone());
                }
                let _ = o;
                plan.push(Planned { name, what, local, selection, shared: 0 });
            }
            plan.retain(|p| !(p.local && p.what == What::Thread));
        }
        // Copies of a COMDAT in several objects.
        for d in 0..r.choice(&[0, 1, 2, 3]) {
            // Compilers choose the largest copy only of data. Of a function, both
            // linkers would keep the unwind records of the copies that they drop.
            let selection = r.choice(&[2u8, 2, 3, 4, 6]);
            let what = if selection == 6 { What::Data } else { r.choice(&[What::Code, What::Data]) };
            let name = machine.symbol(&format!("shareit{d}"));
            m.names.push(name.clone());
            if what == What::Code { &mut m.functions } else { &mut m.variables }.push(name.clone());
            m.features.insert("copies");
            for plan in &mut plans[1..] {
                if r.chance(0.7) {
                    plan.push(Planned {
                        name: name.clone(),
                        what,
                        local: false,
                        selection: Some(selection),
                        shared: 500 + d as u32,
                    });
                }
            }
            if !plans.iter().flatten().any(|p| p.name == name) {
                plans[1].push(Planned { name, what, local: false, selection: Some(2), shared: 0 });
            }
        }
        // Weak names: undefined ones with a default, and ones that may be overridden.
        let mut weak = Vec::new();
        for w in 0..r.choice(&[0, 0, 1, 2]) {
            let Some(default) = (!m.functions.is_empty()).then(|| r.choice(&m.functions)) else { break };
            let name = machine.symbol(&format!("weakit{w}"));
            weak.push((name.clone(), default, r.choice(&[1u32, 2, 3])));
            m.names.push(name);
            m.features.insert("weak");
        }
        m.names.push(machine.symbol("__ImageBase"));
        let mut absolute = Vec::new();
        if r.chance(0.15) {
            absolute.push(("absolute".to_owned(), r.choice(&[0x1234u32, 1, 0xf000_0000])));
            m.names.push("absolute".into());
            m.features.insert("absolute");
        }
        if r.chance(0.05) {
            m.names.push("missing".into());
            m.features.insert("missing");
        }
        let custom: Vec<&str> = {
            let k = r.int(1, 3);
            r.sample(&[".mine", ".robin", ".averylongsectionname", "plain", ".CRX", ".x"], k)
        };
        let start = r.int(3, 8);
        for (o, plan) in plans.iter().enumerate() {
            let mut object = if o == 0 { m.entry(r, start, tls)? } else { m.object(r, o, plan, &custom) };
            for (name, default, search) in &weak {
                if object.has(name) {
                    object.symbols.retain(|s| &s.name != name);
                    if !object.has(default) {
                        object.symbol(default, 0, 0, EXTERNAL, None);
                    }
                    object.symbol(name, 0, 0, WEAK_EXTERNAL, Some((default.clone(), *search)));
                }
            }
            for (name, value) in &absolute {
                if o == 1 {
                    object.symbols.retain(|s| &s.name != name);
                    object.symbol(name, *value, -1, EXTERNAL, None);
                }
            }
            // A section number needs more than sixteen bits from here on.
            if o > 0 && r.chance(0.002) {
                m.features.insert("many sections");
                object.big = true;
                for _ in 0..r.choice(&[0xfeff, 0xffff, 0x10010]) {
                    object.push(Section {
                        name: ".rdata".into(),
                        data: vec![0x55; 4],
                        characteristics: CONST | align_bits(4),
                        ..Section::default()
                    });
                }
                // What follows the many sections is found by its number.
                m.next += 1;
                let id = m.next;
                let mut data = MAGIC.to_vec();
                data.extend_from_slice(&id.to_le_bytes());
                let last = object.push(Section {
                    name: ".rdata".into(),
                    data: data.clone(),
                    characteristics: CONST | align_bits(4),
                    ..Section::default()
                });
                let name = machine.symbol("lastit");
                object.symbol(&name, 0, last, EXTERNAL, None);
                m.variables.push(name);
                m.items
                    .insert(id, Item { id, section: ".rdata".into(), comdat: false, align: 4, data, refs: Vec::new() });
            }
            m.objects.push(object);
        }
        Ok(m)
    }

    /// The first object: the entry point and what a C runtime would add.
    fn entry(&mut self, r: &mut Rng, refs: usize, tls: bool) -> Result<Object> {
        let machine = self.machine;
        let mut object = Object::new(machine.code());
        let shape = Shape { section: ".text".into(), characteristics: CODE, align: 16 };
        self.next += 1;
        let id = self.next;
        let mut data = MAGIC.to_vec();
        data.extend_from_slice(&id.to_le_bytes());
        let refs = self.refs(r, refs, true, &[], &mut data);
        while !data.len().is_multiple_of(4) {
            data.push(0xcc);
        }
        let relocations = self.relocations(&refs, 0);
        let text = object.push(Section {
            name: shape.section.clone(),
            data: data.clone(),
            characteristics: CODE | align_bits(16),
            relocations,
            ..Section::default()
        });
        object.symbol(&machine.symbol("start"), 0, text, EXTERNAL, None);
        if machine == Machine::X86 {
            // DLL entry points take twelve bytes of arguments.
            object.symbol("_start@12", 0, text, EXTERNAL, None);
        }
        self.items.insert(id, Item { id, section: shape.section, comdat: false, align: 16, data, refs });
        if tls {
            self.thread_directory(r, &mut object);
        }
        if r.chance(0.4) {
            self.load_config(r, &mut object);
        }
        let wanted: BTreeSet<String> =
            object.sections.iter().flat_map(|s| &s.relocations).map(|x| x.1.clone()).collect();
        for name in wanted {
            if !name.starts_with('\u{1}') && !object.has(&name) {
                object.symbol(&name, 0, 0, EXTERNAL, None);
            }
        }
        Ok(object)
    }

    fn pointer(&self) -> u16 {
        match self.machine {
            Machine::X64 => 1,
            Machine::X86 => 6,
            Machine::Arm64 => 14,
        }
    }

    fn thread_directory(&mut self, r: &mut Rng, object: &mut Object) {
        let machine = self.machine;
        let w = machine.width();
        let bits = align_bits(w as u32);
        let start = object.section(".tls", vec![0; 4], DATA | align_bits(4), 0);
        let stop = object.section(".tls$ZZZ", vec![0; 4], DATA | align_bits(4), 0);
        let index = object.section(".data", vec![0; 4], DATA | align_bits(4), 0);
        let first = object.section(".CRT$XLA", vec![0; w], CONST | bits, 0);
        let last = object.section(".CRT$XLZ", vec![0; w], CONST | bits, 0);
        for (name, section) in
            [("_tls_start", start), ("_tls_end", stop), ("_tls_index", index), ("__xl_a", first), ("__xl_z", last)]
        {
            object.symbol(&machine.symbol(name), 0, section, EXTERNAL, None);
        }
        for _ in 0..r.int(0, 3) {
            if self.functions.is_empty() {
                break;
            }
            let target = r.choice(&self.functions);
            object.push(Section {
                name: r.choice(&[".CRT$XLB", ".CRT$XLC", ".CRT$XLY"]).into(),
                data: vec![0; w],
                characteristics: CONST | bits,
                relocations: vec![(0, target, self.pointer())],
                ..Section::default()
            });
        }
        let mut directory = vec![0; 4 * w + 8];
        directory[3 * w] = w as u8;
        directory[4 * w + 4..].copy_from_slice(&align_bits(r.choice(&[1, 8, 16])).to_le_bytes());
        let mut at = 0;
        let relocations = ["_tls_start", "_tls_end", "_tls_index", "__xl_a"]
            .map(|name| {
                let x = (at, machine.symbol(name), self.pointer());
                at += w as u32;
                x
            })
            .to_vec();
        let used = object.push(Section {
            name: r.choice(&[".rdata", ".rdata$T"]).into(),
            data: directory,
            characteristics: CONST | bits,
            relocations,
            ..Section::default()
        });
        object.symbol(&machine.symbol("_tls_used"), 0, used, EXTERNAL, None);
        self.features.insert("tls-directory");
    }

    fn load_config(&mut self, r: &mut Rng, object: &mut Object) {
        let machine = self.machine;
        self.features.insert("load-config");
        let cookie = object.section(".data", vec![0x55; machine.width()], DATA | align_bits(8), 0);
        object.symbol(&machine.symbol("__security_cookie"), 0, cookie, EXTERNAL, None);
        let wide = machine != Machine::X86;
        let size = if wide { r.choice(&[112u32, 148, 192, 280, 320]) } else { r.choice(&[72u32, 92, 120, 172, 192]) };
        let mut data = vec![0; size as usize];
        data[..4].copy_from_slice(&size.to_le_bytes());
        // Positions of the fields of a 64-bit and a 32-bit image.
        let fields: &[(u32, u32, &str)] = &[
            (88, 60, "__security_cookie"),
            (96, 64, "__safe_se_handler_table"),
            (104, 68, "__safe_se_handler_count"),
            (128, 80, "__guard_fids_table"),
            (136, 84, "__guard_fids_count"),
            (144, 88, "__guard_flags"),
            (160, 104, "__guard_iat_table"),
            (168, 108, "__guard_iat_count"),
            (176, 112, "__guard_longjmp_table"),
            (184, 116, "__guard_longjmp_count"),
            (264, 164, "__guard_eh_cont_table"),
            (272, 168, "__guard_eh_cont_count"),
        ];
        let mut relocations = Vec::new();
        for &(long, short, name) in fields {
            let at = if wide { long } else { short };
            if wide && name.starts_with("__safe") {
                continue;
            }
            let flags = name == "__guard_flags";
            let kind = match machine {
                Machine::X64 if flags => 2,
                Machine::Arm64 if flags => 1,
                Machine::X64 | Machine::Arm64 | Machine::X86 => self.pointer(),
            };
            if at + if flags { 4 } else { machine.width() as u32 } <= size {
                relocations.push((at, machine.symbol(name), kind));
            }
        }
        let used = object.push(Section {
            name: ".rdata".into(),
            data,
            characteristics: CONST | align_bits(8),
            relocations,
            ..Section::default()
        });
        object.symbol(&machine.symbol("_load_config_used"), 0, used, EXTERNAL, None);
    }

    /// Mark objects as compiled for control flow guard or SafeSEH, and name targets.
    pub fn guard(&mut self, r: &mut Rng) {
        // LLD leaves out the thunk that loads an import by ordinal, although
        // calls may reach it like any other.
        let unnamed: Vec<String> = (self.libraries.iter().flat_map(|l| &l.exports))
            .filter(|x| x.2 == "NONAME")
            .map(|x| format!("__imp_{}", self.machine.symbol(&x.0)))
            .collect();
        self.features.insert("guard");
        for object in &mut self.objects {
            if r.chance(0.2) {
                continue;
            }
            let mut features = 0x800;
            if self.machine == Machine::X86 {
                features |= 1;
            }
            if r.chance(0.5) {
                features |= 0x4000;
            }
            object.symbol("@feat.00", features, -1, STATIC, None);
            let functions: Vec<String> = object
                .symbols
                .iter()
                .filter(|s| s.section > 0 && object.sections[s.section as usize - 1].characteristics & 0x20 != 0)
                .map(|s| s.name.clone())
                .collect();
            let imports: Vec<String> = (object.symbols.iter().map(|s| s.name.clone()))
                .filter(|name| name.starts_with("__imp_") && !unnamed.contains(name))
                .collect();
            for (section, names) in [
                (".gfids$y", &functions),
                (".gljmp$y", &functions),
                (".gehcont$y", &functions),
                (".giats$y", &imports),
                (".sxdata", &functions),
            ] {
                let x86 = section == ".sxdata";
                let names: Vec<String> = names.iter().filter(|_| r.chance(0.5)).cloned().collect();
                if names.is_empty() || x86 != (self.machine == Machine::X86) && x86 || r.chance(0.3) {
                    continue;
                }
                object.push(Section {
                    name: section.into(),
                    characteristics: if x86 { 0x200 } else { CONST } | align_bits(4),
                    indices: names,
                    ..Section::default()
                });
            }
        }
    }
}
