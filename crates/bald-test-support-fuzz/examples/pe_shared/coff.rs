//! A COFF object writer for shapes that no assembler spells.
use anyhow::{Context, Result};
use std::collections::BTreeMap;

pub const COMDAT: u32 = 0x1000;
pub const EXTERNAL: u8 = 2;
pub const STATIC: u8 = 3;
pub const WEAK_EXTERNAL: u8 = 105;

#[derive(Default, Clone)]
pub struct Section {
    pub name: String,
    pub data: Vec<u8>,
    /// Size of a section without contents.
    pub zeros: u32,
    pub characteristics: u32,
    /// Offset, symbol and type.
    pub relocations: Vec<(u32, String, u16)>,
    pub selection: u8,
    /// The number of the section an associative COMDAT follows.
    pub associate: i32,
    /// Symbols whose table indices are the contents, as in `.gfids$y`.
    pub indices: Vec<String>,
}

pub struct Symbol {
    pub name: String,
    pub value: u32,
    pub section: i32,
    pub class: u8,
    /// A weak external's default and search characteristic.
    pub weak: Option<(String, u32)>,
}

pub struct Object {
    pub machine: u16,
    /// Write the format with 32-bit section numbers.
    pub big: bool,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

/// The name by which relocations reach a section's own symbol.
pub fn section_symbol(number: i32) -> String {
    format!("\u{1}{number}")
}

struct Strings(Vec<u8>);
impl Strings {
    /// A name of at most eight bytes, or its offset in the string table.
    fn put(&mut self, name: &str) -> Result<[u8; 8], u32> {
        let mut field = [0; 8];
        if let Some(short) = field.get_mut(..name.len()) {
            short.copy_from_slice(name.as_bytes());
            return Ok(field);
        }
        let at = 4 + self.0.len() as u32;
        self.0.extend_from_slice(name.as_bytes());
        self.0.push(0);
        Err(at)
    }
}

impl Object {
    pub fn new(machine: u16) -> Self {
        Self { machine, big: false, sections: Vec::new(), symbols: Vec::new() }
    }
    /// Add a section and return its number.
    pub fn push(&mut self, section: Section) -> i32 {
        self.sections.push(section);
        self.sections.len() as i32
    }
    pub fn section(&mut self, name: &str, data: Vec<u8>, characteristics: u32, selection: u8) -> i32 {
        self.push(Section { name: name.to_owned(), data, characteristics, selection, ..Section::default() })
    }
    pub fn symbol(&mut self, name: &str, value: u32, section: i32, class: u8, weak: Option<(String, u32)>) {
        self.symbols.push(Symbol { name: name.to_owned(), value, section, class, weak });
    }
    pub fn has(&self, name: &str) -> bool {
        self.symbols.iter().any(|symbol| symbol.name == name)
    }

    /// Section symbols (with their COMDAT selection) first, then the rest.
    pub fn bytes(&self) -> Result<Vec<u8>> {
        let mut index = BTreeMap::new();
        let mut count = 2 * self.sections.len();
        for symbol in &self.symbols {
            index.entry(symbol.name.as_str()).or_insert(count);
            count += 1 + usize::from(symbol.weak.is_some());
        }
        let find = |name: &str| -> Result<u32> {
            Ok(match name.strip_prefix('\u{1}') {
                Some(number) => 2 * (number.parse::<u32>()? - 1),
                None => *index.get(name).with_context(|| format!("no symbol {name}"))? as u32,
            })
        };
        let start = if self.big { 56 } else { 20 };
        let headers = start + 40 * self.sections.len();
        let mut body = Vec::new();
        let mut table = Vec::new();
        let mut strings = Strings(Vec::new());
        for section in &self.sections {
            let mut data = section.data.clone();
            for name in &section.indices {
                data.extend_from_slice(&find(name)?.to_le_bytes());
            }
            let data_at = headers + body.len();
            body.extend_from_slice(&data);
            let relocations_at = headers + body.len();
            // A count that does not fit is in the first of the relocations.
            let count = section.relocations.len();
            let overflows = count >= 0xffff;
            if overflows {
                body.extend_from_slice(&(count as u32 + 1).to_le_bytes());
                body.extend_from_slice(&[0; 6]);
            }
            for (offset, name, kind) in &section.relocations {
                body.extend_from_slice(&offset.to_le_bytes());
                body.extend_from_slice(&find(name)?.to_le_bytes());
                body.extend_from_slice(&kind.to_le_bytes());
            }
            let mut header = [0u8; 40];
            match strings.put(&section.name) {
                Ok(short) => header[..8].copy_from_slice(&short),
                Err(at) => {
                    let text = format!("/{at}");
                    header[..text.len()].copy_from_slice(text.as_bytes());
                }
            }
            let size = if data.is_empty() { section.zeros } else { data.len() as u32 };
            header[16..20].copy_from_slice(&size.to_le_bytes());
            if !data.is_empty() {
                header[20..24].copy_from_slice(&(data_at as u32).to_le_bytes());
            }
            if count > 0 {
                header[24..28].copy_from_slice(&(relocations_at as u32).to_le_bytes());
            }
            header[32..34].copy_from_slice(&(count.min(0xffff) as u16).to_le_bytes());
            let characteristics = section.characteristics | if overflows { 0x0100_0000 } else { 0 };
            header[36..40].copy_from_slice(&characteristics.to_le_bytes());
            table.push(header);
        }
        let mut symbols = Vec::new();
        let width = if self.big { 20 } else { 18 };
        let mut put = |name: &str, value: u32, section: i32, class: u8, aux: Option<[u8; 18]>| {
            let end = symbols.len() + width;
            match strings.put(name) {
                Ok(short) => symbols.extend_from_slice(&short),
                Err(at) => {
                    symbols.extend_from_slice(&[0; 4]);
                    symbols.extend_from_slice(&at.to_le_bytes());
                }
            }
            symbols.extend_from_slice(&value.to_le_bytes());
            symbols.extend_from_slice(&section.to_le_bytes()[..if self.big { 4 } else { 2 }]);
            let code = section > 0 && self.sections[section as usize - 1].characteristics & 0x20 != 0;
            symbols.extend_from_slice(&(if class == EXTERNAL && code { 0x20u16 } else { 0 }).to_le_bytes());
            symbols.extend_from_slice(&[class, u8::from(aux.is_some())]);
            debug_assert_eq!(symbols.len(), end);
            if let Some(aux) = aux {
                symbols.extend_from_slice(&aux);
                symbols.resize(end + width, 0);
            }
        };
        for (i, section) in self.sections.iter().enumerate() {
            let mut aux = [0u8; 18];
            let size = (section.data.len() + 4 * section.indices.len()) as u32;
            aux[..4].copy_from_slice(&size.max(section.zeros).to_le_bytes());
            aux[4..6].copy_from_slice(&(section.relocations.len().min(0xffff) as u16).to_le_bytes());
            aux[12..14].copy_from_slice(&section.associate.to_le_bytes()[..2]);
            aux[14] = section.selection;
            aux[16..18].copy_from_slice(&section.associate.to_le_bytes()[2..]);
            put(&section.name, 0, i as i32 + 1, STATIC, Some(aux));
        }
        for symbol in &self.symbols {
            let aux = match &symbol.weak {
                Some((target, search)) => {
                    let mut aux = [0u8; 18];
                    aux[..4].copy_from_slice(&find(target)?.to_le_bytes());
                    aux[4..8].copy_from_slice(&search.to_le_bytes());
                    Some(aux)
                }
                None => None,
            };
            put(&symbol.name, symbol.value, symbol.section, symbol.class, aux);
        }
        let mut out = Vec::new();
        let count = self.sections.len() as u32;
        let symbols_at = (headers + body.len()) as u32;
        if self.big {
            out.extend_from_slice(&[0, 0, 0xff, 0xff, 2, 0]);
            out.extend_from_slice(&self.machine.to_le_bytes());
            out.extend_from_slice(&[0; 4]);
            out.extend_from_slice(&0x4ba9_baee_d1ba_a1c7u64.to_le_bytes());
            out.extend_from_slice(&0xb8dc_a46a_f6fa_20afu64.to_le_bytes());
            out.extend_from_slice(&[0; 16]);
            out.extend_from_slice(&count.to_le_bytes());
        } else {
            out.extend_from_slice(&self.machine.to_le_bytes());
            out.extend_from_slice(&u16::try_from(count)?.to_le_bytes());
            out.extend_from_slice(&[0; 4]);
        }
        out.extend_from_slice(&symbols_at.to_le_bytes());
        out.extend_from_slice(&((symbols.len() / width) as u32).to_le_bytes());
        if !self.big {
            out.extend_from_slice(&[0; 4]);
        }
        out.extend(table.iter().flatten());
        out.extend(body);
        out.extend(symbols);
        out.extend_from_slice(&(4 + strings.0.len() as u32).to_le_bytes());
        out.extend(strings.0);
        Ok(out)
    }
}
