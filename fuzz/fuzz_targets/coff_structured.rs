#![no_main]
use libfuzzer_sys::fuzz_target;
mod coff_exercise;

const UNINITIALIZED: u32 = 0x80;
const MANY_RELOCATIONS: u32 = 0x0100_0000; // IMAGE_SCN_LNK_NRELOC_OVFL
const EXTERNAL: u8 = 2;
const STATIC: u8 = 3;
const WEAK_EXTERNAL: u8 = 105;
const BIGOBJ_CLASS: [u8; 16] = *b"\xc7\xa1\xba\xd1\xee\xba\xa9\x4b\xaf\x20\xfa\xf6\x6a\xa4\xdc\xb8";

/// The fuzzer's choices; an exhausted input chooses 0.
struct Choices<'a>(&'a [u8]);

impl Choices<'_> {
    fn byte(&mut self) -> u8 {
        let Some((&first, rest)) = self.0.split_first() else { return 0 };
        self.0 = rest;
        first
    }

    fn below(&mut self, limit: usize) -> usize {
        usize::from(self.byte()) % limit
    }

    /// Contents that differ from place to place, for one byte of input: a
    /// short input still reaches the last symbol.
    fn contents(&mut self, size: usize) -> Vec<u8> {
        let first = self.byte();
        (0..size).map(|at| (usize::from(first) + at * 7) as u8).collect()
    }

    /// A name whose length is on either side of the inline limit of 8.
    fn name(&mut self, prefix: &str, number: usize) -> Vec<u8> {
        let mut name = format!("{prefix}{number}").into_bytes();
        name.resize(name.len() + self.below(12), b'a' + self.byte() % 26);
        name
    }
}

/// What the parser must find in an object.
struct Expected {
    machine: u16,
    sections: Vec<Section>,
    /// One entry a symbol; auxiliary records take the indices in between.
    symbols: Vec<Symbol>,
    directive: Option<Vec<u8>>,
}

struct Section {
    name: Vec<u8>,
    characteristics: u32,
    size: usize,
    data: Vec<u8>,
    /// Address, symbol-table index and type.
    relocations: Vec<(u32, u32, u16)>,
}

struct Symbol {
    index: usize,
    name: Vec<u8>,
    value: u32,
    section: i32,
    kind: u16,
    class: u8,
    /// Auxiliary records, without the padding of a bigobj record.
    aux: Vec<[u8; 18]>,
}

/// The string table: its size, then the names.
struct Strings(Vec<u8>);

impl Strings {
    fn add(&mut self, name: &[u8]) -> usize {
        let at = self.0.len();
        self.0.extend_from_slice(name);
        self.0.push(0);
        at
    }
}

fn inline_name(name: &[u8]) -> [u8; 8] {
    let mut field = [0; 8];
    field[..name.len()].copy_from_slice(name);
    field
}

/// `/<decimal offset>`, or `//<six base64 digits>`.
fn section_name_field(name: &[u8], strings: &mut Strings, base64: bool) -> [u8; 8] {
    if name.len() <= 8 {
        return inline_name(name);
    }
    let offset = strings.add(name);
    if !base64 {
        return inline_name(format!("/{offset}").as_bytes());
    }
    let digits = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut field = *b"//AAAAAA";
    for (place, digit) in field[2..].iter_mut().rev().enumerate() {
        *digit = digits[offset >> (6 * place) & 63];
    }
    field
}

fn sections(choices: &mut Choices<'_>) -> Vec<Section> {
    let count = choices.below(4) + 1;
    let section = |number| {
        let size = choices.below(64);
        let uninitialized = choices.byte() % 8 == 7;
        // Alignments 1 to 8192, and COMDAT.
        let alignment = (choices.below(14) as u32 + 1) << 20;
        let comdat = u32::from(choices.byte() & 1) << 12;
        let kind = if uninitialized { UNINITIALIZED } else { 0x40 };
        let data = if uninitialized { Vec::new() } else { choices.contents(size) };
        let name = choices.name(".s", number);
        Section { name, characteristics: 0x4000_0000 | alignment | comdat | kind, size, data, relocations: Vec::new() }
    };
    (0..count).map(section).collect()
}

fn symbols(choices: &mut Choices<'_>, sections: usize) -> Vec<Symbol> {
    let mut index = 0;
    let mut symbols = Vec::new();
    for number in 0..choices.below(8) + 1 {
        let name = choices.name("s", number);
        let value = u32::from_be_bytes([choices.byte(), 0, 0, number as u8]);
        let kind = u16::from(choices.byte() & 1) << 5; // a function
        let mut aux = choices.contents(2 * 18).as_chunks::<18>().0.to_vec();
        let defined = choices.below(sections) as i32 + 1;
        let (section, class) = match choices.byte() % 6 {
            0 => (defined, EXTERNAL),
            1 => (0, EXTERNAL),
            2 => (-1, STATIC), // absolute
            3 => (-2, 103),    // debugging: a file name
            4 => (defined, STATIC),
            _ => (0, WEAK_EXTERNAL),
        };
        // A weak external needs its record: the fallback symbol and a search type.
        aux.truncate(if class == WEAK_EXTERNAL { 1 } else { choices.below(3) });
        let records = aux.len();
        symbols.push(Symbol { index, name, value, section, kind, class, aux });
        index += 1 + records;
    }
    symbols
}

fn structured_object(choices: &mut Choices<'_>) -> (Vec<u8>, Expected) {
    let form = choices.byte();
    let bigobj = form & 1 != 0;
    let base64 = form & 2 != 0;
    let machine = [0x8664, 0x014c, 0xaa64, 0xa641][usize::from(form >> 2 & 3)];
    let mut sections = sections(choices);
    let symbols = symbols(choices, sections.len());
    let directive = (form & 16 != 0).then(|| choices.name("lib", 0));
    if let Some(library) = &directive {
        let data = [b"/DEFAULTLIB:", library.as_slice()].concat();
        let characteristics = 0x0010_0a00;
        let (name, size) = (b".drectve".to_vec(), data.len());
        sections.push(Section { name, characteristics, size, data, relocations: Vec::new() });
    }
    let records = symbols.last().map_or(0, |last| last.index + 1 + last.aux.len());
    for (number, section) in sections.iter_mut().enumerate() {
        // Rarely more than the 16-bit count holds, for its size.
        let count = if form == 0xff && number == 0 { 0xffff + choices.below(3) } else { choices.below(5) };
        let (base, kind) = (u32::from_be_bytes([choices.byte(), 0, 0, 0]), u16::from(choices.byte()));
        section.relocations = (0..count as u32)
            .map(|at| (base.wrapping_add(at), symbols[(at as usize + number) % symbols.len()].index as u32, kind))
            .collect();
    }

    let mut strings = Strings(vec![0; 4]);
    let header_size = if bigobj { 56 } else { 20 };
    let mut headers = Vec::new();
    let mut contents = Vec::new();
    let contents_at = header_size + 40 * sections.len();
    for section in &mut sections {
        let data_at = if section.data.is_empty() { 0 } else { contents_at + contents.len() };
        contents.extend_from_slice(&section.data);
        let relocations_at = if section.relocations.is_empty() { 0 } else { contents_at + contents.len() };
        let mut count = section.relocations.len();
        if count >= 0xffff {
            section.characteristics |= MANY_RELOCATIONS;
            contents.extend_from_slice(&(count as u32 + 1).to_le_bytes());
            contents.extend_from_slice(&[0; 6]);
            count = 0xffff;
        }
        for (address, symbol, kind) in &section.relocations {
            contents.extend_from_slice(&address.to_le_bytes());
            contents.extend_from_slice(&symbol.to_le_bytes());
            contents.extend_from_slice(&kind.to_le_bytes());
        }
        headers.extend_from_slice(&section_name_field(&section.name, &mut strings, base64));
        for field in [0, 0, section.size, data_at, relocations_at, 0] {
            headers.extend_from_slice(&(field as u32).to_le_bytes());
        }
        headers.extend_from_slice(&(count as u32).to_le_bytes()); // and no line numbers
        headers.extend_from_slice(&section.characteristics.to_le_bytes());
    }

    let mut table = Vec::new();
    for symbol in &symbols {
        if symbol.name.len() <= 8 {
            table.extend_from_slice(&inline_name(&symbol.name));
        } else {
            table.extend_from_slice(&[0; 4]);
            table.extend_from_slice(&(strings.add(&symbol.name) as u32).to_le_bytes());
        }
        table.extend_from_slice(&symbol.value.to_le_bytes());
        table.extend_from_slice(&symbol.section.to_le_bytes()[..if bigobj { 4 } else { 2 }]);
        table.extend_from_slice(&symbol.kind.to_le_bytes());
        table.extend_from_slice(&[symbol.class, symbol.aux.len() as u8]);
        for record in &symbol.aux {
            table.extend_from_slice(record);
            table.extend_from_slice(&[0; 2][..if bigobj { 2 } else { 0 }]);
        }
    }
    let size = strings.0.len() as u32;
    strings.0[..4].copy_from_slice(&size.to_le_bytes());

    let (section_count, symbols_at) = (sections.len() as u32, (contents_at + contents.len()) as u32);
    let mut object = Vec::new();
    if bigobj {
        object.extend_from_slice(&[0, 0, 0xff, 0xff, 2, 0]);
        object.extend_from_slice(&u16::to_le_bytes(machine));
        object.extend_from_slice(&[0; 4]);
        object.extend_from_slice(&BIGOBJ_CLASS);
        object.extend_from_slice(&[0; 16]);
        object.extend_from_slice(&section_count.to_le_bytes());
        object.extend_from_slice(&symbols_at.to_le_bytes());
        object.extend_from_slice(&(records as u32).to_le_bytes());
    } else {
        object.extend_from_slice(&u16::to_le_bytes(machine));
        object.extend_from_slice(&(section_count as u16).to_le_bytes());
        object.extend_from_slice(&[0; 4]);
        object.extend_from_slice(&symbols_at.to_le_bytes());
        object.extend_from_slice(&(records as u32).to_le_bytes());
        object.extend_from_slice(&[0; 4]);
    }
    for part in [headers, contents, table, strings.0] {
        object.extend_from_slice(&part);
    }
    (object, Expected { machine, sections, symbols, directive })
}

/// The parsed object holds what the producer wrote, and nothing else.
fn check(object: &bald_coff::CoffObject<'_>, expected: &Expected) {
    assert_eq!(object.header.machine, expected.machine);
    assert_eq!(object.sections.len(), expected.sections.len());
    for (index, (section, wanted)) in object.sections.iter().zip(&expected.sections).enumerate() {
        assert_eq!(object.section_name(section), wanted.name);
        assert_eq!(object.section_name_at(index), wanted.name);
        assert_eq!({ section.characteristics }, wanted.characteristics);
        assert_eq!(section.size_of_raw_data as usize, wanted.size);
        assert_eq!(object.section_data(section), wanted.data);
        assert_eq!(object.relocs(index).len(), wanted.relocations.len());
        for (relocation, wanted) in object.relocs(index).zip(&wanted.relocations) {
            let found = (relocation.virtual_address, relocation.symbol.index() as u32, relocation.rtype);
            assert_eq!(found, *wanted);
        }
    }

    let records = expected.symbols.last().map_or(0, |last| last.index + 1 + last.aux.len());
    assert_eq!(object.symbols.len(), records);
    let mut defined = 0;
    for wanted in &expected.symbols {
        let symbol = object.symbols.at(wanted.index);
        assert_eq!(object.symbol_name(&symbol), wanted.name);
        let found = (symbol.value, symbol.section_number, symbol.sym_type, symbol.storage_class);
        assert_eq!(found, (wanted.value, wanted.section, wanted.kind, wanted.class));
        assert_eq!(usize::from(symbol.aux_count), wanted.aux.len());
        let aux = object.first_aux_record(wanted.index).map(|record| &record[..18]);
        assert_eq!(aux, wanted.aux.first().map(|record| &record[..]));
        // Auxiliary records are no symbols.
        for padding in (wanted.index + 1..).take(wanted.aux.len()).map(|at| object.symbols.at(at)) {
            assert_eq!((padding.name_raw, padding.storage_class, padding.section_number), ([0; 8], 0, 0));
        }
        defined += usize::from(wanted.class == EXTERNAL && wanted.section > 0);
    }
    assert_eq!(object.defined_external_count(), defined);
    // An index of `CoffObject` comes from a relocation: check the by-index readers there.
    for relocation in (0..object.sections.len()).flat_map(|section| object.relocs(section).take(8)) {
        let wanted = expected.symbols.iter().find(|symbol| symbol.index == relocation.symbol.index()).unwrap();
        assert_eq!(object.symbol_name_at(relocation.symbol), wanted.name);
        let weak = object.weak_external(relocation.symbol).map(|(target, search)| (target.index() as u32, search));
        let word = |at: usize| u32::from_le_bytes(wanted.aux[0][at..at + 4].try_into().unwrap());
        assert_eq!(weak, (wanted.class == WEAK_EXTERNAL).then(|| (word(0), word(4))));
    }

    let directives: Vec<_> = object.directives().collect();
    let wanted: Vec<_> = expected.directive.iter().map(|library| (&b"DEFAULTLIB"[..], Some(&library[..]))).collect();
    assert_eq!(directives, wanted);
}

fuzz_target!(|data: &[u8]| {
    let mut choices = Choices(data);
    let (object, expected) = structured_object(&mut choices);
    let parsed = bald_coff::CoffObject::parse("structured.obj", &object)
        .expect("the structured COFF producer must emit a valid object");
    check(&parsed, &expected);
    coff_exercise::object(&object);

    // What the producer left over damages the object.
    let mut mutated = object;
    for mutation in choices.0.as_chunks::<3>().0 {
        let offset = usize::from(u16::from_le_bytes([mutation[0], mutation[1]])) % mutated.len();
        mutated[offset] ^= mutation[2];
    }
    coff_exercise::object(&mutated);
});
