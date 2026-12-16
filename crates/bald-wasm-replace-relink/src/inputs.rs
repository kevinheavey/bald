//! The link's inputs as a re-placing patch pulls from them: each mapped,
//! and each archive's symbol map searched, only once a patch needs it.
use bald_wasm_replace_check::Inputs;
use hashbrown::HashMap;
use std::cell::OnceCell;

pub(crate) struct LinkInputs<'c, 'p> {
    current: &'c dyn Fn() -> Vec<&'p str>,
    /// The direct inputs, and their indices by stable name.
    paths: OnceCell<(Vec<&'p str>, HashMap<String, usize>)>,
    maps: OnceCell<Vec<OnceCell<Option<memmap2::Mmap>>>>,
}

impl<'c, 'p> LinkInputs<'c, 'p> {
    pub(crate) fn new(current: &'c dyn Fn() -> Vec<&'p str>) -> Self {
        LinkInputs { current, paths: OnceCell::new(), maps: OnceCell::new() }
    }

    fn paths(&self) -> &(Vec<&'p str>, HashMap<String, usize>) {
        self.paths.get_or_init(|| {
            let list = (self.current)();
            let index = list.iter().enumerate().map(|(i, p)| (bald_input_name::stable_input_name(p).into_owned(), i));
            let index = index.collect();
            (list, index)
        })
    }

    fn map(&self, i: usize) -> Option<&[u8]> {
        let (list, _) = self.paths();
        let cell = &self.maps.get_or_init(|| list.iter().map(|_| OnceCell::new()).collect())[i];
        // SAFETY: a read-only view of an input the proof found unchanged.
        let map = cell.get_or_init(|| unsafe { memmap2::Mmap::map(&std::fs::File::open(list[i]).ok()?) }.ok());
        Some(&map.as_ref()?[..])
    }
}

/// An archive's symbol table by name: the header offsets of the members
/// that define each, in table order.
type Table<'b> = HashMap<&'b [u8], Vec<usize>>;

fn table(bytes: &[u8]) -> Option<Table<'_>> {
    let mut table: Table<'_> = HashMap::new();
    entries(bytes)?.for_each(|(name, at)| table.entry(name).or_default().push(at));
    Some(table)
}

/// Each name archive `bytes`' symbol table has, with its member's offset.
pub(crate) fn symbol_map(bytes: &[u8]) -> Option<Vec<(&str, usize)>> {
    Some(entries(bytes)?.filter_map(|(name, at)| Some((std::str::from_utf8(name).ok()?, at))).collect())
}

/// The GNU symbol table's entries: each name and its member's offset.
fn entries(bytes: &[u8]) -> Option<impl Iterator<Item = (&[u8], usize)>> {
    let header = bald_ar::Header::at(bytes, bald_ar::ARCHIVE_MAGIC.len()).ok()?;
    let wide = match header.name_field() {
        f if f.starts_with(b"/ ") => false,
        f if f.starts_with(b"/SYM64/") => true,
        _ => return None,
    };
    let size = bald_ar::decimal_field(header.size_field())?;
    let table = bald_ar::member_body(bytes, header.body_start(), size)?;
    let width = if wide { 8 } else { 4 };
    let word = move |at: usize| -> Option<usize> {
        let field = table.get(at..at + width)?;
        let mut value = 0usize;
        for &b in field {
            value = value.checked_mul(256)? | usize::from(b);
        }
        Some(value)
    };
    let count = word(0)?;
    let strings = table.get(width * (count + 1)..)?;
    // Each name ends in a NUL: slot `i` is the `i`th of them.
    let names = strings.split(|&b| b == 0).take(count).enumerate();
    Some(names.filter_map(move |(slot, name)| Some((name, word(width * (slot + 1))?))))
}

/// Member `at` of archive `bytes`: its name and contents.
fn member_at(bytes: &[u8], at: usize) -> Option<(&[u8], &[u8])> {
    let mut long_names: &[u8] = &[];
    let mut next = bald_ar::ARCHIVE_MAGIC.len();
    // The long-name table comes before the members that use it.
    while next < at {
        let member = bald_ar::Header::at(bytes, next).ok()?.regular_member(bytes, &mut long_names)?;
        if member.name.is_some() {
            break;
        }
        next = member.next;
    }
    let member = bald_ar::Header::at(bytes, at).ok()?.regular_member(bytes, &mut long_names)?;
    Some((member.name?, member.data))
}

/// The link's inputs, naming each archive member as the state does: a
/// rebuilt archive's by the state's member of its key (`keys`).
/// A patch may ask after thousands of names: each archive's symbol table
/// is read into a map once, when first searched.
pub(crate) struct Pulls<'a, 'c, 'p> {
    inputs: &'a LinkInputs<'c, 'p>,
    recorded: &'a dyn Fn(&str) -> Option<String>,
    tables: OnceCell<Vec<OnceCell<Option<Table<'a>>>>>,
}

impl<'a, 'c, 'p> Pulls<'a, 'c, 'p> {
    pub(crate) fn new(inputs: &'a LinkInputs<'c, 'p>, recorded: &'a dyn Fn(&str) -> Option<String>) -> Self {
        Pulls { inputs, recorded, tables: OnceCell::new() }
    }

    fn named(&self, path: &str, at: usize, name: &str) -> String {
        let unique = format!("{path}(at {at}:{name})");
        (self.recorded)(&unique).unwrap_or_else(|| bald_input_name::stable_input_name(&unique).into_owned())
    }

    /// Each archive among the inputs, in order: its path, bytes, and the
    /// members that define `symbol` in it.
    fn defining(&self, symbol: &str) -> impl Iterator<Item = (&'p str, &'a [u8], &[usize])> {
        let (list, _) = self.inputs.paths();
        let tables = self.tables.get_or_init(|| list.iter().map(|_| OnceCell::new()).collect());
        list.iter().zip(tables).enumerate().filter_map(move |(i, (&path, cell))| {
            let bytes = self.inputs.map(i).filter(|b| b.starts_with(bald_ar::ARCHIVE_MAGIC))?;
            let at = cell.get_or_init(|| table(bytes)).as_ref()?.get(symbol.as_bytes())?;
            Some((path, bytes, at.as_slice()))
        })
    }
}

impl<'a, 'c, 'p> Inputs<'a> for Pulls<'a, 'c, 'p> {
    fn open(&self, name: &str) -> Option<(String, &'a [u8])> {
        let i = *self.inputs.paths().1.get(name)?;
        Some((self.inputs.paths().0[i].to_owned(), self.inputs.map(i)?))
    }

    fn member(&self, symbol: &str) -> Option<(String, &'a [u8])> {
        let (path, bytes, at) = self.defining(symbol).next()?;
        let (name, data) = member_at(bytes, at[0])?;
        Some((self.named(path, at[0], std::str::from_utf8(name).ok()?), data))
    }

    fn members(&self, symbol: &str) -> Vec<String> {
        let mut found = Vec::new();
        for (path, bytes, at) in self.defining(symbol) {
            for &at in at {
                let Some(name) = member_at(bytes, at).and_then(|(name, _)| std::str::from_utf8(name).ok()) else {
                    continue;
                };
                found.push(self.named(path, at, name));
            }
        }
        found
    }
}
