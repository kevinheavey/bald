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

/// The header offset of the member of archive `bytes` that its GNU symbol
/// map says defines `symbol`.
fn defining_member(bytes: &[u8], symbol: &str) -> Option<usize> {
    defining_members(bytes, symbol)?.next()
}

/// The offsets of the members an archive's symbol table says define
/// `symbol`, in table order.
fn defining_members<'b>(bytes: &'b [u8], symbol: &'b str) -> Option<impl Iterator<Item = usize> + 'b> {
    Some(entries(bytes)?.filter(move |&(name, _)| name == symbol.as_bytes()).map(|(_, at)| at))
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
pub(crate) struct Pulls<'a, 'c, 'p>(pub(crate) &'a LinkInputs<'c, 'p>, pub(crate) &'a dyn Fn(&str) -> Option<String>);

impl Pulls<'_, '_, '_> {
    fn named(&self, path: &str, at: usize, name: &str) -> String {
        let unique = format!("{path}(at {at}:{name})");
        (self.1)(&unique).unwrap_or_else(|| bald_input_name::stable_input_name(&unique).into_owned())
    }
}

impl<'a, 'c, 'p> Inputs<'a> for Pulls<'a, 'c, 'p> {
    fn open(&self, name: &str) -> Option<(String, &'a [u8])> {
        let i = *self.0.paths().1.get(name)?;
        Some((self.0.paths().0[i].to_owned(), self.0.map(i)?))
    }

    fn member(&self, symbol: &str) -> Option<(String, &'a [u8])> {
        let (list, _) = self.0.paths();
        for (i, path) in list.iter().enumerate() {
            let Some(bytes) = self.0.map(i).filter(|b| b.starts_with(bald_ar::ARCHIVE_MAGIC)) else { continue };
            let Some(at) = defining_member(bytes, symbol) else { continue };
            let (name, data) = member_at(bytes, at)?;
            return Some((self.named(path, at, std::str::from_utf8(name).ok()?), data));
        }
        None
    }

    fn members(&self, symbol: &str) -> Vec<String> {
        let (list, _) = self.0.paths();
        let mut found = Vec::new();
        for (i, path) in list.iter().enumerate() {
            let Some(bytes) = self.0.map(i).filter(|b| b.starts_with(bald_ar::ARCHIVE_MAGIC)) else { continue };
            for at in defining_members(bytes, symbol).into_iter().flatten() {
                let Some(name) = member_at(bytes, at).and_then(|(name, _)| std::str::from_utf8(name).ok()) else {
                    continue;
                };
                found.push(self.named(path, at, name));
            }
        }
        found
    }
}
