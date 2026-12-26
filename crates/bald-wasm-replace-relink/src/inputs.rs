//! The link's inputs as a re-placing patch pulls from them: each mapped,
//! and each archive's symbol map searched, only once a patch needs it.
use bald_wasm_replace_selection::Inputs;
use hashbrown::HashMap;
use std::cell::OnceCell;

pub(crate) struct LinkInputs<'p> {
    opts: &'p bald_wasm_options::Options,
    /// Every input in command-line order, `-l` libraries as found, and
    /// each one's first index by stable name.
    paths: OnceCell<(Vec<&'p str>, HashMap<String, usize>)>,
    maps: OnceCell<Vec<OnceCell<Option<memmap2::Mmap>>>>,
}

impl<'p> LinkInputs<'p> {
    pub(crate) fn new(opts: &'p bald_wasm_options::Options) -> Self {
        LinkInputs { opts, paths: OnceCell::new(), maps: OnceCell::new() }
    }

    fn paths(&self) -> &(Vec<&'p str>, HashMap<String, usize>) {
        self.paths.get_or_init(|| {
            // (A path that is not UTF-8 cannot be opened under this name.)
            let list: Vec<&str> = self.opts.inputs.iter().map(|(p, _)| p.to_str().unwrap_or_default()).collect();
            let mut index = HashMap::with_capacity(list.len());
            for (i, path) in list.iter().enumerate() {
                index.entry(bald_input_name::stable_input_name(path).into_owned()).or_insert(i);
            }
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

    /// Whether [`Pulls`] sees what input `i`, not an archive with a symbol
    /// table, defines: an object the link always loads, which the state
    /// records, or an archive of no objects.
    fn known(&self, i: usize) -> bool {
        match self.map(i) {
            Some(bytes) if bytes.starts_with(bald_ar::ARCHIVE_MAGIC) => empty(bytes),
            Some(bytes) => {
                // A shared library's first section is `dylink.0`.
                let shared = bytes.get(8..32).is_some_and(|head| memchr::memmem::find(head, b"dylink").is_some());
                bytes.starts_with(b"\0asm") && !shared && !self.opts.lazy_inputs.contains(&i)
            }
            None => false,
        }
    }
}

/// Whether no member of archive `bytes` is an object or bitcode.
fn empty(bytes: &[u8]) -> bool {
    let (mut next, mut long_names) = (bald_ar::ARCHIVE_MAGIC.len(), &[][..]);
    while next < bytes.len() {
        let member = bald_ar::Header::at(bytes, next).ok().and_then(|h| h.regular_member(bytes, &mut long_names));
        let Some(member) = member else { return false };
        let code = [&b"\0asm"[..], b"BC\xC0\xDE", b"\xDE\xC0\x17\x0B"];
        if member.name.is_some() && code.iter().any(|magic| member.data.starts_with(magic)) {
            return false;
        }
        next = member.next;
    }
    true
}

/// A definition an archive's symbol table lists: the archive, by its place
/// among the archives, the place of the name's next one ([`LAST`]: none),
/// and the header offset of the member.
struct Offer {
    archive: u32,
    next: u32,
    at: usize,
}

const LAST: u32 = u32::MAX;

/// The archives' symbol tables: each name's first and last definition, in
/// the order of the archives and then of their tables, all of them, and the
/// names with several.
#[derive(Default)]
struct Tables<'b> {
    ends: HashMap<&'b [u8], (u32, u32)>,
    offers: Vec<Offer>,
    repeated: Vec<&'b [u8]>,
}

impl<'b> Tables<'b> {
    fn add(&mut self, archive: u32, bytes: &'b [u8]) {
        let Some(entries) = entries(bytes) else { return };
        // The table's own count of names, each of which has a NUL there.
        let count = entries.size_hint().1.unwrap_or(0).min(bytes.len());
        self.ends.reserve(count);
        self.offers.reserve(count);
        for (name, at) in entries {
            // (Every offer takes over four bytes of mapped archives.)
            let new = self.offers.len() as u32;
            let (_, last) = self.ends.entry(name).or_insert((new, new));
            let last = std::mem::replace(last, new);
            self.offers.push(Offer { archive, next: LAST, at });
            if last != new {
                self.repeated.push(name);
                self.offers[last as usize].next = new;
            }
        }
    }

    fn defining(&self, name: &[u8]) -> impl Iterator<Item = &Offer> {
        let first = self.ends.get(name).map(|&(first, _)| &self.offers[first as usize]);
        std::iter::successors(first, |offer| self.offers.get(offer.next as usize))
    }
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

/// An archive among the inputs: its index and path, and its bytes.
struct Archive<'a, 'p> {
    input: (usize, &'p str),
    bytes: &'a [u8],
}

/// The link's inputs, naming each archive member as the state does: a
/// rebuilt archive's by the state's member of its key (`keys`).
/// A patch may ask after thousands of names: the archives' symbol tables
/// are read into one map, when first searched.
pub(crate) struct Pulls<'a, 'p> {
    inputs: &'a LinkInputs<'p>,
    recorded: &'a dyn Fn(&str) -> Option<String>,
    archives: OnceCell<Vec<Archive<'a, 'p>>>,
    tables: OnceCell<Tables<'a>>,
    unsearched: OnceCell<Option<&'p str>>,
}

impl<'a, 'p> Pulls<'a, 'p> {
    pub(crate) fn new(inputs: &'a LinkInputs<'p>, recorded: &'a dyn Fn(&str) -> Option<String>) -> Self {
        let (archives, tables, unsearched) = Default::default();
        Pulls { inputs, recorded, archives, tables, unsearched }
    }

    fn named(&self, path: &str, at: usize, name: &str) -> String {
        let unique = format!("{path}(at {at}:{name})");
        (self.recorded)(&unique).unwrap_or_else(|| bald_input_name::stable_input_name(&unique).into_owned())
    }

    fn archives(&self) -> &[Archive<'a, 'p>] {
        self.archives.get_or_init(|| {
            let inputs = self.inputs.paths().0.iter().copied().enumerate();
            let archive = |input: (usize, &'p str)| {
                let bytes = self.inputs.map(input.0).filter(|b| b.starts_with(bald_ar::ARCHIVE_MAGIC))?;
                Some(Archive { input, bytes })
            };
            inputs.filter_map(archive).collect()
        })
    }

    fn tables(&self) -> &Tables<'a> {
        self.tables.get_or_init(|| {
            let mut tables = Tables::default();
            (0..).zip(self.archives()).for_each(|(i, archive)| tables.add(i, archive.bytes));
            tables
        })
    }

    /// Each archive member among the inputs that defines `symbol`, in
    /// order: its archive and its offset there.
    fn defining(&self, symbol: &str) -> impl Iterator<Item = (&Archive<'a, 'p>, usize)> {
        let offers = self.tables().defining(symbol.as_bytes());
        offers.map(|offer| (&self.archives()[offer.archive as usize], offer.at))
    }
}

impl<'a> Inputs<'a> for Pulls<'a, '_> {
    fn open(&self, name: &str) -> Option<(String, &'a [u8])> {
        let i = *self.inputs.paths().1.get(name)?;
        Some((self.inputs.paths().0[i].to_owned(), self.inputs.map(i)?))
    }

    fn member(&self, symbol: &str) -> Option<(String, &'a [u8])> {
        let (archive, at) = self.defining(symbol).next()?;
        let (name, data) = member_at(archive.bytes, at)?;
        Some((self.named(archive.input.1, at, std::str::from_utf8(name).ok()?), data))
    }

    fn members(&self, symbol: &str) -> Vec<String> {
        let name = |(archive, at): (&Archive<'_, '_>, usize)| {
            let (name, _) = member_at(archive.bytes, at)?;
            Some(self.named(archive.input.1, at, std::str::from_utf8(name).ok()?))
        };
        self.defining(symbol).filter_map(name).collect()
    }

    fn repeated(&self) -> Vec<&str> {
        self.tables().repeated.iter().filter_map(|name| std::str::from_utf8(name).ok()).collect()
    }

    fn unsearched(&self) -> Option<&str> {
        *self.unsearched.get_or_init(|| {
            let (list, _) = self.inputs.paths();
            let indexed = self.archives().iter().filter(|a| entries(a.bytes).is_some());
            let mut searched = indexed.map(|a| a.input.0).peekable();
            (0..list.len()).find(|&i| searched.next_if_eq(&i).is_none() && !self.inputs.known(i)).map(|i| list[i])
        })
    }

    fn offered_before(&self, symbol: &str, definer: &str) -> bool {
        if self.unsearched().is_some() {
            return true;
        }
        let member = definer.strip_suffix(')').and_then(|d| d.rsplit_once("(at "));
        let place = self.inputs.paths().1.get(member.map_or(definer, |(path, _)| path)).copied();
        // Most definers come before every archive.
        if place.is_some_and(|at| self.archives().first().is_none_or(|a| at < a.input.0)) {
            return false;
        }
        let mut offers = self.defining(symbol);
        let Some((archive, _)) = offers.next() else { return false };
        // The one member that offers it is the definer: reading the names
        // of members would fault in their pages.
        if member.is_some() && offers.next().is_none() {
            return false;
        }
        let first = archive.input.0;
        match place {
            Some(at) if first == at => self.member(symbol).is_none_or(|(name, _)| name != definer),
            Some(at) => first < at,
            None => true,
        }
    }
}

#[test]
fn a_name_has_all_its_definitions_in_order() {
    // An archive of only a symbol table, which lists `n` names in turn.
    let archive = |members: u32, n: u32| {
        let mut table = (members * n).to_be_bytes().to_vec();
        (0..members * n).for_each(|at| table.extend((at / n).to_be_bytes()));
        (0..members * n).for_each(|at| table.extend(format!("f{}\0", at % n).bytes()));
        let mut bytes = bald_ar::ARCHIVE_MAGIC.to_vec();
        bytes.extend(format!("{:<16}{:<32}{:<10}`\n", "/", 0, table.len()).bytes());
        bytes.extend(table);
        bytes
    };
    let (large, small) = (archive(100_000, 2), archive(3, 3));
    let mut tables = Tables::default();
    tables.add(0, &small);
    tables.add(1, &large);
    let offers = |name: &str| tables.defining(name.as_bytes()).map(|o| (o.archive, o.at)).collect::<Vec<_>>();
    let all: Vec<_> = (0..3).map(|at| (0, at)).chain((0..100_000).map(|at| (1, at))).collect();
    assert_eq!(offers("f0"), all);
    assert_eq!(offers("f1"), all);
    assert_eq!(offers("f2"), all[..3]);
    assert_eq!(offers("f3"), []);
    assert_eq!(tables.repeated.len(), 2 * 3 + 2 * 100_000);
}
