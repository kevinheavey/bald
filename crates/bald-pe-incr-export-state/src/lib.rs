#![forbid(unsafe_code)]
//! What a patch needs to rebuild an lld-link DLL's export table when an
//! object's `/EXPORT` directives change (`bald_pe_incr_export_patch`).

use bald_cache_codec::{Cursor, write_blob as blob, write_usize as put};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Exports {
    /// A patch may rebuild the table: an lld-link DLL for x64 or ARM64
    /// whose exports all come from objects' `/EXPORT` directives, with no
    /// `.def` file, no exported-symbol options, no input `.edata`, no
    /// Control Flow Guard table and no `/OUTPUTDEF`. Otherwise a patch that
    /// changes an object's directives links in full.
    pub patchable: bool,
    pub mingw: bool,
    /// The name the export directory and the import library give the DLL.
    pub dll_name: Vec<u8>,
    /// The link exports every definition not excluded, so that `objects`
    /// holds `-exclude-symbols` too (`export_values`).
    pub automatic: bool,
    /// Sorted by object: each object's `export_values`.
    /// Objects without any are absent.
    pub objects: Vec<(u32, Vec<Vec<u8>>)>,
    /// Once a patch has rebuilt the table: (target key, address-table cell
    /// RVA) for each export, which every later patch rewrites in place of
    /// the full link's `Export` roots.
    pub cells: Option<Vec<(u128, u32)>>,
    /// The patch under way changed some object's directives (not recorded).
    pub changed: bool,
}

/// The options of the full link that decide whether a patch may rebuild
/// its export table (`Exports::patchable`).
pub struct Link<'a> {
    pub lld_link: bool,
    pub dll: bool,
    pub machine: u16,
    pub mingw: bool,
    pub guard_cf: bool,
    /// Command-line and `.def` export requests, or `--export-all-symbols`
    /// and automatic exports.
    pub other_exports: bool,
    /// `NewNames::exports_all`.
    pub automatic: bool,
    pub dll_name: &'a [u8],
}

/// An object's `/EXPORT` directive values in order. If the link exports
/// automatically, also its `-exclude-symbols`, first and closed by an empty
/// value; nothing else reads those.
pub fn export_values<'a>(
    object: &'a bald_coff::CoffObject<'_>,
    automatic: bool,
) -> impl Iterator<Item = &'a [u8]> + 'a {
    use bald_coff_directive_option::DirectiveOption::{ExcludeSymbols, Export};
    let mut excluded = automatic
        .then(|| object.directive_values(ExcludeSymbols).filter(|value| !value.is_empty()))
        .into_iter()
        .flatten()
        .peekable();
    let end = excluded.peek().map(|_| &b""[..]);
    excluded.chain(end).chain(object.directive_values(Export))
}

impl Exports {
    pub fn record(objects: &[bald_coff::CoffObject<'_>], link: Link<'_>) -> Self {
        let eligible = link.lld_link && link.dll && !link.guard_cf && !link.other_exports;
        let mut input_edata = false;
        let mut recorded = Vec::new();
        for (oi, object) in objects.iter().enumerate() {
            // Only where the table could be patched: other links skip the scan.
            input_edata |= eligible && (0..object.sections.len()).any(|si| object.section_name_at(si) == b".edata");
            let values: Vec<Vec<u8>> = export_values(object, link.automatic).map(<[u8]>::to_vec).collect();
            if !values.is_empty() {
                recorded.push((oi as u32, values));
            }
        }
        Exports {
            patchable: eligible
                && matches!(
                    link.machine,
                    bald_coff_types::IMAGE_FILE_MACHINE_AMD64 | bald_coff_types::IMAGE_FILE_MACHINE_ARM64
                )
                && !input_edata,
            mingw: link.mingw,
            automatic: link.automatic,
            dll_name: link.dll_name.to_vec(),
            objects: recorded,
            cells: None,
            changed: false,
        }
    }

    pub fn of(&self, object: u32) -> &[Vec<u8>] {
        self.objects.binary_search_by_key(&object, |(o, _)| *o).map_or(&[], |at| &self.objects[at].1)
    }

    /// Replace an object's directive values; true if they differ.
    pub fn update(&mut self, object: u32, values: Vec<Vec<u8>>) -> bool {
        match self.objects.binary_search_by_key(&object, |(o, _)| *o) {
            Ok(at) if self.objects[at].1 == values => false,
            Ok(at) if values.is_empty() => {
                self.objects.remove(at);
                true
            }
            Ok(at) => {
                self.objects[at].1 = values;
                true
            }
            Err(_) if values.is_empty() => false,
            Err(at) => {
                self.objects.insert(at, (object, values));
                true
            }
        }
    }

    pub fn encode_option(this: Option<&Self>, out: &mut Vec<u8>) {
        let Some(this) = this else {
            return put(out, 0);
        };
        put(
            out,
            1 | usize::from(this.patchable) << 1 | usize::from(this.mingw) << 2 | usize::from(this.automatic) << 3,
        );
        blob(out, &this.dll_name);
        put(out, this.objects.len());
        for (object, values) in &this.objects {
            out.extend_from_slice(&object.to_le_bytes());
            put(out, values.len());
            for value in values {
                blob(out, value);
            }
        }
        put(out, this.cells.as_ref().map_or(0, |cells| cells.len() + 1));
        for (key, cell) in this.cells.iter().flatten() {
            out.extend_from_slice(&key.to_le_bytes());
            out.extend_from_slice(&cell.to_le_bytes());
        }
    }

    pub fn decode_option(c: &mut Cursor<'_>) -> Option<Option<Self>> {
        let flags = c.num()?;
        if flags == 0 {
            return Some(None);
        }
        let dll_name = c.blob()?.to_vec();
        let objects = c.list::<5, _>(|c| {
            let object = u32::from_le_bytes(c.array::<4>()?);
            Some((object, c.list::<1, _>(|c| Some(c.blob()?.to_vec()))?))
        })?;
        let cells = match c.num()? {
            0 => None,
            n => Some(
                (1..n)
                    .map(|_| Some((u128::from_le_bytes(c.array::<16>()?), u32::from_le_bytes(c.array::<4>()?))))
                    .collect::<Option<Vec<_>>>()?,
            ),
        };
        objects.is_sorted_by(|a, b| a.0 < b.0).then_some(Some(Exports {
            patchable: flags & 2 != 0,
            mingw: flags & 4 != 0,
            automatic: flags & 8 != 0,
            dll_name,
            objects,
            cells,
            changed: false,
        }))
    }
}

/// Names a patch may not simply add.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NewNames {
    /// The image exports every eligible external definition (GNU-style
    /// automatic exports or `--export-all-symbols`): a new name is an export.
    pub exports_all: bool,
    /// `/FORCE` left references undefined, and no record lists their users.
    pub undefined: bool,
    /// Sorted hashes of names that LTO inputs define but the image lacks.
    /// Generated code may hold their weak definitions inlined, which a new
    /// strong one replaces. A chance match only costs a full link.
    lto: Vec<u32>,
    /// What the import library calls data, in an image linked by GNU ld's
    /// rules: what has no function type, as its section does not decide.
    gnu_data: Option<Vec<u64>>,
}

impl NewNames {
    /// `gone` are the keys of the names LTO used up.
    pub fn new(exports_all: bool, gone: impl Iterator<Item = u128>) -> Self {
        let mut lto: Vec<u32> = gone.map(|key| key as u32).collect();
        lto.sort_unstable();
        lto.dedup();
        Self { exports_all, undefined: false, lto, gnu_data: None }
    }

    /// Whether only a full link can define a new name.
    pub fn refused(&self) -> bool {
        self.exports_all || self.undefined
    }

    /// Record the names `objects` define without a function type, for an
    /// image linked by GNU ld's rules.
    pub fn by_type(mut self, objects: &[bald_coff::CoffObject<'_>], key: impl Fn(&[u8]) -> u128) -> Self {
        let mut data = Vec::new();
        for object in objects.iter().filter(|_| self.exports_all) {
            let names = object.symbols.iter().filter(|symbol| {
                symbol.section_number > 0
                    && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                    && !bald_coff_types::is_function_type(symbol.sym_type)
            });
            data.extend(names.map(|symbol| key(object.symbol_name(&symbol)) as u64));
        }
        data.sort_unstable();
        data.dedup();
        self.gnu_data = Some(data);
        self
    }

    pub fn gnu(&self) -> bool {
        self.gnu_data.is_some()
    }

    /// Whether a name the image exports by GNU ld's rules is data.
    pub fn is_gnu_data(&self, key: u128) -> bool {
        self.gnu_data.as_ref().is_some_and(|data| data.binary_search(&(key as u64)).is_ok())
    }

    pub fn has_lto(&self) -> bool {
        !self.lto.is_empty()
    }

    pub fn used_by_lto(&self, key: u128) -> bool {
        self.lto.binary_search(&(key as u32)).is_ok()
    }

    pub fn encode(&self, out: &mut Vec<u8>) {
        put(out, usize::from(self.exports_all) | usize::from(self.undefined) << 1);
        put(out, self.lto.len());
        self.lto.iter().for_each(|hash| out.extend_from_slice(&hash.to_le_bytes()));
        put(out, usize::from(self.gnu()));
        if let Some(data) = &self.gnu_data {
            put(out, data.len());
            data.iter().for_each(|hash| out.extend_from_slice(&hash.to_le_bytes()));
        }
    }

    pub fn decode(c: &mut Cursor<'_>) -> Option<Self> {
        let flags = c.num()?;
        let lto = c.list::<4, _>(|c| Some(u32::from_le_bytes(c.array::<4>()?)))?;
        let gnu_data = match c.num()? {
            0 => None,
            _ => Some(c.list::<8, _>(|c| Some(u64::from_le_bytes(c.array::<8>()?)))?),
        };
        let sorted = lto.is_sorted() && gnu_data.iter().all(|data| data.is_sorted());
        sorted.then_some(Self { exports_all: flags & 1 != 0, undefined: flags & 2 != 0, lto, gnu_data })
    }
}

#[test]
fn new_names_round_trip() {
    let names = NewNames::new(true, [9u128, 3, 9].into_iter());
    let mut out = Vec::new();
    names.encode(&mut out);
    assert_eq!(NewNames::decode(&mut Cursor::new(&out)), Some(names.clone()));
    assert!(names.used_by_lto(3) && !names.used_by_lto(4));
    assert!(!names.gnu());
    let names = NewNames { gnu_data: Some(vec![2, 5]), ..names };
    let mut out = Vec::new();
    names.encode(&mut out);
    assert_eq!(NewNames::decode(&mut Cursor::new(&out)), Some(names.clone()));
    assert!(names.gnu() && names.is_gnu_data(5) && !names.is_gnu_data(4));
}

#[test]
fn round_trip() {
    let exports = Exports {
        patchable: true,
        automatic: true,
        mingw: false,
        dll_name: b"a.dll".to_vec(),
        objects: vec![(1, vec![b"f".to_vec()]), (4, vec![b"g,DATA".to_vec(), b"h".to_vec()])],
        cells: Some(vec![(7, 0x1000)]),
        changed: false,
    };
    let mut out = Vec::new();
    Exports::encode_option(Some(&exports), &mut out);
    assert_eq!(Exports::decode_option(&mut Cursor::new(&out)), Some(Some(exports)));
    let mut out = Vec::new();
    Exports::encode_option(None, &mut out);
    assert_eq!(Exports::decode_option(&mut Cursor::new(&out)), Some(None));
}
