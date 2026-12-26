//! Function-relative fields whose values must follow CODE reflow.
use anyhow::{Context as _, Result, ensure};
use bald_error::implementation::integer_context as int_context;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Width {
    I32 = 4,
    I64 = 8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reference {
    field: Option<(u64, Width)>,
    pub body: u64,
    pub addend: i64,
    /// Initial mapped addend, refreshed when the target body is rewritten.
    pub delta: i64,
    pub previous_delta: i64,
}
impl Reference {
    pub fn words(&self) -> [u64; 5] {
        let (at, width) = self.field.map_or((u64::MAX, 0), |(at, width)| (at, width as u64));
        [at, self.body, self.addend as u64, self.delta as u64, width]
    }
    pub fn from_words([at, body, addend, delta, width]: [u64; 5]) -> Option<Self> {
        let field = match width {
            0 if at == u64::MAX => None,
            4 => Some((at, Width::I32)),
            8 => Some((at, Width::I64)),
            _ => return None,
        };
        Some(Self { field, body, addend: addend as i64, delta: delta as i64, previous_delta: delta as i64 })
    }
    #[inline]
    pub fn address(&self) -> Option<u64> {
        self.field.map(|(at, _)| at)
    }
    /// Partial links retain the mapped delta without a field to overwrite.
    #[inline]
    pub fn patch_field(&mut self) -> Option<PatchField<'_>> {
        let (at, width) = self.field.as_mut()?;
        Some(PatchField { at, width: *width, delta: self.delta })
    }
    fn capture(image: &[u8], base: u64, at: u64, body: u64, addend: i64, width: u8) -> Option<Self> {
        let bytes = image.get(at as usize..(at as usize).checked_add(usize::from(width))?)?;
        let (width, value) = match width {
            4 => (Width::I32, u64::from(u32::from_le_bytes(bytes.try_into().ok()?))),
            8 => (Width::I64, u64::from_le_bytes(bytes.try_into().ok()?)),
            _ => return None,
        };
        let delta = i64::try_from(i128::from(value) - i128::from(body.checked_sub(base)?)).ok()?;
        Some(Self { field: Some((at, width)), body, addend, delta, previous_delta: delta })
    }
}

/// The snapshot stores references in order of target body. A patch that
/// keeps all placements needs only the runs for the bodies it rewrites.
#[derive(Clone, Copy)]
pub struct Encoded<'a> {
    rows: &'a [[u8; 40]],
    first_field: u64,
}

fn reference(row: &[u8; 40]) -> Option<Reference> {
    let words = row.as_chunks::<8>().0;
    Reference::from_words(std::array::from_fn(|i| u64::from_le_bytes(words[i])))
}

// Reference::from_words requires u64::MAX for a missing field. Once the
// row passes that check, its address can enter the minimum unconditionally.
fn field_address(row: &[u8; 40]) -> u64 {
    u64::from_le_bytes(row[..8].try_into().unwrap())
}

fn body(row: &[u8; 40]) -> u64 {
    u64::from_le_bytes(row[8..16].try_into().unwrap())
}

impl<'a> Encoded<'a> {
    pub fn parse(rows: &'a [[u8; 40]]) -> Option<Self> {
        let mut next = u64::MAX;
        let mut first_field = u64::MAX;
        // The checksum walks forward. Start at the other end to avoid
        // both workers faulting in the same pages of a large mapping.
        for row in rows.iter().rev() {
            let current = reference(row)?;
            if current.body > next {
                return None;
            }
            next = current.body;
            first_field = first_field.min(field_address(row));
        }
        Some(Self { rows, first_field })
    }

    pub(crate) const CHUNK_ROWS: usize = 4096;

    /// Hash consecutive chunks in wire order and check each while it is
    /// still in cache. The only order check outside each chunk compares
    /// its first body address with the previous chunk's last.
    pub(crate) fn parse_chunks(rows: &'a [[u8; 40]], mut hash: impl FnMut(&[u8])) -> Option<Self> {
        let mut last_body = 0;
        let mut first_field = u64::MAX;
        for chunk in rows.chunks(Self::CHUNK_ROWS) {
            hash(chunk.as_flattened());
            if body(&chunk[0]) < last_body {
                return None;
            }
            let checked = Self::parse(chunk)?;
            last_body = checked.last_body()?;
            first_field = first_field.min(checked.first_field);
        }
        Some(Self { rows, first_field })
    }

    /// The indices also address the expanded table when a patch reflows CODE.
    pub fn targeting(self, target: u64) -> impl Iterator<Item = (usize, Reference)> + 'a {
        let start = self.rows.partition_point(|row| body(row) < target);
        self.rows[start..]
            .iter()
            .take_while(move |row| body(row) == target)
            .enumerate()
            .map(move |(i, row)| (start + i, reference(row).expect("validated function offset")))
    }

    /// Last target in the checked, sorted table.
    pub fn last_body(self) -> Option<u64> {
        self.rows.last().map(body)
    }

    /// Whether no field intersects these bytes. A partial link's
    /// references have no field.
    pub fn fields_outside(self, range: std::ops::Range<u64>) -> bool {
        // In a debug build all fields can reside after CODE. The table
        // is sorted by target body, so remember this bound during validation.
        if self.first_field >= range.end {
            return true;
        }
        self.rows.iter().all(|row| {
            let at = field_address(row);
            let width = u64::from_le_bytes(row[32..].try_into().unwrap());
            at >= range.end || at.saturating_add(width) <= range.start
        })
    }

    pub fn expand(self) -> Vec<Reference> {
        self.rows.iter().map(|row| reference(row).expect("validated function offset")).collect()
    }

    pub fn wire_len(self) -> usize {
        std::mem::size_of_val(self.rows)
    }
}

pub struct PatchField<'a> {
    pub at: &'a mut u64,
    width: Width,
    delta: i64,
}
impl PatchField<'_> {
    pub fn value(&self, body: u64, base: u64) -> Result<Vec<u8>> {
        let value = i128::from(body.checked_sub(base).context("function precedes CODE")?) + i128::from(self.delta);
        let value = u64::try_from(value).map_err(|e| int_context(e, "function offset overflow"))?;
        Ok(match self.width {
            Width::I32 => {
                ensure!(value <= u64::from(u32::MAX), "32-bit function offset overflow");
                (value as u32).to_le_bytes().to_vec()
            }
            Width::I64 => value.to_le_bytes().to_vec(),
        })
    }
}

/// Bind input function symbols to their retained CODE body ordinal.
pub fn binder<'ctx, 'data>(
    objects: &'ctx [bald_wasm_object::object::Object<'data>],
    oi: usize,
    body: impl Fn((usize, usize)) -> Option<u32> + 'ctx,
    resolve: impl Fn((usize, usize), bool) -> Option<(usize, usize)> + 'ctx,
) -> impl Fn(&bald_wasm_object::object::Reloc, bool) -> Option<Binding> + 'ctx {
    move |r, custom| {
        let (target, si) = resolve((oi, r.index()), custom)?;
        let object = &objects[target];
        let ci = object.symbols[si].index.checked_sub(object.imports.len() as u32)?;
        body((target, ci as usize)).map(|body| Binding { body, addend: r.addend, delta: None })
    }
}

#[derive(Clone, Copy)]
pub struct Binding {
    pub body: u32,
    addend: i64,
    pub delta: Option<i64>,
}
impl Binding {
    pub fn capture(self, image: &[u8], base: u64, at: Option<u64>, body: u64, width: u8) -> Option<Reference> {
        if let Some(delta) = self.delta {
            return Some(Reference { field: None, body, addend: self.addend, delta, previous_delta: delta });
        }
        Reference::capture(image, base, at?, body, self.addend, width)
    }
}

pub fn binder_partial<'ctx, 'data>(
    objects: &'ctx [bald_wasm_object::object::Object<'data>],
    oi: usize,
    body: impl Fn((usize, usize)) -> Option<u32> + 'ctx,
    locations: &'ctx hashbrown::HashMap<(usize, usize), bald_wasm_compress::compress::Location>,
    resolve: impl Fn((usize, usize)) -> (usize, usize) + 'ctx,
) -> impl Fn(&bald_wasm_object::object::Reloc, bool) -> Option<Binding> + 'ctx {
    let find = move |symbol| {
        let (oi, si) = resolve((oi, symbol));
        let object = &objects[oi];
        let ci = object.symbols[si].index.checked_sub(object.imports.len() as u32)? as usize;
        Some((body((oi, ci))?, locations.get(&(oi, ci))))
    };
    // Debug sections name each function several times. Kept by symbol, once
    // the object has a reference at all.
    let known = std::cell::RefCell::new(Vec::new());
    move |r, _| {
        let mut known = known.borrow_mut();
        if known.is_empty() {
            known.resize(objects[oi].symbols.len(), None);
        }
        let found = *known[r.index()].get_or_insert_with(|| find(r.index()));
        let (body, location) = found?;
        let delta = if r.addend < 0 { r.addend } else { i64::try_from(location?.address(r.addend).ok()?).ok()? };
        Some(Binding { body, addend: r.addend, delta: Some(delta) })
    }
}

#[cfg(test)]
mod tests {
    use super::{Encoded, Reference};

    #[test]
    fn encoded_fields_include_their_full_width_and_allow_delta_only_rows() {
        let empty = Encoded::parse(&[]).unwrap();
        assert_eq!(empty.last_body(), None);
        assert!(empty.fields_outside(0..100));
        let rows = [[64, 10, 0, 0, 8], [u64::MAX, 10, 0, 0, 0], [16, 13, 0, 0, 4]]
            .map(|words| *words.map(u64::to_le_bytes).as_flattened().first_chunk::<40>().unwrap());
        let offsets = Encoded::parse(&rows).unwrap();
        assert_eq!(offsets.last_body(), Some(13));
        for range in [0..16, 20..64, 72..u64::MAX] {
            assert!(offsets.fields_outside(range));
        }
        for range in [0..17, 19..64, 20..65, 71..100] {
            assert!(!offsets.fields_outside(range));
        }
    }

    #[test]
    fn chunked_checks_preserve_wire_order_and_check_between_chunks() {
        let row = |at: u64, body: u64, width: u64| {
            *[at, body, 0, 0, width].map(u64::to_le_bytes).as_flattened().first_chunk::<40>().unwrap()
        };
        let mut rows = vec![row(64, 10, 4); Encoded::CHUNK_ROWS + 1];
        rows[Encoded::CHUNK_ROWS] = row(16, 10, 8);
        let mut wire = Vec::new();
        let checked = Encoded::parse_chunks(&rows, |part| wire.extend_from_slice(part)).unwrap();
        assert_eq!(wire, rows.as_flattened());
        assert_eq!(checked.first_field, 16);
        assert_eq!(checked.last_body(), Some(10));
        assert_eq!(checked.expand(), Encoded::parse(&rows).unwrap().expand());
        for invalid in [row(16, 9, 8), row(16, 11, 0), row(16, 11, 3)] {
            rows[Encoded::CHUNK_ROWS] = invalid;
            assert!(Encoded::parse_chunks(&rows, |_| {}).is_none());
        }
    }

    #[test]
    fn first_field_agrees_with_decoded_addresses() {
        let row = |at: u64, width: u64| {
            *[at, 1, 0, 0, width].map(u64::to_le_bytes).as_flattened().first_chunk::<40>().unwrap()
        };
        let rows = [row(u64::MAX, 0), row(u64::MAX, 8), row(43, 4), row(22, 8), row(60, 4), row(0, 4)];
        for end in 0..=rows.len() {
            let encoded = Encoded::parse(&rows[..end]).unwrap();
            let min = encoded.expand().iter().filter_map(Reference::address).min().unwrap_or(u64::MAX);
            assert_eq!(encoded.first_field, min);
        }
        assert!(Encoded::parse(&[row(0, 0)]).is_none());
    }

    #[test]
    fn only_fields_emit_and_delta_only_has_a_canonical_encoding() {
        assert_eq!(size_of::<Reference>(), size_of::<(u64, u64, i64, i64, i64, u8)>());
        for (at, width) in [(u64::MAX, 0), (42, 4), (42, 8)] {
            let words = [at, 13, u64::MAX, 3, width];
            let mut r = Reference::from_words(words).unwrap();
            assert_eq!(r.words(), words);
            if width == 0 {
                assert!(r.patch_field().is_none());
                assert_eq!(r.address(), None);
                continue;
            }
            let field = r.patch_field().unwrap();
            assert_eq!(field.value(14, 10).unwrap(), 7u64.to_le_bytes()[..width as usize]);
            assert_eq!(field.value(1 << 32, 0).is_err(), width == 4);
            assert!(field.value(9, 10).is_err());
            *field.at = 57;
            assert_eq!(r.words()[0], 57);
        }
        for width in [0, 1, 5, 9, 260] {
            assert!(Reference::from_words([0, 1, 0, 0, width]).is_none());
        }
    }
}
