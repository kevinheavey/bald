use bald_input_storage::LinkStorage;

/// Per-global parse product: name length + deterministic routing sample +
/// keyed identity hash. `#[repr(C)]` + Pod so the warm-relink cache can
/// serialize the table as raw bytes and serve it back zero-copy from its mmap.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct GsymMeta {
    pub len: u32,
    /// `GsymMeta::*` facts shared by native inputs and archive summaries.
    pub flags: u32,
    pub h: u64,
    pub c: u64,
}
impl GsymMeta {
    /// The name spells a default version, `foo@@V`.
    pub const DEFAULT_VERSION: u32 = 1;
    /// Replacing a definition without an input section requires a full link.
    pub const REPLACE_FULL_LINK: u32 = 256;
    #[inline]
    pub fn replace_flags(section: u32, info: u8, other: u8) -> u32 {
        if section >= 0xff00 {
            Self::REPLACE_FULL_LINK
        } else if section == 0 {
            u32::from(other & 3) << 9 | u32::from(info >> 4 == 2) << 19
        } else {
            u32::from(other & 3) << 17 | u32::from(info >> 4 == 2) << 19 | 1 << 20
        }
    }
    pub const DEFINITION_VISIBILITY: u32 = 3 << 17;
    /// Visibility: bits 9-10 of a reference, 17-18 of a definition (19: weak binding, 20: definition).
    pub const REFERENCE_VISIBILITY: u32 = 3 << 9;
    /// A hidden, internal or protected global declaration or definition.
    pub const LOCAL_REFERENCE: u32 = 2;
    /// Group selection, rather than weak precedence, chooses this definition.
    pub const GROUPED_DEFINITION: u32 = 4;
    /// A function or processor-specific definition cannot upgrade COMMON.
    pub const NON_DATA_DEFINITION: u32 = 8;
    /// Addressless SPARC reservation; not an archive extraction demand.
    pub const REGISTER_REFERENCE: u32 = 16;
    /// GNU's GCC-plugin archive check accepts any claimed IR definition
    /// when deciding whether a member can replace a COMMON.
    pub const PLUGIN_IR_DEFINITION: u32 = 64;
    /// Pre-codegen references follow GNU scan order, before lenient native fallback.
    pub const PLUGIN_IR_SOURCE: u32 = 1 << 11;
    pub const JUST_SYMBOLS_SECTION: u32 = 32;
    /// First archive-summary row certifies an ordinary, all-strong native member.
    /// Optimization only; consumers must not interpret it as a symbol property.
    pub const PLAIN_NATIVE_MEMBER: u32 = 128;
    /// First summary row also contains native definitions/references beside plugin IR.
    pub const NATIVE_PLUGIN_SUMMARY: u32 = 1 << 12;
    /// Cold parse verified one ordinary, unversioned global function and no external references.
    pub const STANDALONE_FUNCTION: u32 = 1 << 24;
    /// First global row marks a materialized native payload's original scan boundary.
    pub const NATIVE_PLUGIN_OBJECT: u32 = 1 << 13;
    /// First IR summary row: COMMON may require a modeled pre-codegen rescan.
    pub const PLUGIN_HAS_COMMON: u32 = 1 << 14;
    /// First archive-summary row: a member's global name holds `@`, so definitions may be versioned.
    pub const MEMBER_NAMES_HOLD_AT: u32 = 1 << 16;
    /// Cached [`LazyKind`] in bits 21–23. With zero, read the [`LazySym`] row.
    const KIND_SHIFT: u32 = 21;
    const KIND_MASK: u32 = 7 << Self::KIND_SHIFT;
    #[inline]
    pub fn with_kind(mut self, kind: LazyKind) -> Self {
        self.flags = (self.flags & !Self::KIND_MASK) | (kind as u32) << Self::KIND_SHIFT;
        self
    }
    /// The recorded [`LazyKind`], if the producer recorded one.
    #[inline(always)]
    pub fn lazy_kind(&self) -> Option<LazyKind> {
        match (self.flags & Self::KIND_MASK) >> Self::KIND_SHIFT {
            1 => Some(LazyKind::StrongUndef),
            2 => Some(LazyKind::WeakUndef),
            3 => Some(LazyKind::Def),
            4 => Some(LazyKind::StrongDef),
            5 => Some(LazyKind::Common),
            _ => None,
        }
    }
}

/// A [`LazySym`]'s variant without its name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum LazyKind {
    StrongUndef = 1,
    WeakUndef = 2,
    Def = 3,
    StrongDef = 4,
    Common = 5,
}
impl LazyKind {
    /// The kind of summary row `index`: from its metadata when the producer
    /// recorded it, else from the row itself.
    #[inline(always)]
    pub fn of(syms: LazyRows<'_>, meta: &[GsymMeta], index: usize) -> Option<Self> {
        match meta.get(index).and_then(GsymMeta::lazy_kind) {
            Some(kind) => Some(kind),
            None => syms.rows().get(index).map(|symbol| symbol.kind()),
        }
    }
    #[inline(always)]
    pub fn is_definition(self) -> bool {
        matches!(self, Self::Def | Self::StrongDef | Self::Common)
    }
}

/// Global-symbol facts needed by the extraction fixpoint, produced by a
/// cheap unaligned scan without fully parsing (or realigning) the member.
#[derive(Clone, Copy)]
pub enum LazySym<'link> {
    StrongUndef(&'link [u8]),
    /// Weak undefineds do not drive extraction, but retaining their row keeps
    /// the summary exactly parallel to the full global-symbol table. The
    /// extraction prehash can then be reused verbatim by full parsing.
    WeakUndef(&'link [u8]),
    /// Non-common definition (weak or strong).
    Def(&'link [u8]),
    /// Real (non-weak, non-common) definition — upgrades commons.
    StrongDef(&'link [u8]),
    Common(&'link [u8]),
}
impl<'link> LazySym<'link> {
    #[inline(always)]
    pub fn kind(self) -> LazyKind {
        match self {
            Self::StrongUndef(_) => LazyKind::StrongUndef,
            Self::WeakUndef(_) => LazyKind::WeakUndef,
            Self::Def(_) => LazyKind::Def,
            Self::StrongDef(_) => LazyKind::StrongDef,
            Self::Common(_) => LazyKind::Common,
        }
    }
}

impl<'link> LazySym<'link> {
    #[inline]
    pub const fn name(&self) -> &'link [u8] {
        match *self {
            Self::StrongUndef(name)
            | Self::WeakUndef(name)
            | Self::Def(name)
            | Self::StrongDef(name)
            | Self::Common(name) => name,
        }
    }
}

/// A native archive scan fills every row with its extraction kind in the
/// hash pass. Later version and summary annotations cannot overwrite it.
pub struct ArchiveMetadata<'link>(&'link mut [GsymMeta]);

impl<'link> ArchiveMetadata<'link> {
    /// Each row has its [`LazyKind`].
    #[inline]
    pub fn filled(slots: &'link mut [GsymMeta]) -> Self {
        Self(slots)
    }

    pub fn row(&self, index: usize) -> GsymMeta {
        self.0[index]
    }

    pub fn add_flags(&mut self, index: usize, flags: u32) {
        let rows = &mut *self.0;
        rows[index].flags |= flags & !GsymMeta::KIND_MASK;
    }
}

/// A member's global symbols, to build its [`LazySym`] rows only on demand:
/// one-pass selection reads only the metadata.
pub struct LazyRowSource<'link> {
    /// The member's global ELF symbol records, 24 bytes each, `st_name` first.
    records: &'link [[u8; 24]],
    strtab: &'link [u8],
    /// One row per record, each with its kind and name length recorded.
    meta: &'link [GsymMeta],
    storage: &'link bald_input_storage::LinkStorage,
    /// Built rows in the storage's arena, `'link` erased: a cell over it would
    /// make summaries invariant, where the slices they replace were covariant.
    rows: bald_par::Once<&'static [LazySym<'static>]>,
}

impl<'link> LazyRowSource<'link> {
    /// Panics unless every metadata row has exactly one complete ELF64 symbol record.
    pub fn new(
        storage: &'link bald_input_storage::LinkStorage,
        records: &'link [u8],
        strtab: &'link [u8],
        meta: &'link [GsymMeta],
    ) -> Self {
        assert!(meta.iter().all(|row| row.lazy_kind().is_some()), "missing archive kind");
        Self::from_parts(storage, records, strtab, meta)
    }

    pub fn scanned(
        storage: &'link LinkStorage,
        records: &'link [u8],
        strtab: &'link [u8],
        meta: ArchiveMetadata<'link>,
    ) -> Self {
        Self::from_parts(storage, records, strtab, meta.0)
    }

    fn from_parts(
        storage: &'link LinkStorage,
        records: &'link [u8],
        strtab: &'link [u8],
        meta: &'link [GsymMeta],
    ) -> Self {
        let (records, tail) = records.as_chunks::<24>();
        assert!(tail.is_empty() && records.len() == meta.len(), "incomplete deferred symbol table");
        Self { records, strtab, meta, storage, rows: bald_par::Once::new() }
    }

    #[inline]
    fn name(&self, record: &[u8; 24], len: u32) -> &'link [u8] {
        let start = u32::from_le_bytes(record[..4].try_into().expect("four bytes")) as usize;
        &self.strtab[start..start + len as usize]
    }

    /// Read just the definition names whose lengths can match, in symbol order.
    /// This does not populate the table of all references and definitions.
    #[inline]
    pub fn definitions(&self, keep: impl Fn(usize) -> bool) -> impl Iterator<Item = &'link [u8]> {
        self.meta
            .iter()
            .zip(self.records)
            .filter(move |(meta, _)| keep(meta.len as usize) && meta.lazy_kind().is_some_and(LazyKind::is_definition))
            .map(|(meta, record)| self.name(record, meta.len))
    }

    fn rows(&self) -> &[LazySym<'link>] {
        self.rows.get_or_init(|| {
            let slots = self.storage.with_arena(|arena| arena.slice_uninit::<LazySym<'link>>(self.meta.len()));
            let rows = (self.records.iter().zip(self.meta)).map(|(record, meta)| {
                let name = self.name(record, meta.len);
                match meta.lazy_kind().expect("an archive scan records each row's kind") {
                    LazyKind::StrongUndef => LazySym::StrongUndef(name),
                    LazyKind::WeakUndef => LazySym::WeakUndef(name),
                    LazyKind::Def => LazySym::Def(name),
                    LazyKind::StrongDef => LazySym::StrongDef(name),
                    LazyKind::Common => LazySym::Common(name),
                }
            });
            for (slot, row) in slots.iter_mut().zip(rows) {
                slot.write(row);
            }
            // SAFETY: private slices of equal length ensure every slot was written. The rows borrow `strtab` and live in the storage's
            // arena, both outliving any `'link` this source is viewed at (covariance only shortens it);
            // they are read back only at `'link`.
            unsafe {
                std::mem::transmute::<&[std::mem::MaybeUninit<LazySym<'link>>], &'static [LazySym<'static>]>(slots)
            }
        })
    }
}

/// A summary's [`LazySym`] rows: built already, or built from their
/// [`LazyRowSource`] on first use. Its length never builds them.
#[derive(Clone, Copy)]
pub enum LazyRows<'link> {
    Ready(&'link [LazySym<'link>]),
    Deferred(&'link LazyRowSource<'link>),
}

impl<'link> LazyRows<'link> {
    pub const EMPTY: Self = Self::Ready(&[]);

    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Self::Ready(rows) => rows.len(),
            Self::Deferred(source) => source.meta.len(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The rows, built now if deferred.
    #[inline]
    pub fn rows(self) -> &'link [LazySym<'link>] {
        match self {
            Self::Ready(rows) => rows,
            Self::Deferred(source) => source.rows(),
        }
    }
}

impl<'link> std::ops::Deref for LazyRows<'link> {
    type Target = [LazySym<'link>];
    #[inline]
    fn deref(&self) -> &[LazySym<'link>] {
        self.rows()
    }
}

impl<'link> IntoIterator for LazyRows<'link> {
    type Item = &'link LazySym<'link>;
    type IntoIter = std::slice::Iter<'link, LazySym<'link>>;
    fn into_iter(self) -> Self::IntoIter {
        self.rows().iter()
    }
}

impl<'link> From<&'link [LazySym<'link>]> for LazyRows<'link> {
    fn from(rows: &'link [LazySym<'link>]) -> Self {
        Self::Ready(rows)
    }
}

/// An archive summary. Only the producer can publish the rows and metadata
/// together. In particular, changing a cached kind independently would let
/// extraction see a different definition than full materialization.
///
/// ```compile_fail,E0616
/// use bald_input_facts::member::MemberSymbols;
/// fn replace_metadata<'a>(mut left: MemberSymbols<'a>, right: MemberSymbols<'a>) {
///     left.metadata = right.metadata();
/// }
/// ```
#[derive(Clone, Copy)]
pub struct MemberSymbols<'link> {
    symbols: LazyRows<'link>,
    metadata: &'link [GsymMeta],
}

const _: [(); std::mem::size_of::<(LazyRows<'static>, &'static [GsymMeta])>()] =
    [(); std::mem::size_of::<MemberSymbols<'static>>()];

impl<'link> MemberSymbols<'link> {
    pub const EMPTY: Self = Self::none();

    #[inline(always)]
    pub const fn none() -> Self {
        Self { symbols: LazyRows::Ready(&[]), metadata: &[] }
    }

    /// Native rows materialize from these exact metadata entries on demand.
    #[inline]
    pub fn deferred(source: &'link LazyRowSource<'link>) -> Self {
        Self { symbols: LazyRows::Deferred(source), metadata: source.meta }
    }

    /// For independently supplied, already materialized slices. Metadata
    /// can cover just a prefix. The scanner builds both columns in one pass
    /// using `collect` or takes metadata directly from the deferred source.
    pub fn checked(rows: &'link [LazySym<'link>], metadata: &'link [GsymMeta]) -> Self {
        assert!(metadata.len() <= rows.len(), "metadata without a symbol");
        assert!(
            rows.iter().zip(metadata).all(|(symbol, row)| row.lazy_kind().is_none_or(|k| k == symbol.kind())),
            "cached kind disagrees with the symbol"
        );
        Self { symbols: LazyRows::Ready(rows), metadata }
    }

    /// Populate both columns in the existing hashing pass. Ready IR and
    /// synthetic rows use the symbol itself for kind lookup. Never import
    /// a stale kind from a producer's flags.
    #[inline]
    pub fn collect(
        storage: &'link LinkStorage,
        count: usize,
        plugin: bool,
        mut entries: impl Iterator<Item = (LazySym<'link>, GsymMeta)>,
    ) -> Self {
        let mut has_common = false;
        let (meta, syms) = storage.with_arena(|arena| {
            let meta = arena.slice_zeroed::<GsymMeta>(count);
            let syms = arena.slice_with(count, |i| {
                let (symbol, mut facts) = entries.next().expect("symbol summary changed length while copied");
                has_common |= plugin && matches!(symbol, LazySym::Common(_));
                facts.flags &= !GsymMeta::KIND_MASK;
                meta[i] = facts;
                symbol
            });
            (meta, syms)
        });
        if has_common && let Some(first) = meta.first_mut() {
            first.flags |= GsymMeta::PLUGIN_HAS_COMMON;
        }
        Self { symbols: LazyRows::Ready(syms), metadata: meta }
    }

    #[inline]
    pub fn lazy(self) -> LazyRows<'link> {
        self.symbols
    }

    #[inline]
    pub fn rows(self) -> &'link [LazySym<'link>] {
        self.symbols.rows()
    }

    #[inline]
    pub fn metadata(self) -> &'link [GsymMeta] {
        self.metadata
    }

    #[inline]
    pub fn kind(self, index: usize) -> Option<LazyKind> {
        LazyKind::of(self.symbols, self.metadata, index)
    }

    fn retained(storage: &'link LinkStorage, symbols: Vec<LazySym<'link>>, metadata: Vec<GsymMeta>) -> Self {
        let rows = storage.retain_copy_slice(symbols);
        Self { symbols: LazyRows::Ready(rows), metadata: storage.retain(metadata).as_slice() }
    }

    /// Keep the same rows in each column through a byte rewrite or LTO replay.
    pub fn filtered(self, storage: &'link LinkStorage, keep: impl Fn(&LazySym<'_>) -> bool) -> Self {
        let original = self.rows();
        let (mut rows, meta): (Vec<_>, Vec<_>) =
            original.iter().copied().zip(self.metadata.iter().copied()).filter(|(symbol, _)| keep(symbol)).unzip();
        rows.extend(original[self.metadata.len()..].iter().copied().filter(keep));
        Self::retained(storage, rows, meta)
    }

    /// Append the native parts of a mixed LTO object without losing the
    /// source-specific flags of either half.
    pub fn with_native<E>(
        self,
        storage: &'link LinkStorage,
        parts: impl Iterator<Item = Result<Self, E>>,
    ) -> Result<Self, E> {
        let mut symbols = self.symbols.to_vec();
        let mut metadata = self.metadata.to_vec();
        for part in parts {
            let part = part?;
            if metadata.len() == symbols.len() {
                metadata.extend_from_slice(part.metadata);
            }
            symbols.extend_from_slice(part.symbols.rows());
        }
        if let Some(first) = metadata.first_mut() {
            first.flags = (first.flags & !GsymMeta::PLAIN_NATIVE_MEMBER) | GsymMeta::NATIVE_PLUGIN_SUMMARY;
        }
        Ok(Self::retained(storage, symbols, metadata))
    }

    /// Copy only on the first omitted definition. Invalidate the fast
    /// certificate and demote both the symbol and any cached kind at once.
    pub fn demote(self, storage: &'link LinkStorage, omitted: impl Fn(&LazySym<'_>) -> bool) -> Self {
        let original = self.symbols.rows();
        let Some(start) = original.iter().position(&omitted) else { return self };
        storage.with_arena(|arena| {
            let symbols = arena.copy_slice(original);
            let metadata = arena.copy_slice(self.metadata);
            for (i, symbol) in symbols.iter_mut().enumerate().skip(start) {
                if i == start || omitted(symbol) {
                    *symbol = LazySym::WeakUndef(symbol.name());
                    if let Some(row) = metadata.get_mut(i) {
                        *row = row.with_kind(LazyKind::WeakUndef);
                    }
                }
            }
            if let Some(first) = metadata.first_mut() {
                first.flags &= !GsymMeta::PLAIN_NATIVE_MEMBER;
            }
            Self { symbols: LazyRows::Ready(symbols), metadata }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{GsymMeta, LazyKind, LazyRowSource, LazySym, LinkStorage, MemberSymbols};

    fn strong() -> GsymMeta {
        GsymMeta { len: 1, flags: 0, h: 0, c: 0 }.with_kind(LazyKind::StrongDef)
    }

    #[test]
    #[should_panic(expected = "missing archive kind")]
    fn deferred_rows_reject_unclassified_metadata() {
        LazyRowSource::new(&LinkStorage::new(), &[0; 24], b"x", &[GsymMeta { flags: 0, ..strong() }]);
    }

    #[test]
    fn deferred_kind_uses_the_sources_own_metadata_without_building_rows() {
        let storage = LinkStorage::new();
        let meta = [strong()];
        let source = LazyRowSource::new(&storage, &[0; 24], b"x", &meta);
        let summary = MemberSymbols::deferred(&source);
        assert!(std::ptr::eq(summary.metadata(), meta.as_slice()));
        assert_eq!(summary.kind(0), Some(LazyKind::StrongDef));
        assert!(source.rows.get().is_none());
        let demoted = summary.demote(&storage, |_| true);
        assert_eq!(demoted.kind(0), Some(LazyKind::WeakUndef));
        assert!(matches!(demoted.rows(), [LazySym::WeakUndef(b"x")]));
        assert_eq!(summary.kind(0), Some(LazyKind::StrongDef));
    }

    #[test]
    fn deferred_definitions_match_the_selected_rows_without_building_them() {
        let storage = LinkStorage::new();
        let names = b"a\0bb\0c\0dd\0ee\0fff\0";
        let kinds = [
            LazyKind::Def,
            LazyKind::StrongUndef,
            LazyKind::StrongDef,
            LazyKind::Common,
            LazyKind::WeakUndef,
            LazyKind::Def,
        ];
        let mut records = [[0; 24]; 6];
        let meta: [GsymMeta; 6] = std::array::from_fn(|i| {
            let start = [0u32, 2, 5, 7, 10, 13][i];
            records[i][..4].copy_from_slice(&start.to_le_bytes());
            GsymMeta { len: [1, 2, 1, 2, 2, 3][i], ..strong() }.with_kind(kinds[i])
        });
        let source = LazyRowSource::new(&storage, records.as_flattened(), names, &meta);
        let selected: Vec<_> = source.definitions(|len| len <= 2).collect();
        assert_eq!(selected, [b"a".as_slice(), b"c", b"dd"]);
        assert!(source.rows.get().is_none());
        let ordinary = source.rows().iter().filter(|row| row.kind().is_definition() && row.name().len() <= 2);
        assert!(selected.into_iter().eq(ordinary.map(LazySym::name)));
    }

    #[test]
    #[should_panic(expected = "cached kind disagrees")]
    fn conflicting_prebuilt_columns_are_rejected() {
        MemberSymbols::checked(&[LazySym::WeakUndef(b"x")], &[strong()]);
    }

    #[test]
    #[should_panic(expected = "metadata without a symbol")]
    fn surplus_metadata_is_rejected() {
        MemberSymbols::checked(&[], &[strong()]);
    }

    #[test]
    fn ready_rows_discard_stale_kind_bits_in_the_producer_pass() {
        let storage = LinkStorage::new();
        let symbols = MemberSymbols::collect(&storage, 1, false, [(LazySym::Common(b"x"), strong())].into_iter());
        assert_eq!(symbols.metadata()[0].lazy_kind(), None);
        assert_eq!(symbols.kind(0), Some(LazyKind::Common));
    }

    #[test]
    fn filtering_and_appending_do_not_shift_short_metadata_over_another_row() {
        let storage = LinkStorage::new();
        let metadata = [strong()];
        let symbols = MemberSymbols::checked(&[LazySym::StrongDef(b"x"), LazySym::Common(b"y")], &metadata);
        let filtered = symbols.filtered(&storage, |sym| sym.name() != b"x");
        let mixed = filtered.with_native(&storage, [Ok::<_, ()>(symbols)].into_iter()).unwrap();
        assert!(mixed.metadata().is_empty());
        assert_eq!(mixed.kind(0), Some(LazyKind::Common));
        assert_eq!(mixed.kind(1), Some(LazyKind::StrongDef));
        assert_eq!(mixed.kind(2), Some(LazyKind::Common));
    }
}
