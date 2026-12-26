use bald_cache_codec::{Cursor, write_blob};
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SCN_MEM_DISCARDABLE,
    IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId,
};

type Directive<'a> = (&'a [u8], Option<&'a [u8]>);

/// Directives and non-section bindings remain fixed even when bodies move.
/// Symbol coordinates are excluded: weak fallbacks prove their actual names.
/// An empty object has digest zero, including objects added by a patch.
pub struct Invariants {
    pub digest: u64,
    pub private_weak: bool,
    pub public_boundary: bool,
}
/// Capture optional weak-source presence during the existing invariant walk.
pub fn invariants(object: &CoffObject<'_>) -> Invariants {
    invariant_fields::<true, false>(object, |_, _| true, None)
}
/// Cold root capture shares this existing symbol walk; warm invariant checks
/// do not pay for boundary discovery.
pub fn invariants_and_roots(object: &CoffObject<'_>) -> Invariants {
    invariant_fields::<true, true>(object, |_, _| true, None)
}
pub fn invariants_digest(object: &CoffObject<'_>) -> u64 {
    invariants(object).digest
}
/// Exclude only bindings whose exact owner and replacement are independently proved.
pub fn invariants_keeping(object: &CoffObject<'_>, keep: impl Fn(&bald_coff_types::Symbol, &[u8]) -> bool) -> u64 {
    invariant_fields::<true, false>(object, keep, None).digest
}
pub fn invariants_scoped(
    object: &CoffObject<'_>,
    keep: impl Fn(&bald_coff_types::Symbol, &[u8]) -> bool,
    directives: &[Directive<'_>],
) -> u64 {
    invariant_fields::<true, false>(object, keep, Some(directives)).digest
}
/// Exclude only object-qualified private ABS weak values, whose complete
/// election and current users are proved by the optional weak forest.
pub fn weak_fixed_invariants(object: &CoffObject<'_>) -> u64 {
    invariant_fields::<false, false>(object, |_, _| true, None).digest
}
/// Whether an object's directives do anything beyond its own definitions'
/// automatic export, so that adding or dropping it is more than its sections.
pub fn directs(object: &CoffObject<'_>, automatic_exports: bool) -> bool {
    object.directive_sources().any(|d| automatic_exports || !d.name().eq_ignore_ascii_case(b"exclude-symbols"))
}
/// `/EXPORT`, and `-exclude-symbols`, of which rustc writes one for each hidden
/// symbol: `bald_pe_incr_export_state::export_values` compares them.
fn exporting(directive: &[u8]) -> bool {
    directive.eq_ignore_ascii_case(b"export") || directive.eq_ignore_ascii_case(b"exclude-symbols")
}
fn invariant_fields<const PRIVATE_VALUES: bool, const ROOTS: bool>(
    object: &CoffObject<'_>,
    keep: impl Fn(&bald_coff_types::Symbol, &[u8]) -> bool,
    directives: Option<&[Directive<'_>]>,
) -> Invariants {
    let mut bytes = Vec::new();
    let mut private_weak = false;
    let mut public_boundary = false;
    if let Some(directives) = directives {
        for &(name, value) in directives.iter().filter(|(name, _)| !exporting(name)) {
            bytes.push(0);
            write_blob(&mut bytes, &name.to_ascii_lowercase());
            bytes.push(u8::from(value.is_some()));
            if let Some(value) = value {
                write_blob(&mut bytes, value);
            }
        }
    } else {
        // Every directive of every section, as parsed, except
        // /FAILIFMISMATCH: it changes nothing in the image, and a patch
        // admits only pairs the image already agrees on (`place`); and
        // those about exports, which a patch compares with the recorded
        // values and may rebuild the export table for. Sections
        // count among `.drectve`s alone: an edit that adds code before one
        // renumbers it.
        let (mut section, mut ordinal) = (None, 0u32);
        for directive in object.directive_sources() {
            if section.replace(directive.source_section()).is_some_and(|last| last != directive.source_section()) {
                ordinal += 1;
            }
            let (name, value) = (directive.name(), directive.value());
            if name.eq_ignore_ascii_case(b"failifmismatch") || exporting(name) {
                continue;
            }
            bytes.push(0);
            bytes.extend_from_slice(&ordinal.to_le_bytes());
            bytes.push(u8::from(directive.gnu_export()));
            write_blob(&mut bytes, &name.to_ascii_lowercase());
            bytes.push(u8::from(value.is_some()));
            if let Some(value) = value {
                write_blob(&mut bytes, value);
            }
        }
    }
    // NULL ends a GNU list, and libgcc's unwinder stops reading `.eh_frame`
    // at its first zero length word. Their contribution geometry cannot
    // change in a patch: clearing a removed entry, or the tail of a shrunk
    // one, would hide every following callback or frame description. So
    // would the padding before one whose alignment dropped, which a full
    // link would close up.
    for (si, header) in object.sections.iter().enumerate() {
        let name = object.section_name_at(si);
        if runtime_list(name) || eh_frame(name) {
            write_blob(&mut bytes, name);
            bytes.extend_from_slice(&header.size_of_raw_data.to_le_bytes());
            // As `bald-pe-driver-finish` spells it in a GNU link's objects.
            let machine = object.header.machine;
            let ch = bald_coff_types::gnu_default_alignment(header.characteristics, machine);
            let align = bald_coff_types::align_of_characteristics(ch.unwrap_or(header.characteristics));
            bytes.extend_from_slice(&align.to_le_bytes());
        }
    }
    // A re-placing patch retires exception records by code ownership. Raw
    // or externally owned begin RVAs lack that proof; any edit of their input
    // must rebuild. Normal compiler tables keep their existing body-edit route.
    if object.sections.iter().enumerate().any(|(si, _)| {
        let name = object.section_name_at(si);
        (bald_coff_types::section_family::is_pdata(name)) && crate::exception::opaque(object, si)
    }) {
        bytes.push(3);
        write_blob(&mut bytes, object.data);
    }
    for (index, symbol) in object.symbols.iter().enumerate() {
        if ROOTS && !public_boundary && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0 {
            public_boundary = object.sections.get(symbol.section_number as usize - 1).is_some_and(|section| {
                let size = section.size_of_raw_data.max(section.virtual_size);
                size == 0 || symbol.value == size
            });
        }
        if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && (symbol.section_number == IMAGE_SYM_ABSOLUTE || symbol.section_number == 0 && symbol.value != 0)
        {
            if !keep(&symbol, object.symbol_name(&symbol)) {
                continue;
            }
            bytes.push(1);
            write_blob(&mut bytes, object.symbol_name(&symbol));
            bytes.extend_from_slice(&symbol.section_number.to_le_bytes());
            bytes.extend_from_slice(&symbol.value.to_le_bytes());
            bytes.extend_from_slice(&symbol.sym_type.to_le_bytes());
        } else if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            bytes.push(2);
            write_blob(&mut bytes, object.symbol_name(&symbol));
            if let Some(aux) = object.first_aux_record(index) {
                // Characteristics select alias/library fallback policy. The
                // first word is an input symbol index, proved by name below.
                write_blob(&mut bytes, &aux[4..8]);
            }
            if let Some(target) = object.weak_fallback_index(SymbolId::from_usize_unchecked(index)) {
                let Some(fallback) = object.symbols.get(target.index()) else {
                    // A full resolver diagnoses malformed weak targets. Their
                    // raw coordinates still cannot certify a changed binding.
                    bytes.extend_from_slice(&u64::from(target.get()).to_le_bytes());
                    continue;
                };
                private_weak |= fallback.storage_class != IMAGE_SYM_CLASS_EXTERNAL
                    && (fallback.section_number > 0 || fallback.section_number == IMAGE_SYM_ABSOLUTE);
                write_blob(&mut bytes, object.symbol_name(&fallback));
                // Definition ordinals and section-relative offsets can move
                // while placement preserves the named definition's entry.
                bytes.extend_from_slice(&fallback.section_number.min(1).to_le_bytes());
                if fallback.section_number <= 0 {
                    // A losing private zero may become the global weak
                    // winner. Its value stays fixed until an election proof
                    // authenticates every provider and replays actual users.
                    bytes.push(fallback.storage_class);
                    if PRIVATE_VALUES
                        || fallback.section_number != IMAGE_SYM_ABSOLUTE
                        || fallback.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                    {
                        bytes.extend_from_slice(&fallback.value.to_le_bytes());
                    }
                }
            }
        }
    }
    Invariants {
        digest: if bytes.is_empty() { 0 } else { (twox_hash::XxHash3_128::oneshot(&bytes) as u64).max(1) },
        private_weak,
        public_boundary,
    }
}

/// Whether an object's symbol refers to a name another object may define:
/// an undefined one, or a COMDAT definition, which may select another
/// object's copy.
pub fn refers(object: &bald_coff::CoffObject<'_>, symbol: &bald_coff_types::Symbol) -> bool {
    use bald_coff_types::{IMAGE_SCN_LNK_COMDAT, IMAGE_SYM_CLASS_EXTERNAL};
    match symbol.section_number {
        0 => matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL),
        n if n > 0 => {
            symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                && object.sections.get(n as usize - 1).is_some_and(|h| h.characteristics & IMAGE_SCN_LNK_COMDAT != 0)
        }
        _ => false,
    }
}

/// Selection facts for rejected COMDATs, without their bodies or geometry.
/// A new collision can change the winner, archive closure, or diagnostics.
/// Comparing only rejected definitions lets independent additions still patch.
pub fn discarded_comdats_digest(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    roles: &[Option<bald_pe_comdat::Comdat>],
    dropped: impl Fn(usize) -> bool + Sync,
    resolved: impl Fn(&[u8]) -> bool + Sync,
) -> u64 {
    use rayon::prelude::*;
    // A Debug object discards tens of thousands of COMDATs, whose long
    // names the sorts and searches compare: work on them in parallel.
    let large = roles.len() >= 1024;
    let leader = |(si, role): (usize, &Option<bald_pe_comdat::Comdat>)| match role {
        Some(bald_pe_comdat::Comdat::Leader { key, selection }) if dropped(si) && resolved(key.name(object)) => {
            Some((key.name(object), selection.wire()))
        }
        _ => None,
    };
    let mut leaders: Vec<_> = if large {
        par.iter(roles).enumerate().filter_map(leader).collect()
    } else {
        roles.iter().enumerate().filter_map(leader).collect()
    };
    if leaders.is_empty() {
        return 0;
    }
    par.sort_unstable(&mut leaders);
    let mut bytes = Vec::new();
    for &(key, selection) in &leaders {
        bytes.push(selection);
        write_blob(&mut bytes, key);
    }
    let named = |symbol: bald_coff_types::Symbol| {
        (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && symbol.section_number > 0
            && dropped(symbol.section_number as usize - 1)
            && discarded_leader(object, roles, symbol.section_number as usize - 1)
                .is_some_and(|key| leaders.binary_search_by_key(&key, |&(name, _)| name).is_ok()))
        .then(|| object.symbol_name(&symbol))
    };
    let mut names: Vec<_> = if large {
        par.into_iter(0..object.symbols.len()).filter_map(|at| named(object.symbols.at(at))).collect()
    } else {
        object.symbols.iter().filter_map(named).collect()
    };
    par.sort_unstable(&mut names);
    bytes.push(0);
    for name in names {
        write_blob(&mut bytes, name);
    }
    (twox_hash::XxHash3_128::oneshot(&bytes) as u64).max(1)
}

/// [`discarded_comdats_digest`], mixed with the object's COMDATs a full link
/// selects by their contents (largest, same size, exact match: C++ vtables
/// with RTTI, among others): each one's selection, key, size and bytes. With
/// every other object as it was, those unchanged leave every such choice as
/// it was; an object without them keeps the plain digest.
pub fn comdat_selection_digest(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    roles: &[Option<bald_pe_comdat::Comdat>],
    dropped: impl Fn(usize) -> bool + Sync,
    resolved: impl Fn(&[u8]) -> bool + Sync,
) -> u64 {
    with_contents(par, object, roles, (dropped, resolved), contents_comdats_digest(par, object, roles))
}

/// `comdat_selection_digest`, given `contents_comdats_digest`'s answer.
fn with_contents(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    roles: &[Option<bald_pe_comdat::Comdat>],
    (dropped, resolved): (impl Fn(usize) -> bool + Sync, impl Fn(&[u8]) -> bool + Sync),
    contents: u64,
) -> u64 {
    match contents {
        0 => discarded_comdats_digest(par, object, roles, dropped, resolved),
        contents => {
            let mut bytes = discarded_comdats_digest(par, object, roles, dropped, resolved).to_le_bytes().to_vec();
            bytes.extend_from_slice(&contents.to_le_bytes());
            (twox_hash::XxHash3_128::oneshot(&bytes) as u64).max(1)
        }
    }
}

/// `comdat_selection_digest` and `contents_comdats_digest` of an object a
/// patch lays out, the COMDATs `dropped` gives discarded.
pub fn comdat_digests(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    roles: &[Option<bald_pe_comdat::Comdat>],
    dropped: impl Fn(usize) -> bool + Sync,
) -> (u64, u64) {
    let contents = contents_comdats_digest(par, object, roles);
    (with_contents(par, object, roles, (dropped, |_: &[u8]| true), contents), contents)
}

/// The object's COMDATs a full link selects by their contents: each one's
/// selection, key, size and bytes; 0 if it has none.
pub fn contents_comdats_digest(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    roles: &[Option<bald_pe_comdat::Comdat>],
) -> u64 {
    use rayon::prelude::*;
    let chosen = |(si, role): (usize, &Option<bald_pe_comdat::Comdat>)| match role {
        Some(bald_pe_comdat::Comdat::Leader { key, selection }) if selection.content_sensitive() => {
            let header = object.sections.get(si)?;
            let contents = twox_hash::XxHash3_128::oneshot(object.section_data(header));
            Some((key.name(object), selection.wire(), header.size_of_raw_data, contents))
        }
        _ => None,
    };
    // Each copy's bytes are hashed, in parallel in a large object.
    let mut chosen: Vec<_> = if roles.len() < 1024 {
        roles.iter().enumerate().filter_map(chosen).collect()
    } else {
        par.iter(roles).enumerate().filter_map(chosen).collect()
    };
    if chosen.is_empty() {
        return 0;
    }
    par.sort_unstable(&mut chosen);
    let mut bytes = Vec::new();
    for (key, selection, size, contents) in chosen {
        bytes.push(selection);
        write_blob(&mut bytes, key);
        bytes.extend_from_slice(&size.to_le_bytes());
        bytes.extend_from_slice(&contents.to_le_bytes());
    }
    (twox_hash::XxHash3_128::oneshot(&bytes) as u64).max(1)
}

// Associated definitions follow the rejected leader, even if GC also
// removed unrelated sections in this object.
fn discarded_leader<'a>(
    object: &'a CoffObject<'_>,
    roles: &[Option<bald_pe_comdat::Comdat>],
    mut si: usize,
) -> Option<&'a [u8]> {
    for _ in 0..roles.len() {
        match roles[si] {
            Some(bald_pe_comdat::Comdat::Leader { key, .. }) => return Some(key.name(object)),
            Some(
                bald_pe_comdat::Comdat::Associative { parent }
                | bald_pe_comdat::Comdat::LocalOnlyAssociative { parent },
            ) => si = parent.index(),
            _ => return None,
        }
    }
    None
}

// The same input bits which section discovery contributes to the image.
const OUTPUT_FLAGS: u32 =
    0xFF00_0000 | IMAGE_SCN_CNT_CODE | IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_CNT_UNINITIALIZED_DATA;

/// Most objects contribute to at most four output sections. Keep those
/// summaries inline so decoding a large replacement state adds no allocations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SectionFlags {
    Inline { words: [u64; 4], len: u8 },
    Heap(Vec<u64>),
}
impl Default for SectionFlags {
    fn default() -> Self {
        Self::Inline { words: [0; 4], len: 0 }
    }
}
impl SectionFlags {
    pub fn as_slice(&self) -> &[u64] {
        match self {
            Self::Inline { words, len } => &words[..usize::from(*len)],
            Self::Heap(words) => words,
        }
    }
    fn as_mut_slice(&mut self) -> &mut [u64] {
        match self {
            Self::Inline { words, len } => &mut words[..usize::from(*len)],
            Self::Heap(words) => words,
        }
    }
    fn include(&mut self, word: u64) {
        if let Some(old) = self.as_mut_slice().iter_mut().find(|old| **old >> 32 == word >> 32) {
            *old |= word;
            return;
        }
        match self {
            Self::Inline { words, len } if usize::from(*len) < words.len() => {
                words[usize::from(*len)] = word;
                *len += 1;
            }
            Self::Inline { words, .. } => {
                let mut heap = Vec::with_capacity(8);
                heap.extend_from_slice(words);
                heap.push(word);
                *self = Self::Heap(heap);
            }
            Self::Heap(words) => words.push(word),
        }
    }
}

/// Coalesce flags by stable output index, ignoring section count and geometry.
pub fn section_flags(sections: impl Iterator<Item = (u32, u32)>) -> SectionFlags {
    let mut flags = SectionFlags::default();
    for (out, chars) in sections {
        flags.include((u64::from(out) << 32) | u64::from(chars & OUTPUT_FLAGS));
    }
    flags.as_mut_slice().sort_unstable();
    flags
}

pub fn write_flags(bytes: &mut Vec<u8>, flags: &SectionFlags) {
    let flags = flags.as_slice();
    bald_cache_codec::write_usize(bytes, flags.len());
    for word in flags {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
}
pub fn read_flags(cursor: &mut Cursor<'_>) -> Option<SectionFlags> {
    let len = cursor.count::<8>()?;
    if len <= 4 {
        let mut words = [0; 4];
        for word in &mut words[..len] {
            *word = u64::from_le_bytes(cursor.array::<8>()?);
        }
        Some(SectionFlags::Inline { words, len: len as u8 })
    } else {
        let words = (0..len).map(|_| Some(u64::from_le_bytes(cursor.array::<8>()?))).collect::<Option<_>>()?;
        Some(SectionFlags::Heap(words))
    }
}

/// Total input flags are needed only after an object's summary changes.
pub fn combined_flags<'a>(summaries: impl Iterator<Item = &'a [u64]>) -> SectionFlags {
    section_flags(summaries.flatten().map(|&word| ((word >> 32) as u32, word as u32)))
}

/// Required flags may be added only when the image already supplies them.
/// Losing flags while other input contributions remain changes their policy.
/// An output with no remaining inputs can keep its retired storage, just as
/// re-placing patches retain unused code and their enclosing output sections.
pub fn flags_preserved(before: &[u64], after: &[u64], output: impl Fn(u32) -> Option<u32>) -> bool {
    let mut previous = before.iter().copied().peekable();
    for &word in after {
        let out = (word >> 32) as u32;
        while previous.peek().is_some_and(|&old| old >> 32 < u64::from(out)) {
            previous.next();
        }
        let now = word as u32;
        let lost = previous.peek().is_some_and(|&old| old >> 32 == u64::from(out) && old as u32 & !now != 0);
        if lost || output(out).is_none_or(|chars| now & !chars != 0) {
            return false;
        }
    }
    true
}

/// A first patch adds bookkeeping to the old tail. Leave growth room so an
/// exact-size reservation does not immediately copy the whole tail again.
pub fn tail_capacity(previous: usize) -> usize {
    if previous == 0 { 0 } else { previous.saturating_add(previous / 16).saturating_add(4096) }
}

/// Sections that may never move: their order between bracketing symbols
/// is their meaning (initializer tables, RTC tables, TLS templates,
/// GNU-style constructor and destructor lists, with or without a
/// priority suffix, and `.eh_frame`, which the unwinder reads from
/// crtbegin's start to the first zero length word).
#[inline]
pub fn fixed_position(name: &[u8]) -> bool {
    let list = match name.get(1) {
        Some(b'C') => return name.starts_with(b".CRT$"),
        Some(b'e') => return eh_frame(name),
        Some(b'r') => return name.starts_with(b".rtc$"),
        Some(b't') => return name.starts_with(b".tls$"),
        Some(b'c' | b'd') => return runtime_list(name),
        Some(b'i') => b".init_array".as_slice(),
        Some(b'f') => b".fini_array".as_slice(),
        _ => return false,
    };
    name.strip_prefix(list).is_some_and(|rest| rest.is_empty() || rest[0] == b'.')
}

/// A part of GNU's constructor or destructor list: `.ctors` or `.dtors`, with
/// or without a priority or a `$` suffix, and GNU ld's `.ctor` and `.dtor`.
#[inline]
pub fn runtime_list(name: &[u8]) -> bool {
    [b".ctor", b".dtor"].iter().any(|list| {
        name.strip_prefix(*list).is_some_and(|rest| {
            rest.is_empty() || rest.strip_prefix(b"s").is_some_and(|rest| matches!(rest, [] | [b'.' | b'$', ..]))
        })
    })
}

/// `.eh_frame`, or a COMDAT piece of it (`.eh_frame$name`, `.eh_frame.name`).
#[inline]
fn eh_frame(name: &[u8]) -> bool {
    name.strip_prefix(b".eh_frame").is_some_and(|rest| rest.is_empty() || matches!(rest[0], b'$' | b'.'))
}

/// A grouped section's group: its name before its first `$`, if it has one.
pub fn group_of(name: &[u8]) -> Option<&[u8]> {
    Some(bald_coff_types::subsection::SubsectionName::parse(name)?.namespace().bytes())
}

/// The sections for which `wanted` holds that `object`'s loaded contributions
/// refer to by symbols of their own: no list of a name's users has these.
pub fn private_uses(object: &CoffObject<'_>, wanted: impl Fn(usize) -> bool) -> Vec<usize> {
    let targets: Vec<(usize, usize)> = (object.symbols.iter().enumerate())
        .filter(|(_, symbol)| symbol.section_number > 0 && symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL)
        .map(|(index, symbol)| (index, symbol.section_number as usize - 1))
        .filter(|&(_, section)| wanted(section))
        .collect();
    let (Some(&(first, _)), Some(&(last, _))) = (targets.first(), targets.last()) else { return Vec::new() };
    // By symbol from `first`: one more than its section, or 0 for no target.
    let mut sections = vec![0; last - first + 1];
    for (index, section) in targets {
        sections[index - first] = section + 1;
    }
    let mut used = vec![false; object.sections.len() + 1];
    for (section, header) in object.sections.iter().enumerate() {
        if header.characteristics & IMAGE_SCN_MEM_DISCARDABLE == 0 {
            for relocation in object.relocs(section) {
                let target = sections.get(relocation.symbol.index().wrapping_sub(first)).copied();
                used[target.unwrap_or_default()] = true;
            }
        }
    }
    (1..used.len()).filter(|&section| used[section]).map(|section| section - 1).collect()
}

/// An absent empty input section needs no output when it defines no address
/// and no other contribution relocates to its section symbol.
pub fn unanchored_empty(object: &CoffObject<'_>, si: usize) -> bool {
    let header = &object.sections[si];
    if header.size_of_raw_data.max(header.virtual_size) != 0 || header.number_of_relocations != 0 {
        return false;
    }
    let number = si as i32 + 1;
    if object.symbols.iter().any(|s| {
        s.section_number == number
            && !(s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_STATIC
                && s.value == 0
                && s.aux_count != 0
                && object.symbol_name(&s) == object.section_name_at(si))
    }) {
        return false;
    }
    !(0..object.sections.len()).any(|section| {
        object.relocs(section).any(|r| object.symbols.get(r.symbol.index()).is_some_and(|s| s.section_number == number))
    })
}
