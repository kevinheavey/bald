pub mod edges;

use bald_elf_abi::Sym;
use bald_elf_types::{Arch, STB_LOCAL, STT_FUNC};
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{Definition, Resolution};
use rustc_hash::{FxHashMap, FxHashSet};

/// GNU bases offsets on omitted empty TLS inputs even without a PT_TLS header.
#[cold]
#[inline(never)]
pub fn empty_tls_base(outsecs: &[bald_layout_merge_types::OutputSection]) -> u64 {
    outsecs
        .iter()
        .filter(|s| s.flags & bald_elf_types::SHF_TLS != 0 && (s.inputs.any() || s.inputs.boundary()))
        .min_by_key(|s| (s.script_index().unwrap_or(usize::MAX), s.rank))
        .map_or(0, |s| s.addr)
}

/// Default GNU rank-27/rank-13 cursors and TLS base share one output walk.
pub fn default_statement_metadata(
    outsecs: &[bald_layout_merge_types::OutputSection],
    fallbacks: [u64; 2],
    tls_base: Option<u64>,
) -> ([u64; 2], u64) {
    let mut readonly = [None::<u64>; 2];
    let mut first_tls: Option<&bald_layout_merge_types::OutputSection> = None;
    for section in outsecs {
        if section.flags & (bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_WRITE) == bald_elf_types::SHF_ALLOC
            && section.rank <= 27
            && section.size != 0
        {
            let end = section.addr + section.size;
            readonly[0] = Some(readonly[0].map_or(end, |previous| previous.max(end)));
            if section.rank <= 13 {
                readonly[1] = Some(readonly[1].map_or(end, |previous| previous.max(end)));
            }
        }
        if tls_base.is_none()
            && section.flags & bald_elf_types::SHF_TLS != 0
            && (section.inputs.any() || section.inputs.boundary())
            && first_tls.is_none_or(|previous| {
                (section.script_index().unwrap_or(usize::MAX), section.rank)
                    < (previous.script_index().unwrap_or(usize::MAX), previous.rank)
            })
        {
            first_tls = Some(section);
        }
    }
    (
        [readonly[0].unwrap_or(fallbacks[0]), readonly[1].unwrap_or(fallbacks[1])],
        tls_base.unwrap_or_else(|| first_tls.map_or(0, |section| section.addr)),
    )
}

/// The part of `image` past its code. A writable section ahead of the code (a
/// note) does not start GNU ld's data segment.
pub fn past_code<'a, 'b>(
    image: &'a [&'b bald_layout_merge_types::OutputSection],
) -> &'a [&'b bald_layout_merge_types::OutputSection] {
    const KINDS: u64 = bald_elf_types::SHF_EXECINSTR | bald_elf_types::SHF_WRITE;
    let code = image.iter().rposition(|s| s.flags & KINDS == bald_elf_types::SHF_EXECINSTR);
    &image[code.unwrap_or(0)..]
}

/// ppc64's default script has `.sbss` ahead of `.data`, so `_edata` and
/// `__bss_start` follow its zeros when no file contents do.
pub fn small_zeros_end<'a>(
    arch: bald_elf_types::Arch,
    image: impl IntoIterator<Item = &'a bald_layout_merge_types::OutputSection>,
) -> Option<u64> {
    if !arch.is_ppc64() {
        return None;
    }
    let mut image = image.into_iter().skip_while(|s| !s.is_nobits() || s.name.as_ref() != b".sbss");
    let small = image.next()?;
    image.all(|s| s.is_nobits()).then_some(small.addr + small.size)
}

/// Whether GNU ld's empty data segment behind `outputs` starts a page, if RELRO
/// is on. The default x86 script names the sections of exceptions a second time
/// behind DATA_SEGMENT_ALIGN, for writable ones. With such a section, read-only,
/// GNU ld 2.42 drops DATA_SEGMENT_ALIGN's skew (measured, for x86-64 and i386).
/// Zero-filled data keeps the place that the layout gave it, unless `starts`
/// gives an address.
pub fn drops_data_skew(outputs: &[bald_layout_merge_types::OutputSection], starts: &[(String, u64)]) -> bool {
    use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHF_WRITE};
    const TABLES: [&[u8]; 5] = [b".eh_frame", b".sframe", b".gnu_extab", b".gcc_except_table", b".exception_ranges"];
    let sized = || outputs.iter().filter(|s| s.size != 0);
    let mut tables =
        sized().filter(|s| s.flags & (SHF_ALLOC | SHF_WRITE) == SHF_ALLOC && TABLES.contains(&s.name.as_ref()));
    let zeros = |s: &bald_layout_merge_types::OutputSection| {
        s.is_nobits() && s.flags & (SHF_ALLOC | SHF_WRITE | SHF_TLS) == SHF_ALLOC | SHF_WRITE
    };
    tables.next().is_some()
        && (starts.iter().any(|(name, _)| matches!(name.as_str(), ".data" | ".bss")) || !sized().any(zeros))
}

/// The static and dynamic tables use different section index widths.
/// Keep the concrete u16 function and its closures visible to the
/// PlacedSection proof, which unfolds them in the dynamic writer.
#[macro_export]
macro_rules! define_section_lookup {
    ($name:ident, $index:ty) => {
        /// Which allocated output section an address falls in, as ld and lld
        /// place a script symbol: inside one first, then the one ending there
        /// (`_end` after `.bss`), then one starting there. TLS sections hold
        /// offsets, not places. The table must be sorted by start address.
        #[inline]
        pub fn $name(by_addr: &[(u64, u64, $index)], value: u64) -> Option<$index> {
            let below = &by_addr[..by_addr.partition_point(|&(addr, _, _)| addr <= value)];
            (below.iter().rev())
                .find(|&&(addr, end, _)| addr <= value && value < end)
                .or_else(|| (below.iter().rev()).find(|&&(addr, end, _)| end == value && addr < end))
                .or_else(|| below.last().filter(|&&(addr, _, _)| addr == value))
                .map(|&(_, _, shndx)| shndx)
        }
    };
}

define_section_lookup!(section_of_value, u32);

/// Auto-generated start/stop bounds carry section identity in their suffix.
#[inline]
pub fn bound_suffix(name: &[u8]) -> Option<&[u8]> {
    name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_"))
}

#[inline]
pub fn is_local_record(symbol: &Sym, name: &[u8]) -> bool {
    // Cheapest tests first: this runs for every global record of a link.
    let visibility = symbol.st_other & 3;
    visibility == 1
        || visibility == 2
        || ((symbol.st_info >> 4 == STB_LOCAL || (name.len() == 21 && name == b"_GLOBAL_OFFSET_TABLE_"))
            && !symbol.is_undef())
}

/// The default GNU script supplies an absent array at its normal output rank.
fn array_fallback(
    name: &[u8],
    outsecs: &[bald_layout_merge_types::OutputSection],
    image_end: u64,
    data_dot: u64,
) -> u64 {
    let rank = writable_rank(name);
    if matches!(name, b".preinit_array" | b".init_array" | b".fini_array" | b".tdata") {
        return outsecs
            .iter()
            .filter(|s| {
                s.flags & (bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_WRITE)
                    == bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_WRITE
                    && u32::from(s.rank) < rank
            })
            // `.tbss` takes no room: GNU's dot after it is its (aligned) start.
            .map(|s| if s.flags & bald_elf_types::SHF_TLS != 0 && s.is_nobits() { s.addr } else { s.addr + s.size })
            .max()
            .unwrap_or(data_dot)
            .max(data_dot);
    }
    outsecs
        .iter()
        .filter(|s| s.flags & bald_elf_types::SHF_ALLOC != 0 && u32::from(s.rank) >= rank)
        .map(|s| s.addr)
        .min()
        .unwrap_or(image_end)
}

/// The default-script rank of a writable section named `name`.
fn writable_rank(name: &[u8]) -> u32 {
    bald_layout_script_order::rank::section_rank(
        name,
        bald_elf_types::SHF_ALLOC
            | bald_elf_types::SHF_WRITE
            | if name == b".tdata" { bald_elf_types::SHF_TLS } else { 0 },
        bald_elf_types::SHT_PROGBITS,
    )
}

/// The `.symtab` section of a missing array's bound `(name, value)` when the
/// value does not tell it. GNU ld's `_bfd_nearby_section` keeps an excluded output
/// section's symbols with the preceding section when none follows, or when it
/// and the following one differ in being TLS or loaded. So the bounds belong
/// to `.tdata` or `.tbss` if one precedes, and to the last read-only section
/// in an image without initialized data. An address in the gap ahead of the
/// data goes with the data. As `SHN_ABS` symbols, bounds in no section would
/// stay behind when `objcopy --change-addresses` moves the image. `indices` are
/// the output section indices, 0 for sections not written. Only for GNU's
/// built-in script (`gnu`).
#[cold]
pub fn gnu_missing_array_owner(
    gnu: bool,
    (name, value): (&[u8], u64),
    outsecs: &[bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    indices: &[u32],
) -> Option<u32> {
    let array = array_section(name).filter(|_| gnu)?;
    if outsecs.iter().any(|s| s.name.as_ref() == array && s.size != 0) {
        return None;
    }
    let rank = writable_rank(array);
    let mut following: Option<(&bald_layout_merge_types::OutputSection, u32)> = None;
    for &id in order.iter().rev() {
        let (section, index) = (&outsecs[id], indices.get(id.index()).copied().unwrap_or(0));
        if section.flags & bald_elf_types::SHF_ALLOC == 0 || index == 0 {
            continue;
        }
        if u32::from(section.rank) < rank {
            let tls = section.flags & bald_elf_types::SHF_TLS != 0;
            return match following.filter(|(next, _)| !next.is_nobits()) {
                _ if tls => Some(index),
                None => (!section.is_nobits()).then_some(index),
                Some((next, owner)) => (section.addr + section.size < value && value < next.addr).then_some(owner),
            };
        }
        following = Some((section, index));
    }
    None
}

/// Resolve an evaluated script owner without recomputing any expressions.
pub fn section_index(
    section: &bald_script_env::SectionRef,
    names: &bald_layout_script_types::SectionNames,
) -> Option<usize> {
    match section {
        bald_script_env::SectionRef::Undefined => None,
        bald_script_env::SectionRef::Name(name) => names.get(name.as_bytes()).map(|id| id.index()),
        bald_script_env::SectionRef::Output(index) => Some(*index as usize),
    }
}

/// GNU aligns its default end symbol even when no BSS bytes are present.
#[inline]
pub fn end_value(value: u64, arch: Arch, gnu: bool) -> u64 {
    let mask = arch.word_size() - 1;
    if gnu { value.wrapping_add(mask) & !mask } else { value }
}

/// Alignment outside an output section keeps the preceding section's identity.
#[inline]
pub fn lookup_address(name: &[u8], value: u64, image_end: u64, arch: Arch, gnu: bool, automatic: bool) -> u64 {
    let end = automatic
        && (matches!(
            name,
            b"_edata" | b"edata" | b"etext" | b"_etext" | b"__etext" | b"_end" | b"end" | b"__exidx_end"
        ) || array_section(name).is_some() && name.ends_with(b"_end"));
    let value = if gnu
        && matches!(
            name,
            b"_end" | b"end" | b"__bss_start" | b"__bss_end__" | b"_bss_end__" | b"__end__" | b"__BSS_END__"
        )
        && value == end_value(image_end, arch, gnu)
    {
        image_end
    } else {
        value
    };
    if end { value.saturating_sub(1) } else { value }
}

/// Logical position of a missing read-only default-script description.
pub fn readonly_dot(outsecs: &[bald_layout_merge_types::OutputSection], rank: u16, fallback: u64) -> u64 {
    outsecs
        .iter()
        .filter(|s| {
            s.flags & (bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_WRITE) == bald_elf_types::SHF_ALLOC
                && s.rank <= rank
                && s.size != 0
        })
        .map(|s| s.addr + s.size)
        .max()
        .unwrap_or(fallback)
}

/// Existing section-bound lookup, including GNU's empty exidx statement dot.
pub fn section_bounds(
    outsecs: &[bald_layout_merge_types::OutputSection],
    names: &bald_layout_script_types::SectionNames,
    name: &[u8],
    load: bool,
    empty_exidx: Option<u64>,
) -> (u64, u64) {
    names
        .get(name)
        .map(|id| {
            let section = &outsecs[id.index()];
            if load {
                (section.lma.get(), (section.lma + section.size).get())
            } else {
                (section.addr, section.addr + section.size)
            }
        })
        .unwrap_or_else(|| {
            let value = empty_exidx.filter(|_| name == b".ARM.exidx").unwrap_or(0);
            (value, value)
        })
}
/// Array bounds use the built-in script's logical dot only in GNU mode.
pub fn array_bounds(
    outsecs: &[bald_layout_merge_types::OutputSection],
    names: &bald_layout_script_types::SectionNames,
    name: &[u8],
    base: u64,
    gnu: Option<(u64, u64)>,
) -> (u64, u64) {
    if names.contains_key(name) {
        return section_bounds(outsecs, names, name, false, None);
    }
    let value = gnu.map_or(base, |(end, dot)| array_fallback(name, outsecs, end, dot));
    (value, value)
}
/// LLD's optional section-end symbols retain the identity of their owner.
pub fn lld_end_section(
    name: &[u8],
    outsecs: &[bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    indices: &[u32],
) -> Option<u32> {
    let section_name = match name {
        b"__init_array_end" => b".init_array".as_slice(),
        b"__fini_array_end" => b".fini_array".as_slice(),
        b"__preinit_array_end" => b".preinit_array".as_slice(),
        b"_end" | b"end" => {
            return order
                .iter()
                .rev()
                .find(|&&id| {
                    let output = &outsecs[id];
                    output.flags & bald_elf_types::SHF_ALLOC != 0
                        && !(output.flags & bald_elf_types::SHF_TLS != 0 && output.is_nobits())
                })
                .and_then(|id| indices.get(id.index()).copied());
        }
        b"_edata" | b"edata" => {
            return order
                .iter()
                .rev()
                .find(|&&id| outsecs[id].flags & bald_elf_types::SHF_ALLOC != 0 && !outsecs[id].is_nobits())
                .and_then(|id| indices.get(id.index()).copied());
        }
        _ => return None,
    };
    // `indices` is empty when no `.symtab` is written (`-s`): no index then.
    order.iter().find(|&&id| outsecs[id].name.as_ref() == section_name).and_then(|id| indices.get(id.index()).copied())
}

pub fn thumb_aliases(files: &[FileRef], resolution: &Resolution<'_>) -> FxHashSet<GlobalId> {
    let aliases: FxHashMap<_, _> = resolution
        .script_symbols
        .iter()
        .filter(|symbol| symbol.sym_type == STT_FUNC)
        .filter_map(|symbol| symbol.alias.map(|target| (symbol.global, target)))
        .collect();
    let mut state = FxHashMap::default();
    let mut path = Vec::new();
    for &start in aliases.keys() {
        let mut current = start;
        let thumb = loop {
            match state.get(&current) {
                Some(3) => break true,
                Some(_) => break false,
                None => {}
            }
            if let Some(&target) = aliases.get(&current) {
                state.insert(current, 1u8);
                path.push(current);
                current = target;
            } else {
                break match resolution.globals[current.index()].def {
                    Definition::Section(origin) => {
                        let symbol = &files[origin.file.index()].symbols[origin.sym.index()];
                        symbol.sym_type() == STT_FUNC && symbol.st_value & 1 != 0
                    }
                    Definition::Absolute { value, sym_type, .. } => sym_type == STT_FUNC && value & 1 != 0,
                    Definition::LinkerDefined
                    | Definition::Common { .. }
                    | Definition::DiscardedCommon { .. }
                    | Definition::Dynamic { .. }
                    | Definition::WeakUndef
                    | Definition::DeferredUndef => false,
                };
            }
        };
        for global in path.drain(..) {
            state.insert(global, if thumb { 3 } else { 2 });
        }
    }
    state.into_iter().filter_map(|(global, state)| (state == 3).then_some(global)).collect()
}

/// Section identity carried by the standard array bounds.
fn array_section(name: &[u8]) -> Option<&'static [u8]> {
    bald_elf_types::array_bound(name).map(|(array, _)| array)
}

/// Header-relative anchors use the first allocated output section even in a gap.
pub fn header_anchor(name: &[u8], lld: bool, names: &bald_layout_script_types::SectionNames) -> bool {
    name == b"__executable_start"
        || lld
            && (name == b"__dso_handle"
                || matches!(name, b"__rela_iplt_start" | b"__rela_iplt_end" | b"__rel_iplt_start" | b"__rel_iplt_end")
                || array_section(name).is_some_and(|section| !names.contains_key(section)))
}

/// Whether `name` is a `--defsym` alias of a symbol LLD places at the image's
/// headers. The alias moves with them, though no section contains them.
pub fn header_alias(aliases: &[(&[u8], &[u8])], lld: bool, name: &[u8]) -> bool {
    lld && bald_resolve_names::alias_targets(aliases, name).any(names_header)
}

fn names_header(name: &[u8]) -> bool {
    matches!(name, b"__ehdr_start" | b"__executable_start" | b"__dso_handle")
}

/// The aliases that `header_alias` accepts, from one pass over their chains.
pub fn header_aliases<'a>(aliases: &[(&'a [u8], &'a [u8])], lld: bool) -> Vec<&'a [u8]> {
    let ends = if lld { alias_ends(aliases, names_header) } else { FxHashMap::default() };
    let moves = |alias: &[u8]| match names_header(alias) {
        true => header_alias(aliases, lld, alias),
        false => ends.get(alias).is_some_and(|end| names_header(end)),
    };
    aliases.iter().map(|&(alias, _)| alias).filter(|&alias| moves(alias)).collect()
}

/// The first name along each alias's chain that `stop` accepts or that is not
/// an alias. A cycle ends after one step for each alias and one more.
pub fn alias_ends<'a>(aliases: &[(&'a [u8], &'a [u8])], stop: impl Fn(&[u8]) -> bool) -> FxHashMap<&'a [u8], &'a [u8]> {
    let mut targets = FxHashMap::default();
    for &(alias, target) in aliases {
        targets.entry(alias).or_insert(target);
    }
    let mut ends: FxHashMap<&[u8], &[u8]> = FxHashMap::default();
    let (mut path, mut cycles) = (Vec::new(), Vec::new());
    for &(alias, _) in aliases {
        let mut name = alias;
        while path.len() <= aliases.len() {
            if let Some(&end) = ends.get(name) {
                name = end;
                break;
            }
            let Some(&target) = targets.get(name).filter(|_| !stop(name)) else { break };
            path.push(name);
            name = target;
        }
        if path.len() > aliases.len() {
            cycles.push((alias, name));
            path.clear();
        }
        ends.extend(path.drain(..).map(|passed| (passed, name)));
    }
    ends.extend(cycles);
    ends
}

#[test]
fn alias_ends_match_a_walk_along_each_chain() {
    let walk = |aliases: &[(&'static [u8], &'static [u8])], name: &'static [u8], stop: &[u8]| {
        let mut name = name;
        for _ in 0..=aliases.len() {
            if stop.contains(&name[0]) {
                break;
            }
            let Some(&(_, target)) = aliases.iter().find(|(alias, _)| *alias == name) else { break };
            name = target;
        }
        name
    };
    let names: [&'static [u8]; 6] = [b"a", b"b", b"c", b"d", b"e", b"__ehdr_start"];
    // Every target of five aliases, in both orders: chains, forks and cycles.
    for case in 0..6usize.pow(5) {
        let mut aliases: Vec<_> = (0..5).map(|i| (names[i], names[case / 6usize.pow(i as u32) % 6])).collect();
        for stop in [b"".as_slice(), b"b", b"ad"] {
            let ends = alias_ends(&aliases, |name| stop.contains(&name[0]));
            assert!(
                aliases
                    .iter()
                    .all(|&(alias, _)| ends.get(alias).copied().unwrap_or(alias) == walk(&aliases, alias, stop))
            );
        }
        for _ in 0..2 {
            for name in names {
                let mut reached = name;
                let expected = (0..aliases.len()).any(|_| {
                    aliases.iter().find(|(alias, _)| *alias == reached).is_some_and(|&(_, target)| {
                        reached = target;
                        target == b"__ehdr_start"
                    })
                });
                assert_eq!(header_alias(&aliases, true, name), expected);
                let listed = header_aliases(&aliases, true).contains(&name);
                assert_eq!(listed, expected && aliases.iter().any(|(alias, _)| *alias == name));
            }
            aliases.reverse();
        }
    }
}

#[test]
fn long_alias_chains_take_one_pass() {
    let names: Vec<_> = (0..200_000).map(|i| format!("s{i}").into_bytes()).collect();
    let mut aliases = vec![(names[0].as_slice(), b"__ehdr_start".as_slice())];
    aliases.extend(names.windows(2).map(|pair| (pair[1].as_slice(), pair[0].as_slice())));
    assert!(header_alias(&aliases, true, aliases[aliases.len() - 1].0));
    let ends = alias_ends(&aliases, |_| false);
    assert!(names.iter().all(|name| ends[name.as_slice()] == b"__ehdr_start"));
}

/// Autogenerated anchors' locality, ELF type and visibility are driver rules.
pub fn anchor_metadata(name: &[u8], lld: bool, explicit: bool) -> Option<(u8, u8)> {
    if explicit {
        return None;
    }
    if matches!(name, b"_DYNAMIC" | b"_GLOBAL_OFFSET_TABLE_" | b"_PROCEDURE_LINKAGE_TABLE_") {
        Some((if lld { bald_elf_types::STT_NOTYPE } else { bald_elf_types::STT_OBJECT }, if lld { 2 } else { 0 }))
    } else if array_section(name).is_some()
        || lld
            && matches!(
                name,
                b"__executable_start"
                    | b"__dso_handle"
                    | b"__rela_iplt_start"
                    | b"__rela_iplt_end"
                    | b"__rel_iplt_start"
                    | b"__rel_iplt_end"
            )
    {
        Some((bald_elf_types::STT_NOTYPE, if lld { 2 } else { 0 }))
    } else {
        None
    }
}

/// Empty arrays share one cursor, so their end has no preceding byte to own.
/// Suppress end-name bias only for missing or empty standard array sections.
pub fn array_lookup_name<'a>(name: &'a [u8], sections: &[bald_layout_merge_types::OutputSection]) -> &'a [u8] {
    if name.ends_with(b"_end")
        && array_section(name).is_some_and(|array| {
            sections.iter().find(|section| section.name.as_ref() == array).is_none_or(|section| section.size == 0)
        })
    {
        b""
    } else {
        name
    }
}

/// The cursor of GNU's empty data statements after the code (`prior`). An
/// empty description just ahead of real writable data sits where that data
/// starts, inside its segment, not at the empty-run cursor a page further on
/// (GNU ld PR 3314).
#[cold]
pub fn empty_data_dot(
    image: &[&bald_layout_merge_types::OutputSection],
    prior: Option<&&bald_layout_merge_types::OutputSection>,
    base: u64,
    cursor: impl Fn(u64, u32) -> u64,
) -> u64 {
    let Some(prior) = prior else {
        return image.first().map_or(base, |s| s.addr);
    };
    let text_end = prior.addr + prior.size;
    let writable = |s: &&&bald_layout_merge_types::OutputSection| {
        s.flags & (bald_elf_types::SHF_WRITE | bald_elf_types::SHF_TLS) == bald_elf_types::SHF_WRITE
            && s.addr >= text_end
    };
    let dot = cursor(text_end, prior.perm_for(false));
    image.iter().filter(writable).map(|s| s.addr).min().map_or(dot, |first| dot.min(first))
}

/// ARM, AArch64 and SH-4 provide `__data_start` inside the default `.data`
/// description, so a reference keeps an empty `.data` placed by `-Tdata`, and
/// `_edata` follows it there (GNU ld PR 3223). `None` under LLD or a script.
#[cold]
pub fn placed_empty_data((lld_or_script, arch): (bool, bald_elf_types::Arch), starts: &[(String, u64)]) -> Option<u64> {
    (!lld_or_script && (arch.is_arm() || arch.is_aarch64() || arch.is_sh4()))
        .then(|| starts.iter().rev().find(|(name, _)| name == ".data").map(|(_, at)| *at))
        .flatten()
}
