mod characteristics;
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SCN_LNK_COMDAT,
};
use bald_pe_icf_types::folds::Folds;
use bald_pe_placements::Placements;
use bald_pe_section_order::name_key;
use bald_pe_section_plan::{Contribution, Discovered, attributes::standard_characteristics};
use bald_pe_write_plan::{OutSec, Placement, canonical};
use bald_pe_write_types::{InputSectionRef, OutputSectionId};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

fn output_section(name: &[u8]) -> OutSec {
    OutSec::unplaced(name, 0, 1, 0, false)
}

type NameClass<'a> = (&'a [u8], u32, &'a [u8]);

fn local_output<'a>(
    name: &'a [u8],
    chars: u32,
    input: &'a [u8],
    sections: &mut Vec<OutSec>,
    names: &mut Vec<NameClass<'a>>,
) -> OutputSectionId {
    let index = OutputSectionId::from_usize_unchecked(sections.len());
    sections.push(output_section(name));
    names.push((name, chars, input));
    index
}

/// How contributions are grouped into output sections.
#[derive(Clone, Copy, Default)]
pub struct DiscoveryOptions {
    pub gnu_ld: bool,
    /// MSVC contributions, with the object index for combined code generation.
    pub msvc_ltcg: Option<bald_coff_types::MsvcCodegen<usize>>,
    /// `/GUARD:CF`: code sections align to 16 bytes.
    pub guard_cf: bool,
    /// lld-link: only GCC's `name.suffix` spellings join `name`, as lld's
    /// getOutputSectionName() takes them; GNU ld's script also moves
    /// `.gcc_except_table` into `.text` and `.data2` into `.data`.
    pub lld_link: bool,
    /// A GNU-style link or lld-link's MinGW mode (`-lldmingw`): COMDAT
    /// selection merges `SAME_SIZE` with `ANY`, as lld's MinGW mode does.
    pub mingw: bool,
    /// LLD's MinGW output names end at the first dot after the leading one.
    pub mingw_names: bool,
    /// `/FORCE:MULTIPLE` or GNU `--allow-multiple-definition`: COMDAT
    /// duplicates selection rejects keep the first copy.
    pub force_multiple: bool,
    /// `/FORCE:MULTIPLE`: report each one, where GNU ld keeps them silently.
    pub warn_multiple: bool,
    /// An ARM64EC image: code sections keep each machine's code apart.
    pub arm64ec: bool,
    /// lld-link's `/VERBOSE`: report the sections collection and folding remove.
    pub verbose: bool,
}

pub fn discover<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    comdat_kept: &[Vec<bool>],
    selected: Option<&[Vec<bool>]>,
    folds: &Folds,
    export_targets: &[&[u8]],
    DiscoveryOptions { gnu_ld, guard_cf, lld_link, mingw_names, arm64ec, .. }: DiscoveryOptions,
) -> Discovered<'a> {
    let split = lld_link || mingw_names;
    // GNU pe.em excludes archive import trampolines if all references use
    // their IAT slots. Index relocation demand once, only for that emulation.
    // An export and a weak external's fallback name the trampoline too.
    let demanded: FxHashSet<&[u8]> = if gnu_ld && objects.first().is_some_and(|o| o.header.machine == 0x14c) {
        let fallbacks = objects.iter().flat_map(|o| {
            (0..o.symbols.len()).filter_map(move |index| {
                let fallback = o.weak_fallback_index(bald_coff_types::SymbolId::from_usize_unchecked(index))?;
                (fallback.index() < o.symbols.len()).then(|| o.symbol_name_at(fallback))
            })
        });
        objects
            .iter()
            .flat_map(|o| {
                (0..o.sections.len()).flat_map(move |si| {
                    o.relocs(si)
                        .filter_map(move |r| o.symbols.get(r.symbol.index()).map(|symbol| o.symbol_name(&symbol)))
                })
            })
            .chain(fallbacks)
            .chain(export_targets.iter().copied())
            .collect()
    } else {
        FxHashSet::default()
    };
    // Classify contributions per object in parallel, then merge the handful of
    // output-section names per object in object order.
    let mut discovered: Vec<_> = par
        .iter(objects)
        .enumerate()
        .map(|(oi, o)| {
            let mut outsecs: Vec<OutSec> = Vec::new();
            let mut out_index: FxHashMap<&'a [u8], OutputSectionId> = FxHashMap::default();
            // Ordinary objects need one name lookup. Only permission variants
            // allocate a second table; the common path hashes no extra flags.
            let mut variants: FxHashMap<(&'a [u8], u32), OutputSectionId> = FxHashMap::default();
            let mut names = Vec::new();
            let mut listed = Listed::new(folds.of_object(oi));
            // Most sections of a C++ object are copies that lost: visit only the rest.
            let mut pl = bald_pe_placements::Builder::new(o.sections.len());
            let mut delay_descriptor = false;
            let import_member = !demanded.is_empty()
                && o.sections.iter().enumerate().any(|(si, _)| o.section_name_at(si) == b".idata$5")
                && o.origin.source(&o.name).with_native_parts(|_, member| member.is_some());
            let kept = &comdat_kept[oi][..];
            let selected = selected.map(|selected| &selected[oi][..]);
            for (si, sh) in o.sections.iter().enumerate() {
                if !kept[si] && !selected.is_some_and(|selected| selected[si]) && !import_member {
                    continue;
                }
                let import_stub = import_member
                    && o.section_name_at(si) == b".text"
                    && o.symbols.iter().any(|s| {
                        s.section_number as usize == si + 1
                            && s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                    })
                    && !o.symbols.iter().any(|s| {
                        s.section_number as usize == si + 1
                            && s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                            && demanded.contains(o.symbol_name(&s))
                    });
                // lld-link replaces the generated `.reloc`'s input chunks with
                // the base relocations, so an input `.reloc` contribution has
                // no address: relocations to it are errors, not a second
                // `.reloc` section. GNU ld's script keeps `*(.reloc)`.
                let droppable =
                    o.is_droppable_section(si) && !o.is_kept_dwarf(si) || !gnu_ld && o.section_name_at(si) == b".reloc";
                if droppable || import_stub || !kept[si] {
                    // An unused trampoline's name still conflicts with another definition.
                    if !droppable && (import_stub || selected.is_some_and(|selected| selected[si])) {
                        pl.collect(si);
                    }
                    continue;
                }
                let name = o.section_name_at(si);
                delay_descriptor |= gnu_ld && name == b".text$2";
                let comdat = sh.characteristics & IMAGE_SCN_LNK_COMDAT != 0;
                let (cn, mut key) = output_of(name, comdat, (gnu_ld, lld_link, mingw_names));
                // crtend's `.eh_frame` opens with the table's zero
                // terminator: last, wherever its object falls among archive
                // members (GNU ld keeps the command line's order).
                if cn == b".eh_frame"
                    && (mingw_names && crtend(&o.name) || o.section_data(sh).starts_with(&[0, 0, 0, 0]))
                {
                    key = u64::MAX;
                }
                let chars = if split {
                    characteristics::input(cn, sh.characteristics)
                } else {
                    sh.characteristics & 0xFF00_00E0
                };
                let class = if split {
                    chars
                } else if gnu_ld {
                    0
                } else {
                    chars & 0x80
                };
                let idx = match out_index.get(cn) {
                    Some(&idx)
                        if if split {
                            outsecs[idx.index()].chars == chars
                        } else {
                            gnu_ld || outsecs[idx.index()].chars & 0x80 == class
                        } =>
                    {
                        idx
                    }
                    Some(_) => *variants
                        .entry((cn, class))
                        .or_insert_with(|| local_output(cn, class, name, &mut outsecs, &mut names)),
                    None => {
                        let output = local_output(cn, class, name, &mut outsecs, &mut names);
                        out_index.insert(cn, output);
                        output
                    }
                };
                // Standard names always bind their canonical section. Only
                // custom names use input-name priority for named /MERGE rules.
                if split && standard_characteristics(cn).is_none() && name < names[idx.index()].2 {
                    names[idx.index()].2 = name;
                }
                let os = &mut outsecs[idx.index()];
                os.chars |= chars;
                let a = sh.contribution_alignment(guard_cf);
                os.align = os.align.max(a);
                pl.place(si, Placement { out: idx, ..Placement::default() });
                let input = InputSectionRef::from_indices_unchecked(oi, si);
                listed.add((input, idx, key), name.len() > 8);
            }
            let delay = if delay_descriptor {
                let mut families = Vec::new();
                let mut descriptor = false;
                for symbol in o.symbols.iter().filter(|symbol| symbol.section_number > 0) {
                    let name = o.symbol_name(&symbol);
                    if let Some(stem) = name.strip_prefix(b"__DELAY_IMPORT_DESCRIPTOR_") {
                        descriptor = true;
                        families.push([b"__".as_slice(), stem, b"_iname"].concat());
                    } else if name.starts_with(b"__tailMerge_") || name.starts_with(b"___tailMerge_") {
                        // i386's leading-underscore option decorates this
                        // private thunk too. Retain its actual defined name.
                        families.push(name.to_vec());
                    }
                }
                if descriptor { families } else { Vec::new() }
            } else {
                Vec::new()
            };
            (outsecs, names, pl.finish(), (listed.contributions, listed.long_names), delay)
        })
        .collect();
    // Old dlltool delay slots must stay writable. Discover their symbol
    // families during the existing pass; ordinary links pay no extra scan.
    let delayed: FxHashSet<Vec<u8>> = discovered.iter_mut().flat_map(|(_, _, _, _, names)| names.drain(..)).collect();
    if !delayed.is_empty() {
        for (object, (sections, names, _, _, _)) in objects.iter().zip(&mut discovered) {
            if object.symbols.iter().any(|symbol| delayed.contains(object.symbol_name(&symbol))) {
                for (section, (name, _, _)) in sections.iter_mut().zip(names) {
                    if *name == b".idata" {
                        *name = b".didata";
                        section.name = b".didata".to_vec();
                    }
                }
            }
        }
    }
    let mut outsecs: Vec<OutSec> = Vec::new();
    let mut out_index: FxHashMap<&'a [u8], OutputSectionId> = FxHashMap::default();
    let mut groups = FxHashMap::default();
    let mut primary = FxHashMap::default();
    // Objects repeat the same few sections: merge each block's in parallel.
    let blocks: Vec<Block<'_>> = par.chunks(&discovered, BLOCK).map(Block::of).collect();
    let mut remaps = Vec::with_capacity(blocks.len());
    for block in &blocks {
        let mut remap = Vec::with_capacity(block.sections.len());
        for &Local { name, chars, input_name, all_chars, align } in &block.sections {
            // LLD's standard sections keep their own permissions even if the
            // first input of that name has a different characteristic set.
            if split
                && !out_index.contains_key(name)
                && let Some(default) = standard_characteristics(name)
            {
                let id = *groups.entry((name, default)).or_insert_with(|| {
                    let id = OutputSectionId::from_usize_unchecked(outsecs.len());
                    let mut output = output_section(name);
                    output.chars = default;
                    outsecs.push(output);
                    id
                });
                out_index.insert(name, id);
            }
            let index = *groups.entry((name, chars)).or_insert_with(|| {
                let index = OutputSectionId::from_usize_unchecked(outsecs.len());
                outsecs.push(output_section(name));
                index
            });
            if !split {
                out_index.entry(name).or_insert(index);
            } else if standard_characteristics(name).is_none() {
                let priority = (input_name, chars);
                let previous = primary.entry(name).or_insert(priority);
                if priority <= *previous {
                    *previous = priority;
                    out_index.insert(name, index);
                }
            }
            let output = &mut outsecs[index.index()];
            output.chars |= all_chars;
            if gnu_ld && name == b".idata" {
                output.chars = bald_coff_types::IMAGE_SCN_CNT_INITIALIZED_DATA | bald_coff_types::IMAGE_SCN_MEM_READ;
            }
            if gnu_ld && output.chars & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_CNT_INITIALIZED_DATA) != 0 {
                // A GNU output with code/data contents is not an uninitialized
                // section merely because another contribution is zero-backed.
                output.chars &= !IMAGE_SCN_CNT_UNINITIALIZED_DATA;
            }
            output.align = output.align.max(align);
            remap.push(index);
        }
        remaps.push(remap);
    }
    if split {
        characteristics::merge_destinations(objects, &mut outsecs, &mut out_index);
    }
    let mut long_names: Vec<u64> =
        discovered.iter_mut().flat_map(|(_, _, _, (_, long_names), _)| long_names.drain(..)).collect();
    long_names.sort_unstable();
    long_names.dedup();
    let remap = |at: usize| {
        let (block, sections) = (&remaps[at / BLOCK], &blocks[at / BLOCK].objects[at % BLOCK]);
        move |out: OutputSectionId| block[sections[out.index()] as usize]
    };
    // Placing the sections gives each its output section with its offset. Only
    // a script and ARM64EC's order look before.
    if gnu_ld || arm64ec {
        par.iter_mut(&mut discovered).enumerate().for_each(|(at, (_, _, placements, ..))| {
            let remap = remap(at);
            placements.for_each_kept(|_, placement| placement.out = remap(placement.out));
        });
    }
    let mut starts = vec![0];
    for (.., (contributions, _), _) in &discovered {
        starts.push(starts[starts.len() - 1] + contributions.len());
    }
    let (placements, contributions): (Vec<_>, Vec<_>) =
        discovered.into_iter().map(|(_, _, placements, (contributions, _), _)| (placements, contributions)).unzip();
    let runs = (par.into_iter(contributions).enumerate()).map(|(at, contributions)| {
        let remap = remap(at);
        contributions.into_iter().map(move |(input, out, key)| (input, remap(out), key))
    });
    let contributions = bald_parallel_write::runs::collect(runs, |at| starts[at]);

    Discovered { outsecs, out_index, placements, contributions, long_names }
}

/// The contributions of an object, but for those that identical-code folding
/// removed, and the keys of those with a name longer than a key.
struct Listed<'f> {
    folded: &'f [(InputSectionRef, InputSectionRef)],
    contributions: Vec<Contribution>,
    long_names: Vec<u64>,
}

impl<'f> Listed<'f> {
    fn new(folded: &'f [(InputSectionRef, InputSectionRef)]) -> Self {
        Self { folded, contributions: Vec::new(), long_names: Vec::new() }
    }

    /// The next section. They come in order, as `folded` is.
    fn add(&mut self, contribution: Contribution, long: bool) {
        let (input, _, key) = contribution;
        if self.folds(input) {
            return;
        }
        if long && !self.long_names.contains(&key) {
            self.long_names.push(key);
        }
        self.contributions.push(contribution);
    }

    /// Whether another section takes the place of `input`.
    fn folds(&mut self, input: InputSectionRef) -> bool {
        while let [(removed, _), rest @ ..] = self.folded {
            if *removed > input {
                return false;
            }
            self.folded = rest;
            if *removed == input {
                return true;
            }
        }
        false
    }
}

/// What an object's contributions gave: its output sections, their names,
/// its placements, contributions and sort keys, and its delay-load families.
type Object<'a, C> = (Vec<OutSec>, Vec<(&'a [u8], u32, &'a [u8])>, Placements, C, Vec<Vec<u8>>);

const BLOCK: usize = 128;

/// One output section of a block of objects, by its name and characteristics.
struct Local<'a> {
    name: &'a [u8],
    chars: u32,
    /// The least name of an input section, which named `/MERGE` rules rank by.
    input_name: &'a [u8],
    /// Every contribution's characteristics, and their largest alignment.
    all_chars: u32,
    align: u64,
}

/// The output sections of a block of objects, in the order they first appear.
struct Block<'a> {
    sections: Vec<Local<'a>>,
    /// Each object's sections' positions in `sections`.
    objects: Vec<Vec<u32>>,
}

impl<'a> Block<'a> {
    fn of<C>(objects: &[Object<'a, C>]) -> Self {
        let mut sections: Vec<Local<'a>> = Vec::new();
        let mut at = FxHashMap::default();
        let objects = objects
            .iter()
            .map(|(outputs, names, ..)| {
                let ids = outputs.iter().zip(names).map(|(output, &(name, chars, input_name))| {
                    let id = *at.entry((name, chars)).or_insert_with(|| {
                        sections.push(Local { name, chars, input_name, all_chars: 0, align: 0 });
                        sections.len() as u32 - 1
                    });
                    let section = &mut sections[id as usize];
                    section.input_name = section.input_name.min(input_name);
                    section.all_chars |= output.chars;
                    section.align = section.align.max(output.align);
                    id
                });
                ids.collect()
            })
            .collect();
        Self { sections, objects }
    }
}

fn crtend(path: &str) -> bool {
    let path = path.strip_suffix(')').and_then(|member| member.rsplit_once('(').map(|(_, name)| name)).unwrap_or(path);
    let Some(stem) = path.strip_suffix(".o") else { return false };
    stem.ends_with("crtend") || stem.as_bytes().split_last().is_some_and(|(_, stem)| stem.ends_with(b"crtend"))
}

/// The output section that the name of an input section asks for, and what
/// sorts it there: a name's key, but for the places that GNU ld's script gives.
fn output_of(name: &[u8], comdat: bool, (gnu_ld, lld_link, mingw_names): (bool, bool, bool)) -> (&[u8], u64) {
    let (output, key) = if mingw_names {
        mingw_output(name, comdat)
    } else if let Some(placed) = gnu_placement(name, lld_link) {
        placed
    } else {
        (canonical(name), name_key(name))
    };
    (output, if gnu_ld { script_key(name, output, key) } else { key })
}

/// LLD's MinGW names end at a `$`, or at the first dot after the leading one.
fn mingw_output(name: &[u8], comdat: bool) -> (&[u8], u64) {
    let end = match name {
        [] | [b'$', ..] => 0,
        [_, rest @ ..] => 1 + rest.iter().position(|&byte| byte == b'$' || byte == b'.').unwrap_or(rest.len()),
    };
    let output = &name[..end];
    // LLD's `shouldStripSectionSuffix`: a MinGW COMDAT in a
    // standard section names its group after the `$`, so it
    // keeps input order with the plain section, unsorted.
    let grouped = comdat
        && name.get(end) == Some(&b'$')
        && matches!(output, b".text" | b".data" | b".rdata" | b".pdata" | b".xdata" | b".eh_frame");
    (output, name_key(if grouped { output } else { name }))
}

/// The key of a name where GNU ld's script has an order of its own.
fn script_key(name: &[u8], output: &[u8], key: u64) -> u64 {
    if output == b".xdata" {
        1
    } else if name == b".tls$AAA" {
        0
    } else if name.starts_with(b".CRT$") {
        let group = match name.get(6) {
            Some(b'C') => 1,
            Some(b'I') => 2,
            Some(b'L') => 3,
            Some(b'P') => 4,
            Some(b'T') => 5,
            _ => 6,
        };
        (key & 0x00ff_ffff_ffff_ffff) | (group << 56)
    } else {
        key
    }
}

/// GNU ld's default PE script places sections GCC names in the ELF style:
/// the output section, and a sort key for the contribution (a name key, or
/// one of the two below). `None` leaves the COFF `$` grouping to decide.
fn gnu_placement(name: &[u8], lld_link: bool) -> Option<(&'static [u8], u64)> {
    // Every `.eh_frame*` in input order: crtbegin's opens the table and
    // crtend's zero terminates it, the per-function fragments between. No
    // name's key starts with a zero byte.
    const INPUT_ORDER: u64 = 1;
    // After the rest of `.text`, as the script ends it.
    const LAST: u64 = u64::MAX;
    let key = name_key(name);
    if name.starts_with(b".text.") || name.starts_with(b".gnu.linkonce.t.") {
        return Some((b".text", if lld_link { key } else { name_key(b".text") }));
    }
    if name.starts_with(b".eh_frame") {
        return Some((b".eh_frame", INPUT_ORDER));
    }
    if name.starts_with(b".pdata.") {
        return Some((b".pdata", key));
    }
    if name.starts_with(b".xdata.") {
        return Some((b".xdata", key));
    }
    if lld_link {
        return None;
    }
    if name.starts_with(b".gcc_except_table") {
        return Some((b".text", LAST));
    }
    if name.starts_with(b".ctors.") {
        return Some((b".ctors", key));
    }
    if name.starts_with(b".dtors.") {
        return Some((b".dtors", key));
    }
    // Those of one name stay together: a program walks the list in `.jcr`.
    Some(match name {
        b".ctor" => (b".ctors", key),
        b".dtor" => (b".dtors", key),
        b".init" => (b".text", 0),
        b".glue_7t" => (b".text", LAST - 3),
        b".glue_7" => (b".text", LAST - 2),
        b".gcc_exc" => (b".text", LAST - 1),
        b".fini" => (b".fini", LAST),
        // Between `.data` and `.data$*`, and behind those.
        b".data2" => (b".data", name_key(b".data") + 1),
        b".jcr" => (b".data", name_key(b".data%")),
        b".data_cygwin_nocopy" => (b".data", LAST),
        _ => return None,
    })
}
