pub mod lto;
use anyhow::Result;
use bald_input_archive as archive;
use bald_input_load::InputContext;
use bald_input_storage::par_collect_ok;
use bald_macho_driver_selection::{self as selection, lists};
use bald_macho_input as macho_input;
use bald_macho_load_types::{ArchiveMember, ArchiveName, LoadedInput};
use bald_macho_names::diagnostic_symbol;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub mod order;
pub mod visibility;

pub fn extract_archive_members<'link>(
    par: &bald_par::Par,
    objects: &mut Vec<macho_input::MachoObject<'link>>,
    members: Vec<ArchiveMember<'link>>,
    why_load: bool,
    demangle: bool,
    link_roots: &[&[u8]],
) -> Result<Vec<ArchiveMember<'link>>> {
    let run = extract_archive_members_in(par, objects, (members, &[]), why_load, demangle, link_roots, (None, None));
    run.map(|(remaining, _)| remaining)
}

/// Whether a member may not be loaded for a name: a dylib before its
/// archive on the command line exports it.
pub type Shadowed<'a> = dyn Fn(usize, &[u8]) -> bool + Sync + 'a;

/// The shadow check, and the work it needs first. That work runs beside
/// the start of extraction, which does not consult the check until every
/// member's definitions are numbered.
pub struct Shadow<'a> {
    pub prepare: &'a (dyn Fn(&bald_par::Par) -> Result<()> + Sync + 'a),
    pub shadowed: &'a Shadowed<'a>,
}
/// Members that one task parses.
const TOGETHER: usize = 8;

type ArchiveOrder = FxHashMap<usize, (usize, usize)>;

/// Load the members that the objects need, and first those at the places
/// `forced`, unless the inputs have an order. Returns the others, and without
/// an order the places of the loaded ones as they were in `members`.
pub fn extract_archive_members_in<'link>(
    par: &bald_par::Par,
    objects: &mut Vec<macho_input::MachoObject<'link>>,
    (members, forced): (Vec<ArchiveMember<'link>>, &[usize]),
    why_load: bool,
    demangle: bool,
    link_roots: &[&[u8]],
    (shadow, order): (Option<Shadow<'_>>, Option<&ArchiveOrder>),
) -> Result<(Vec<ArchiveMember<'link>>, Vec<usize>)> {
    if members.is_empty() {
        keep_places(objects)?;
        return Ok((members, Vec::new()));
    }
    let eager = objects.len();
    // The place of each input on the command line, and the order to read them in.
    let orders = order.map(|order| {
        let mut nodes: Vec<_> = objects
            .iter()
            .map(|object| object.data)
            .chain(members.iter().map(|member| match member {
                ArchiveMember::Parsed(object) => object.data,
                ArchiveMember::Lazy { data, .. } => *data,
            }))
            .enumerate()
            .map(|(index, data)| (order.get(&(data.as_ptr() as usize)).copied().unwrap_or((usize::MAX, index)), index))
            .collect();
        nodes.sort_unstable();
        let places: Vec<usize> = nodes.into_iter().map(|(_, index)| index).collect();
        // An earlier pass read the objects that have a place, in the order
        // they stand in: a member it loaded late must not come back before
        // the object that asked for it.
        let (read, unread): (Vec<usize>, Vec<usize>) =
            places.iter().partition(|&&index| objects.get(index).is_some_and(|object| object.layout_order != 0));
        let mut reading = read;
        reading.sort_unstable();
        reading.extend(unread);
        (places, reading)
    });
    enum Selection {
        Suffix(Vec<selection::Selected>),
        /// By number, with the archive members after the objects.
        Interleaved(Vec<usize>, Vec<usize>),
    }
    // The members that were parsed while others were still being selected.
    let mut parsed: Vec<bald_par::Once<Result<macho_input::MachoObject<'link>>>> = Vec::new();
    let load_order = {
        // Every name below is a view into an input mapping retained for the
        // link, so selection allocates no owned byte vector per name.
        let objects_view: &[macho_input::MachoObject<'link>] = objects;
        let number = |par: &bald_par::Par| {
            let member_names: Vec<_> = par.iter(&members).map(ArchiveMember::symbols).collect();
            let definitions: Vec<_> = member_names.iter().map(|names| &*names.defined).collect();
            // Only a name some member defines can select one, so only those get
            // dense IDs, in first-definition order; a common symbol counts, as it
            // satisfies a reference just as a section definition does. Each ID's
            // definer is the first member defining it.
            let numbers = bald_macho_archive_numbers::Numbers::new(par, &definitions)?;
            // Every other reference is looked up in parallel. A name with no ID
            // could never select a member, and dropping it from the queue keeps
            // the relative order of the rest, so the selection is unchanged.
            let id_of = |name: &ArchiveName<'_>| numbers.id(name);
            let dispatcher = id_of(&ArchiveName::new(b"_objc_msgSend"));
            // Only archives offering the dispatcher need this synthetic-demand
            // policy. Explicit selector definitions retain ordinary resolution.
            let local_selectors: FxHashSet<&[u8]> = if dispatcher.is_some() {
                objects_view
                    .iter()
                    .flat_map(|object| {
                        object.symbols.iter().filter_map(|symbol| {
                            let name = object.sym_name(symbol);
                            (symbol.is_ext() && symbol.is_defined_sect() && name.starts_with(b"_objc_msgSend$"))
                                .then_some(name)
                        })
                    })
                    .collect()
            } else {
                FxHashSet::default()
            };
            let demand_id = |name: &ArchiveName<'_>| {
                id_of(name).or_else(|| {
                    dispatcher.filter(|_| {
                        name.bytes().starts_with(b"_objc_msgSend$") && !local_selectors.contains(name.bytes())
                    })
                })
            };
            let demands: Vec<Vec<usize>> =
                par.iter(&member_names).map(|names| lists::numbers(names.undefined.iter(), demand_id)).collect();
            let object_ids: Vec<(Vec<usize>, Vec<usize>)> = par
                .iter(objects_view)
                .map(|object| {
                    let symbols = bald_macho_load_types::macho_archive_symbols(object);
                    (lists::numbers(symbols.defined.iter(), id_of), lists::numbers(symbols.undefined.iter(), demand_id))
                })
                .collect();
            let mut roots = lists::numbers(link_roots.iter(), |&root| demand_id(&ArchiveName::new(root)));
            if orders.is_none() {
                lists::join(&mut roots, object_ids.iter().map(|(_, undefined)| undefined.as_slice()));
            }
            let bald_macho_archive_numbers::Numbers { names, definers, defined, .. } = numbers;
            anyhow::Ok((names, definers, (defined, demands), object_ids, roots))
        };
        let (numbered, prepared) =
            par.join(number, |par| shadow.as_ref().map_or(Ok(()), |shadow| (shadow.prepare)(par)));
        let (names, mut definers, (defined, demands), object_ids, roots) = numbered?;
        prepared?;
        // A name whose first definer comes after a dylib exporting it is
        // the dylib's: no member is loaded for it.
        if let Some(Shadow { shadowed, .. }) = shadow {
            par.iter_mut(&mut definers).zip(&names).for_each(|(definer, name)| {
                *definer = lists::shown(*definer, shadowed(*definer, name.bytes()));
            });
        }
        let mut causes = Vec::new();
        parsed.resize_with(members.len(), bald_par::Once::new);
        let pulled = if let Some((places, reading)) = orders {
            // Archive members come first here.
            let count = members.len();
            let (eager_defined, eager_undefined): (Vec<_>, Vec<_>) = object_ids.into_iter().unzip();
            let files = selection::ordered::extract(
                &selection::ordered::Line {
                    definers: &definers,
                    defined: &(0..count).map(|m| defined.of(m).collect()).chain(eager_defined).collect::<Vec<_>>(),
                    undefined: &demands.into_iter().chain(eager_undefined).collect::<Vec<_>>(),
                    order: &lists::members_first(&reading, eager, count),
                    eager: &(0..count + eager).map(|file| file >= count).collect::<Vec<_>>(),
                },
                &roots,
                |member, id| causes.extend(id.map(|id| (member, id))),
            );
            // Back to the objects first.
            Selection::Interleaved(lists::members_first(&files, count, eager), places)
        } else {
            // Other threads parse the members as this one selects them.
            let (view, first) = (&members, &parsed);
            Selection::Suffix(par.in_place_scope(|_, scope| {
                let parse = |selected: Vec<usize>| {
                    scope.spawn(move |_, _| {
                        for member in selected {
                            if let ArchiveMember::Lazy { name, data, .. } = &view[member] {
                                let object = macho_input::parse_bytes(name.clone(), data);
                                let _ = first[member].set(object.map_err(bald_error_core::Error::into_anyhow));
                            }
                        }
                    });
                };
                let mut waiting = Vec::new();
                let pulled = selection::extract(
                    &selection::Inputs { definers: &definers, undefined: &demands, forced },
                    object_ids.iter().flat_map(|(defined, _)| defined.iter().copied()),
                    roots,
                    |member| defined.of(member),
                    |member, id| {
                        causes.extend(id.map(|id| (member, id)));
                        waiting.push(member);
                        if waiting.len() == TOGETHER {
                            parse(std::mem::take(&mut waiting));
                        }
                    },
                );
                parse(waiting);
                pulled
            }))
        };
        if why_load {
            use anyhow::Context as _;
            use std::io::Write as _;
            let mut stdout = std::io::stdout().lock();
            let mut write = || -> std::io::Result<()> {
                for &(member, reason) in &causes {
                    writeln!(
                        stdout,
                        "{} forced load of {}",
                        diagnostic_symbol(names[reason].bytes(), demangle),
                        members[member].name()
                    )?;
                }
                stdout.flush()
            };
            write().context("cannot write -why_load report")?;
        }
        pulled
    };
    // Preserve definition-read order through parallel materialization. Original
    // file ordinals separately control section placement for interleaved inputs.
    let mut members: Vec<_> = members.into_iter().map(Some).collect();
    let mut parsed: Vec<_> = parsed.into_iter().map(bald_par::Once::into_inner).collect();
    let mut suffix_places = Vec::new();
    let mut loaded = Vec::new();
    let (selected, interleaved) = match load_order {
        Selection::Suffix(mut handles) => {
            // Keep the objects in the order they were read, which decides
            // between weak copies, and number them in the order of placement.
            if !handles.is_sorted_by_key(selection::Selected::read) {
                let first = place_last(objects)? + 1;
                let mut placed: Vec<_> = handles.into_iter().zip(first..).collect();
                placed.sort_unstable_by_key(|(handle, _)| handle.read());
                let (sorted, places): (Vec<_>, Vec<u32>) = placed.into_iter().unzip();
                handles = sorted;
                suffix_places = places;
            }
            // An error is reported for the first member read that has one.
            objects.reserve(handles.len());
            loaded.reserve_exact(handles.len());
            for handle in handles {
                loaded.push(handle.member());
                objects.push(match parsed[handle.member()].take() {
                    Some(object) => {
                        members[handle.member()] = None;
                        object?
                    }
                    None => handle.take(&mut members).materialize()?,
                });
            }
            (Vec::new(), None)
        }
        Selection::Interleaved(nodes, places) => {
            let selected = (nodes.iter())
                .filter_map(|node| node.checked_sub(eager))
                .map(|member| members[member].take().expect("each file is loaded once"))
                .collect();
            (selected, Some((places, nodes)))
        }
    };
    let remaining: Vec<_> = members.into_iter().flatten().collect();
    if let Some((places, load_order)) = interleaved {
        let mut ordinals = vec![0; eager + selected.len() + remaining.len()];
        for (rank, &node) in places.iter().enumerate() {
            ordinals[node] = u32::try_from(rank + 1)?;
        }
        let mut original: Vec<_> = std::mem::take(objects).into_iter().map(Some).collect();
        let mut selected = par_collect_ok(par, par.into_iter(selected).map(ArchiveMember::materialize))?.into_iter();
        objects.extend(load_order.into_iter().map(|node| {
            let mut object = if node < eager { original[node].take().unwrap() } else { selected.next().unwrap() };
            object.layout_order = ordinals[node];
            object
        }));
        return Ok((remaining, loaded));
    }
    for (object, place) in objects[eager..].iter_mut().zip(suffix_places) {
        object.layout_order = place;
    }
    keep_places(objects)?;
    Ok((remaining, loaded))
}

/// Place the objects that have no `layout_order` yet after the others, and
/// return the last place.
fn place_last(objects: &mut [macho_input::MachoObject<'_>]) -> Result<u32> {
    let mut last = objects.iter().map(|object| object.layout_order).max().unwrap_or(0);
    for object in objects.iter_mut().filter(|object| object.layout_order == 0) {
        last = last.checked_add(1).ok_or_else(|| anyhow::anyhow!("too many input files"))?;
        object.layout_order = last;
    }
    Ok(last)
}

/// Objects added since places were given out would otherwise come first.
fn keep_places(objects: &mut [macho_input::MachoObject<'_>]) -> Result<()> {
    if objects.iter().any(|object| object.layout_order != 0) {
        place_last(objects)?;
    }
    Ok(())
}

#[expect(clippy::wildcard_enum_match_arm)]
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn load_archive<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    path: &std::path::Path,
    data: &'link [u8],
    whole_archive: bool,
    (objc_load, arch_errors_fatal): (bool, bool),
    target_cputype: Option<i32>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> Result<LoadedInput<'link>> {
    let thin = data.starts_with(bald_ar::THIN_MAGIC);
    let name = input_context.storage().retain(bald_input_file_name::of_path(path).into_owned()).as_str();
    let mut members = archive::parse_archive_at_path(par, input_context, name, path, data, thin)?;
    let mut has_bitcode = false;
    // The first member skipped for its architecture, and that architecture.
    let mut foreign: Option<(&str, i32)> = None;
    members.retain(|member| {
        let bitcode = bald_llvm_lto::is_bitcode(member.data);
        has_bitcode |= bitcode;
        let supported = bitcode || bald_macho_read::filetype(member.data) == bald_macho_types::MH_OBJECT;
        if !supported && whole_archive {
            diagnostics.warn(format_args!("{}: archive member is not a 64-bit Mach-O object", member.name));
        }
        // As ld64 does, a member built for another architecture defines
        // nothing: it must not hide a later archive's definition.
        // libLTO would merge bitcode for another architecture into the
        // image or abort; a member without a known triple stays.
        let cputype = if bitcode {
            target_cputype.and(bald_llvm_irsymtab::target_triple(member.data).and_then(bitcode_cputype))
        } else {
            member.data.get(4..8).map(|b| i32::from_le_bytes(b.try_into().unwrap()))
        };
        let known = !bitcode || cputype.is_some();
        if supported && known && target_cputype.is_some_and(|target| cputype != Some(target)) {
            if let Some(cputype) = cputype {
                foreign.get_or_insert((member.name, cputype));
            }
            if whole_archive && !arch_errors_fatal {
                diagnostics.warn(format_args!("{}: archive member is built for another architecture", member.name));
            }
            return false;
        }
        supported
    });
    // ld64.lld reports a lazy archive once, by its first member. One that
    // also holds members for the target still serves those.
    let reported = if whole_archive { arch_errors_fatal } else { members.is_empty() };
    if reported && let (Some((member, found)), Some(target)) = (foreign, target_cputype) {
        let shown = if whole_archive { member } else { name };
        let (found, target) = (bald_macho_fat::cputype_name(found), bald_macho_fat::cputype_name(target));
        let message =
            format!("{shown} has architecture {found} which is incompatible with target architecture {target}");
        if arch_errors_fatal {
            anyhow::bail!(message);
        }
        diagnostics.warn(format_args!("{message}"));
    }
    let source_order =
        if has_bitcode { members.iter().map(|member| member.data.as_ptr() as usize).collect() } else { Vec::new() };
    let (bitcode, macho): (Vec<_>, Vec<_>) =
        members.into_iter().partition(|member| bald_llvm_lto::is_bitcode(member.data));
    let bitcode: Vec<(String, Option<String>, &'link [u8])> = bitcode
        .into_iter()
        .map(|member| {
            let (shown, identifier) = match archive::lto::parts(archive::lto::LiteralName(member.name), name.len()) {
                Some((archive, member, offset)) => (
                    archive::lto::display(archive, member),
                    Some(archive::lto::format(archive, member, offset, archive::lto::Port::Macho)),
                ),
                None => (member.name.to_string(), None),
            };
            (shown, identifier, member.data)
        })
        .collect();
    // A Rust rlib is a crate on the dependency graph, and a link needs
    // nearly all of its codegen units, so scanning its members' symbols
    // before parsing the selected ones parses them twice. Parse it outright.
    let rlib = path.extension().is_some_and(|extension| extension == "rlib");
    if bitcode.is_empty()
        && !whole_archive
        && !objc_load
        && !rlib
        && bald_performance_policy::macho::PRODUCTION.lazy_archive_symbols(macho.len())
    {
        return Ok(LoadedInput::Archive(par_collect_ok(
            par,
            par.into_iter(macho).map(|member| ArchiveMember::scan(member.name.to_string(), member.data)),
        )?));
    }
    // Retain the eager fast path for valid dense archives. Failed members
    // can still supply lazy names, but demanded/forced providers must parse.
    let parsed = {
        par_collect_ok(
            par,
            par.into_iter(macho).map(|member| match macho_input::parse_bytes(member.name.to_string(), member.data) {
                Ok(object) => Ok(ArchiveMember::Parsed(object)),
                Err(error) => {
                    if whole_archive
                        || (objc_load
                            && has_objc_sections(member.data)
                                .map_err(|error| bald_macho_read::error_in(member.name, error))?)
                    {
                        return Err(error.into_anyhow());
                    }
                    ArchiveMember::scan(member.name.to_string(), member.data)
                }
            }),
        )
    }?;
    let (mut forced, members) = if whole_archive || objc_load {
        let mut forced = Vec::new();
        let mut members = Vec::new();
        for member in parsed {
            match member {
                ArchiveMember::Parsed(object) if whole_archive || has_objc_definitions(&object) => {
                    forced.push(object);
                }
                other => members.push(other),
            }
        }
        (forced, members)
    } else {
        (Vec::new(), parsed)
    };
    if objc_load && !whole_archive {
        forced.sort_by_key(|object| !has_objc_class(object));
    }
    if !bitcode.is_empty() {
        return Ok(LoadedInput::ArchiveBitcode { source_order, forced, members, bitcode, whole: whole_archive });
    }
    if whole_archive {
        return Ok(LoadedInput::WholeArchive(forced));
    }
    if objc_load {
        return Ok(LoadedInput::ObjcArchive(forced, members));
    }
    Ok(LoadedInput::Archive(members))
}

/// -ObjC extracts class and category definitions, and Swift code (any
/// `__TEXT,__swift*` section), as ld64 and lld do. Selector strings, image
/// info and CFStrings alone do not define either and must remain lazy.
fn has_objc_class(object: &macho_input::MachoObject<'_>) -> bool {
    object
        .symbols
        .iter()
        .any(|symbol| symbol.is_defined_sect() && object.sym_name(symbol).starts_with(b"_OBJC_CLASS_$_"))
}
pub fn has_objc_definitions(object: &macho_input::MachoObject<'_>) -> bool {
    has_objc_class(object)
        || object.sections.iter().any(|section| {
            matches!(section.sectname.as_str(), "__objc_classlist" | "__objc_catlist")
                || (section.in_segment(bald_macho_types::Segment::Text) && section.sectname.starts_with("__swift"))
        })
}

// Only needed when full parsing failed: decide whether -ObjC selected the
// corrupt provider without interpreting its relocations. Bounds-check every
// section against its owning command, not the rest of the file.
fn has_objc_sections(data: &[u8]) -> Result<bool> {
    use bald_macho_read::{command_iter, read_at, read_header};
    use bald_macho_types::{LC_SEGMENT, LC_SEGMENT_64, Section, Section64, SegmentCommand, SegmentCommand64};
    let header = read_header(data)?;
    for (_, command, bytes) in command_iter(data, &header)? {
        let (nsects, start, stride, narrow) = match command.cmd {
            LC_SEGMENT => (read_at::<SegmentCommand>(bytes, 0, "segment")?.nsects, 56, 68, true),
            LC_SEGMENT_64 => (read_at::<SegmentCommand64>(bytes, 0, "segment")?.nsects, 72, 80, false),
            _ => continue,
        };
        for i in 0..nsects as usize {
            let (sectname, segname) = if narrow {
                let section: Section = read_at(bytes, start + i * stride, "section")?;
                (section.sectname, section.segname)
            } else {
                let section: Section64 = read_at(bytes, start + i * stride, "section")?;
                (section.sectname, section.segname)
            };
            let end = sectname.iter().position(|&b| b == 0).unwrap_or(16);
            let name = &sectname[..end];
            if matches!(name, b"__objc_classlist" | b"__objc_catlist")
                || (segname.starts_with(b"__TEXT\0") && name.starts_with(b"__swift"))
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The Mach-O CPU type of a bitcode target triple, when bald knows it.
pub fn bitcode_cputype(triple: &[u8]) -> Option<i32> {
    let arch = triple.split(|&byte| byte == b'-').next()?;
    Some(match arch {
        b"arm64" | b"arm64e" | b"aarch64" => bald_macho_types::CPU_TYPE_ARM64,
        b"x86_64" | b"x86_64h" => bald_macho_types::CPU_TYPE_X86_64,
        b"i386" | b"i686" => 7,
        b"arm64_32" => 0x0200_000c,
        _ if arch.starts_with(b"armv7") || arch.starts_with(b"thumbv7") => bald_macho_types::CPU_TYPE_ARM,
        _ => return None,
    })
}
