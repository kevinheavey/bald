use crate::{
    Assignment,
    environment::{Environment, Value},
};
use anyhow::{Context, Result, ensure};
use bald_coff::CoffObject;
use bald_coff_types::align_of_characteristics;
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_write_plan::PeOptions;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use bald_script_env::{BaseEnv, SectionRef};
use bald_script_expr::{
    Assign,
    eval::{SymbolSection, eval_data, eval_dot, eval_in_section},
};
use bald_script_sections::{Command, SecCommand, Sections};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;
pub struct Program<'a> {
    pub assignments: Vec<Assignment<'a>>,
    pub starts: Vec<(OutputSectionId, u64)>,
    pub tables: Vec<(usize, OutputSectionId, u64, u64)>,
    pub offsets: Vec<(usize, usize, u64)>,
    /// The section offset of each of `Prepared::script_commons`.
    pub commons: Vec<Option<u64>>,
    /// ARM64 range thunks' output sections, planned offsets and new ones.
    pub thunks: Vec<((OutputSectionId, u64), u64)>,
    pub sizes: FxHashMap<OutputSectionId, (u64, u64)>,
    /// The import thunks' offset in `.text`, after all its input.
    pub import_thunks: Option<u64>,
    pub data: Vec<(OutputSectionId, u64, Vec<u8>)>,
    /// Dropped sections that are no longer empty where they are now.
    pub grown: Vec<OutputSectionId>,
}
pub fn run<'a, const STRICT: bool>(
    p: &Prepared<'_>,
    objects: &[CoffObject<'_>],
    opts: &'a PeOptions,
    (symbols, imports): (&Symbols<'_>, &ImportAddresses),
    headers: u64,
) -> Result<Program<'a>> {
    let script = opts.script_sections.as_ref().context("missing PE script")?;
    let assignments = script.commands().iter().flat_map(Command::assignments);
    let script_names: FxHashSet<_> = assignments.map(|a| a.name.as_bytes()).collect();
    let replaced: FxHashSet<&[u8]> =
        script.symbol_assignments().filter(|a| !a.provide).map(|a| a.name.as_bytes()).collect();
    let mut initial_defined = FxHashSet::default();
    for name in symbols.absolutes.keys() {
        if !script_names.contains(name) {
            initial_defined.insert(name.to_vec());
        }
    }
    for object in objects {
        for symbol in object.symbols.iter() {
            if symbol.storage_class != 2 {
                continue;
            }
            // A COMMON symbol has a value and no section. It gets no storage,
            // and so no address to read, where the script assigns its name.
            let name = object.symbol_name(&symbol);
            if symbol.section_number != 0 || symbol.value != 0 && !replaced.contains(name) {
                initial_defined.insert(name.to_vec());
            }
        }
    }
    let mut references: FxHashSet<_> = script.value_refs().into_iter().collect();
    for output in script.commands().iter().filter_map(Command::output) {
        let mut extra = Vec::new();
        for expr in output.subalign.iter().chain(output.type_expression.as_deref()) {
            expr.value_refs(&mut extra);
        }
        references.extend(extra);
    }
    let islands = islands(p);
    let alignment_of = |oi: usize, si: usize| align_of_characteristics(objects[oi].sections[si].characteristics);
    let wanted = OnceCell::new();
    let wanted = || wanted.get_or_init(|| provided_references(script, objects));
    let inputs = bald_pe_script_synthetic::statements::Inputs::new(p, objects, script);
    let mut values = FxHashMap::default();
    let limit = script.commands().len()
        + script.commands().iter().filter_map(Command::output).map(|o| o.body.len()).sum::<usize>()
        + 2;
    // Without assignments, no script-defined values can change between walks.
    // Validate immediately rather than replaying an identical strict pass.
    let mut settled = script_names.is_empty();
    let mut live = if p.script_outputs.iter().any(Option::is_some) { vec![false; p.outsecs.len()] } else { Vec::new() };
    if !live.is_empty() {
        for id in &p.order {
            live[id.index()] = true;
        }
    }
    for pass in 0..limit {
        let previous = values.clone();
        let mut defined = initial_defined.clone();
        let final_pass = pass == limit - 1;
        // A strict walk reports evaluation errors once values settle, or
        // on its last pass; earlier passes may see values still moving.
        let validate = STRICT && (settled || final_pass);
        let mut program = Program {
            assignments: Vec::new(),
            starts: Vec::new(),
            data: Vec::new(),
            offsets: Vec::new(),
            commons: vec![None; p.script_commons.len()],
            thunks: Vec::new(),
            tables: Vec::new(),
            sizes: FxHashMap::default(),
            import_thunks: None,
            grown: Vec::new(),
        };
        let mut dot = if script.default_precedes { 0 } else { opts.image.base + headers };
        let mut image_dot = opts.image.base + headers;
        let mut current = None;
        let mut synthetic_claimed = [false; 4];
        let mut cursors = FxHashMap::default();
        for command in bald_pe_script_synthetic::statements::ordered(p, script) {
            let (command_index, command) = match command {
                Ok(command) => command,
                Err(id) => {
                    let section = &p.outsecs[id.index()];
                    let address = bald_pe_script_plan::environment::align(
                        if script.default_precedes { image_dot } else { dot },
                        p.sect_align.max(section.align),
                    )?;
                    program.starts.push((id, address));
                    // Default sections advance the image cursor, not the outer statement list.
                    image_dot = address + section.size;
                    if !script.default_precedes {
                        dot = image_dot;
                        current = Some(id);
                    }
                    continue;
                }
            };
            let env = Environment {
                defined: &defined,
                dot,
                current,
                base: opts.image.base,
                headers,
                prepared: p,
                symbols,
                imports,
                values: &values,
                script,
            };
            match command {
                Command::Assign(a) if a.is_dot() => {
                    if let Ok((value, _)) = eval_dot(&a.expr, &env, None) {
                        dot = value;
                        current = None;
                    } else if validate {
                        bald_script_expr::eval(&a.expr, &env)?;
                    }
                }
                Command::Assign(a) => {
                    if let Some(value) = assign(a, &env, None, &wanted, &references, validate, &mut program)? {
                        values.insert(a.name.as_bytes().to_vec(), value);
                        defined.insert(a.name.as_bytes().to_vec());
                    }
                }
                Command::Assert(expr, message) => {
                    if validate {
                        ensure!(
                            bald_script_expr::eval(expr, &env)? != 0,
                            "PE script assertion: {}",
                            String::from_utf8_lossy(message.as_bytes())
                        );
                    }
                }
                Command::Discard(_) => {}
                Command::Output(output) => {
                    let Some(id) = p.script_outputs[command_index] else {
                        continue;
                    };
                    // A section the image drops as empty that has an address or
                    // assigns something still moves dot there, as in GNU ld.
                    let dropped = !live[id.index()];
                    if dropped && !bald_pe_script_synthetic::statements::moves_dot(output) {
                        continue;
                    }
                    let section = &p.outsecs[id.index()];
                    let mixed_import = matches!(p.idata_section, Some(bald_pe_write_prepare::IdataSection::Mixed(owner)) if owner == id);
                    let repeated = cursors.contains_key(&id);
                    let alignment = output
                        .align
                        .as_ref()
                        .map(|e| bald_script_expr::eval(e, &env))
                        .transpose()?
                        .unwrap_or(if dropped { 1 } else { section.align });
                    ensure!(alignment.is_power_of_two(), "invalid PE script alignment");
                    // `-Ttext` and `--section-start` replace the script's address.
                    let start = opts.section_starts.iter().rev().find(|start| start.0.as_bytes() == section.name);
                    let value = match (start, &output.addr) {
                        (Some(&(_, start)), _) => Some(start),
                        (None, Some(expr)) => Some(bald_script_expr::eval(expr, &env)?),
                        (None, None) => None,
                    };
                    // `layout` aligns a dropped section that is empty only then.
                    let aligned = !dropped || section.align >= p.sect_align;
                    let minimum = if aligned { p.sect_align } else { 1 };
                    let address = if repeated {
                        opts.image.base + section.rva
                    } else if let Some(value) = value {
                        bald_pe_script_plan::environment::align(value, minimum.max(alignment))?
                    } else {
                        bald_pe_script_plan::environment::align(
                            if script.default_precedes { dot.max(image_dot) } else { dot },
                            minimum.max(alignment),
                        )?
                    };
                    if !repeated {
                        program.starts.push((id, address));
                    }
                    let start = opts.image.base + section.rva;
                    let mut cursor = cursors.get(&id).copied().unwrap_or(0);
                    let mut fill = output.fill.as_ref().map_or_else(
                        || {
                            if section.chars & 0x20 != 0 {
                                if opts.image.machine == 0xaa64 { vec![0x1f, 0x20, 0x03, 0xd5] } else { vec![0x90] }
                            } else {
                                vec![0]
                            }
                        },
                        |f| f.bytes.clone(),
                    );
                    for (item, body) in output.body.iter().enumerate() {
                        let env = Environment {
                            defined: &defined,
                            dot: start + cursor,
                            current: Some(id),
                            base: opts.image.base,
                            headers,
                            prepared: p,
                            symbols,
                            imports,
                            values: &values,
                            script,
                        };
                        let context = SectionRef::Output(id.index() as u32);
                        match body {
                            SecCommand::Assign(a) if a.is_dot() => match eval_dot(&a.expr, &env, Some(&context)) {
                                Ok((next, _)) => {
                                    let next =
                                        next.checked_sub(start).context("PE script dot is before section start")?;
                                    ensure!(next >= cursor, "PE script dot exceeds planned section storage");
                                    if STRICT {
                                        padding(&mut program, id, cursor, next, &fill);
                                    }
                                    cursor = next;
                                }
                                Err(error) if validate => {
                                    return Err(error.into());
                                }
                                Err(_) => {}
                            },
                            SecCommand::Assign(a) => {
                                if let Some(value) =
                                    assign(a, &env, Some(&context), &wanted, &references, validate, &mut program)?
                                {
                                    values.insert(a.name.as_bytes().to_vec(), value);
                                    defined.insert(a.name.as_bytes().to_vec());
                                }
                            }
                            SecCommand::Fill(pattern) => fill = pattern.bytes.clone(),
                            SecCommand::Data(data) => {
                                match eval_data(&data.expr, &env) {
                                    Ok(value) => program.data.push((
                                        id,
                                        cursor,
                                        value.to_le_bytes()[..usize::from(data.size)].to_vec(),
                                    )),
                                    Err(error) if validate => {
                                        return Err(error.into());
                                    }
                                    Err(_) => {}
                                }
                                cursor += u64::from(data.size);
                            }
                            SecCommand::Input(spec) => {
                                let mut end = cursor;
                                let subalign =
                                    output.subalign.as_ref().map(|e| bald_script_expr::eval(e, &env)).transpose()?;
                                let mut packed = Vec::new();
                                for &(_, oi, si, size) in inputs.of(Ok((command_index, item))) {
                                    let alignment = subalign.unwrap_or_else(|| alignment_of(oi, si));
                                    // Import planning has inserted the implied descriptors and
                                    // IAT beside native .idata$N members. Their merged offsets
                                    // already include those gaps; compacting them drops imports.
                                    let next = if mixed_import {
                                        p.placements[oi][si].off
                                    } else {
                                        bald_pe_script_plan::environment::align(start + end, alignment)? - start
                                    };
                                    program.offsets.push((oi, si, next));
                                    packed.push((next, next + size));
                                    end = next + size;
                                    // The branch-extension island follows its section.
                                    if let Some(slots) = islands.get(&(oi, si)) {
                                        let at = bald_pe_script_plan::environment::align(start + end, 4)? - start;
                                        end = at;
                                        for &slot in slots {
                                            program.thunks.push(((id, slot), end));
                                            end += bald_pe_range_thunks::THUNK_SIZE;
                                        }
                                        packed.push((at, end));
                                    }
                                }
                                let mut ranges = packed;
                                if mixed_import {
                                    if spec.matches("<linker>".into(), b".idata$2", 0) {
                                        ranges.extend(p.idata_plan.descriptor_ranges());
                                    }
                                    if spec.matches("<linker>".into(), b".idata$5", 0) {
                                        ranges
                                            .push((p.idata_plan.iat_off, p.idata_plan.iat_off + p.idata_plan.iat_size));
                                    }
                                }
                                let tables = [
                                    p.runtime_pseudo_reloc.map(|t| (b".rdata_runtime_pseudo_reloc".as_slice(), t)),
                                    p.edata_idx
                                        .zip(p.edata_plan.as_ref())
                                        .map(|(id, plan)| (b".edata".as_slice(), (id, p.edata_offset, plan.size))),
                                    p.script_reloc.map(|t| (b".reloc".as_slice(), t)),
                                    bald_pe_script_synthetic::debug_table(p, opts)
                                        .map(|(name, id, off, size)| (name, (id, off, size))),
                                ];
                                for (ti, table) in tables.into_iter().enumerate() {
                                    if let Some((name, (owner, off, size))) = table
                                        && owner == id
                                        && !synthetic_claimed[ti]
                                        && spec.matches("<linker>".into(), name, 0)
                                    {
                                        synthetic_claimed[ti] = true;
                                        let next = bald_pe_script_plan::environment::align(start + end, 4)? - start;
                                        program.tables.push((ti, id, next, size));
                                        ranges.push((next, next + size));
                                        end = next + size;
                                        let _ = off;
                                    }
                                }
                                if spec.common {
                                    for (common, place) in p.script_commons.iter().zip(&mut program.commons) {
                                        let object = &objects[common.object];
                                        if place.is_none()
                                            && common.section(p.common_out) == Some(id)
                                            && spec.matches_common_file(object.origin.source(&object.name))
                                        {
                                            let align = subalign.unwrap_or(common.align);
                                            let next =
                                                bald_pe_script_plan::environment::align(start + end, align)? - start;
                                            *place = Some(next);
                                            end = next + common.size;
                                            ranges.push((next, end));
                                        }
                                    }
                                }
                                ranges.sort_unstable();
                                end = cursor;
                                for (off, finish) in ranges {
                                    if STRICT && off > end {
                                        padding(&mut program, id, end, off, &fill);
                                    }
                                    end = end.max(finish);
                                }
                                cursor = end;
                            }
                        }
                    }
                    let mut size = cursor;
                    if mixed_import {
                        // Lookup tables and strings occupy the merged tail after native input.
                        size = size.max(p.idata_plan.size);
                    }
                    let last = !p.script_outputs[command_index + 1..].contains(&Some(id));
                    // Inputs that no statement names follow what the script places.
                    let rest = if last { inputs.of(Err(id)) } else { &[] };
                    for &(off, oi, si, length) in rest {
                        let align = alignment_of(oi, si);
                        let slots = islands.get(&(oi, si)).map(Vec::as_slice).unwrap_or_default();
                        // Merged import tables already lie among these inputs.
                        if mixed_import {
                            size = size.max(off + length);
                            if let Some(slot) = slots.last() {
                                size = size.max(slot + bald_pe_range_thunks::THUNK_SIZE);
                            }
                            continue;
                        }
                        let next = bald_pe_script_plan::environment::align(start + size, align)? - start;
                        program.offsets.push((oi, si, next));
                        size = next + length;
                        if !slots.is_empty() {
                            size = bald_pe_script_plan::environment::align(start + size, 4)? - start;
                        }
                        for &slot in slots {
                            program.thunks.push(((id, slot), size));
                            size += bald_pe_range_thunks::THUNK_SIZE;
                        }
                    }
                    if last {
                        for (common, place) in p.script_commons.iter().zip(&mut program.commons) {
                            if place.is_none() && common.section(p.common_out) == Some(id) {
                                let next = bald_pe_script_plan::environment::align(start + size, common.align)? - start;
                                *place = Some(next);
                                size = next + common.size;
                            }
                        }
                    }
                    let last_thunk = p.thunk_syms.len().checked_sub(1).filter(|_| p.text_idx == Some(id));
                    if let Some(last) = last_thunk.and_then(|last| p.thunk_offset(last)) {
                        let base = bald_pe_script_plan::environment::align(start + size, 16)? - start;
                        program.import_thunks = Some(base);
                        size = base + last + p.thunk_size;
                    }
                    if dropped {
                        if size != 0 {
                            ensure!(
                                !aligned,
                                "PE script section {} is empty only until symbols move",
                                String::from_utf8_lossy(&section.name)
                            );
                            program.grown.push(id);
                        }
                    } else {
                        program.sizes.insert(id, (size, alignment));
                    }
                    cursors.insert(id, cursor);
                    dot = if repeated { dot.max(address + size) } else { address + size };
                    current = Some(id);
                }
            }
        }
        if values == previous {
            if STRICT && !settled {
                settled = true;
                continue;
            }
            return Ok(program);
        }
        if final_pass {
            anyhow::bail!("PE script assignments do not converge")
        }
    }
    unreachable!("finite PE script evaluation")
}
/// The names a `PROVIDE` of the script defines and an object leaves undefined.
fn provided_references<'s>(script: &'s Sections, objects: &[CoffObject<'_>]) -> FxHashSet<&'s [u8]> {
    let assignments = script.commands().iter().flat_map(Command::assignments);
    let provided: FxHashSet<_> = assignments.filter(|a| a.provide).map(|a| a.name.as_bytes()).collect();
    let undefined = objects.iter().flat_map(|object| {
        let symbols = object.symbols.iter().filter(|symbol| symbol.section_number == 0);
        symbols.map(|symbol| object.symbol_name(&symbol))
    });
    undefined.filter_map(|name| provided.get(name).copied()).collect()
}
/// Each input section's ARM64 range thunks, by their offsets in its output.
fn islands(p: &Prepared<'_>) -> FxHashMap<(usize, usize), Vec<u64>> {
    let mut islands = FxHashMap::<_, Vec<u64>>::default();
    for (site, thunk) in p.arm64_range_thunks.iter().filter(|(_, thunk)| thunk.writes()) {
        let input = site.input();
        islands.entry((input.object().index(), input.section().index())).or_default().push(thunk.off);
    }
    islands.values_mut().for_each(|slots| slots.sort_unstable());
    islands
}
fn assign<'a, 'w>(
    a: &'a Assign,
    env: &Environment<'_, '_>,
    section: Option<&SectionRef>,
    wanted: &dyn Fn() -> &'w FxHashSet<&'w [u8]>,
    references: &FxHashSet<&[u8]>,
    strict: bool,
    program: &mut Program<'a>,
) -> Result<Option<Value>> {
    if a.provide
        && (env.symbol(a.name.as_bytes()).is_some() && !env.values.contains_key(a.name.as_bytes())
            || !(references.contains(a.name.as_bytes()) || wanted().contains(a.name.as_bytes())))
    {
        return Ok(None);
    }
    let (value, kind) = match eval_in_section(&a.expr, env, section) {
        Ok(result) => result,
        Err(error) if strict => return Err(error.into()),
        Err(_) => return Ok(None),
    };
    let out = match kind {
        SymbolSection::Absolute => None,
        SymbolSection::Dot => env.current.or_else(|| {
            // A top-level dot assignment can precede the first output or
            // move into the gap before another. Retain its section provenance
            // so PE address fields receive base relocations.
            env.prepared
                .order
                .iter()
                .copied()
                .find(|id| {
                    let section = &env.prepared.outsecs[id.index()];
                    let start = env.base + section.rva;
                    value >= start && value < start + section.size
                })
                .or_else(|| {
                    env.prepared
                        .order
                        .iter()
                        .copied()
                        .find(|id| env.base + env.prepared.outsecs[id.index()].rva >= value)
                })
        }),
        SymbolSection::DotIn(SectionRef::Output(id))
        | SymbolSection::BodyDot(SectionRef::Output(id))
        | SymbolSection::Section(SectionRef::Output(id))
        | SymbolSection::Input(SectionRef::Output(id)) => Some(OutputSectionId::from_usize_unchecked(id as usize)),
        SymbolSection::DotIn(SectionRef::Name(name))
        | SymbolSection::BodyDot(SectionRef::Name(name))
        | SymbolSection::Section(SectionRef::Name(name))
        | SymbolSection::Input(SectionRef::Name(name)) => env.prepared.out_index.get(name.as_bytes()).copied(),
        SymbolSection::DotIn(_) | SymbolSection::Section(_) | SymbolSection::BodyDot(_) | SymbolSection::Input(_) => {
            None
        }
    };
    let placed = out.and_then(|out| in_image(env, out, value));
    program.assignments.push(Assignment { name: a.name.as_bytes(), value, out: placed, provide: a.provide });
    Ok(Some(Value { value, out }))
}
/// `out`, or if the image drops it as empty, the section before `value`, else
/// the first one after it.
fn in_image(env: &Environment<'_, '_>, out: OutputSectionId, value: u64) -> Option<OutputSectionId> {
    let order = &env.prepared.order;
    if order.contains(&out) {
        return Some(out);
    }
    let start = |id: &&OutputSectionId| env.base + env.prepared.outsecs[id.index()].rva;
    let before = order.iter().filter(|id| start(id) <= value).max_by_key(start);
    before.or_else(|| order.iter().min_by_key(start)).copied()
}
fn padding(program: &mut Program<'_>, out: OutputSectionId, start: u64, end: u64, fill: &[u8]) {
    if end > start && !fill.is_empty() {
        program.data.push((out, start, (0..end - start).map(|i| fill[i as usize % fill.len()]).collect()));
    }
}
