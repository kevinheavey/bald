#![forbid(clippy::pub_use)]
pub mod statements;
use anyhow::Result;
use bald_coff::CoffObject;
use bald_pe_write_plan::{DebugPlan, OutSec, PeOptions};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use bald_script_sections::{Command, SecCommand};
use bald_symbol_pattern::Pattern;
use rustc_hash::FxHashMap;
use std::cell::OnceCell;
pub fn debug_table(p: &Prepared<'_>, opts: &PeOptions) -> Option<(&'static [u8], OutputSectionId, u64, u64)> {
    let plan = p.debug_plan.as_ref()?;
    let name = if opts.separate_debug_directory {
        b".cvinfo".as_slice()
    } else if opts.gnu_debug_directory {
        b".buildid".as_slice()
    } else {
        b".rdata".as_slice()
    };
    let end = plan.cet_off.map_or(plan.record_off + u64::from(plan.record_size), |off| off + 4);
    Some((name, plan.out, plan.directory_off, end - plan.directory_off))
}
pub fn move_debug(plan: &mut Option<DebugPlan>, out: OutputSectionId, offset: u64) {
    if let Some(plan) = plan {
        plan.record_off = offset + (plan.record_off - plan.directory_off);
        plan.cet_off = plan.cet_off.map(|old| offset + (old - plan.directory_off));
        plan.directory_off = offset;
        plan.out = out;
    }
}
pub fn reserve_reloc(p: &mut Prepared<'_>, size: u64) {
    let id = OutputSectionId::from_usize_unchecked(p.outsecs.len());
    p.outsecs.push(OutSec::unplaced(b".reloc", 0x42000040, 4, size, true));
    p.order.push(id);
    p.script_reloc = Some((id, 0, size));
}
/// An output's input sections that nothing has claimed yet, as (offset,
/// object, section), ordered by offset and then input order.
struct Members<'a> {
    names: Vec<&'a [u8]>,
    inputs: Vec<(u64, usize, usize)>,
    /// Whether so many patterns look for a name that an index pays.
    many: bool,
    by_name: OnceCell<FxHashMap<&'a [u8], Vec<usize>>>,
}
impl<'a> Members<'a> {
    fn new(
        p: &Prepared<'_>,
        objects: &'a [CoffObject<'_>],
        claimed: &[Vec<bool>],
        id: OutputSectionId,
        body: &[SecCommand],
    ) -> Self {
        let patterns = |item: &SecCommand| if let SecCommand::Input(spec) = item { spec.sections().len() } else { 0 };
        let mut inputs = Vec::new();
        for (oi, claimed) in claimed.iter().enumerate() {
            for (si, pl) in p.placements[oi].kept() {
                if pl.out == id && !claimed[si] {
                    inputs.push((pl.off, oi, si));
                }
            }
        }
        inputs.sort_by_key(|input| input.0);
        let names = inputs.iter().map(|&(_, oi, si)| objects[oi].section_name_at(si)).collect();
        Self { names, inputs, many: body.iter().map(patterns).sum::<usize>() > 16, by_name: OnceCell::new() }
    }
    /// The members whose names `pattern` matches, in order.
    fn named(&self, pattern: &Pattern) -> Vec<(u64, usize, usize)> {
        if self.many
            && let Some(name) = pattern.exact_name()
        {
            let by_name = self.by_name.get_or_init(|| {
                let mut by_name = FxHashMap::<_, Vec<_>>::default();
                for (at, &name) in self.names.iter().enumerate() {
                    by_name.entry(name).or_default().push(at);
                }
                by_name
            });
            return by_name.get(name).into_iter().flatten().map(|&at| self.inputs[at]).collect();
        }
        let matched = self.names.iter().zip(&self.inputs).filter(|(name, _)| pattern.matches(name));
        matched.map(|(_, &input)| input).collect()
    }
}
pub fn place(p: &mut Prepared<'_>, objects: &[CoffObject<'_>], opts: &PeOptions) -> Result<()> {
    let Some(script) = &opts.script_sections else {
        return Ok(());
    };
    let mut tables = Vec::new();
    if let Some((id, off, size)) = p.runtime_pseudo_reloc {
        tables.push((b".rdata_runtime_pseudo_reloc".as_slice(), id, off, size, 0));
    }
    if let (Some(id), Some(plan)) = (p.edata_idx, &p.edata_plan) {
        tables.push((b".edata".as_slice(), id, 0, plan.size, 1));
    }
    if let Some((id, off, size)) = p.script_reloc {
        tables.push((b".reloc".as_slice(), id, off, size, 2));
    }
    if let Some((name, id, off, size)) = debug_table(p, opts) {
        tables.push((name, id, off, size, 3));
    }
    let mut matched = vec![false; tables.len()];
    // Remove only contributions actually claimed by a script. Orphan tables
    // retain their built-in placement.
    for (ti, &(name, id, _, size, _)) in tables.iter().enumerate() {
        matched[ti] = script.commands().iter().zip(&p.script_outputs).any(|(command, id)| {
            // `ONLY_IF_RO` and `ONLY_IF_RW` skip an output and what it names.
            let Some(o) = command.output().filter(|_| id.is_some()) else { return false };
            o.body.iter().any(|b| matches!(b, SecCommand::Input(spec) if spec.matches("<linker>".into(), name, 0)))
        });
        if matched[ti] {
            p.outsecs[id.index()].size -= size;
            if p.outsecs[id.index()].size == 0 {
                p.order.retain(|&i| i != id);
            }
        }
    }
    let mut claimed: Vec<Vec<bool>> = objects.iter().map(|o| vec![false; o.sections.len()]).collect();
    let mut values = FxHashMap::default();
    values.insert(b"__section_alignment__".as_slice(), p.sect_align);
    values.insert(b"__image_base__".as_slice(), opts.image.base);
    let ids = p.script_outputs.iter().copied();
    for (command, id) in script.commands().iter().zip(ids) {
        let Command::Output(output) = command else {
            if let Command::Assign(a) = command
                && let Ok(v) =
                    bald_script_expr::eval(&a.expr, &bald_pe_script_plan::environment::Environment::new(0, &values))
            {
                values.insert(a.name.as_bytes(), v);
            }
            continue;
        };
        if !output.body.iter().any(|b| {
            matches!(b, SecCommand::Input(spec) if
            tables.iter().enumerate().any(|(ti,(name,..))| matched[ti] && spec.matches("<linker>".into(), name, 0)))
        }) {
            continue;
        }
        let Some(id) = id else { continue };
        let members = Members::new(p, objects, &claimed, id, &output.body);
        let mut old_values = values.clone();
        let old_size = p.outsecs[id.index()].size;
        let mut old_cursor = 0;
        let mut cursor = 0;
        let mut writable_input = false;
        for body in &output.body {
            match body {
                SecCommand::Input(spec) => {
                    for pattern in spec.sections() {
                        let mut inputs = members.named(pattern);
                        inputs.retain(|&(_, oi, si)| {
                            let object = &objects[oi];
                            !claimed[oi][si]
                                && spec.matches(object.origin.source(&object.name), object.section_name_at(si), 0)
                        });
                        for (off, oi, si) in inputs {
                            let h = &objects[oi].sections[si];
                            writable_input |= h.characteristics & 0x80000000 != 0;
                            if writable_input {
                                p.outsecs[id.index()].chars |= 0x80000000;
                            }
                            old_cursor = old_cursor.max(off + u64::from(h.size_of_raw_data.max(h.virtual_size)));
                            claimed[oi][si] = true;
                            let align = output
                                .subalign
                                .as_ref()
                                .map(|e| {
                                    bald_script_expr::eval(
                                        e,
                                        &bald_pe_script_plan::environment::Environment::new(cursor, &values),
                                    )
                                })
                                .transpose()
                                .unwrap_or(None)
                                .unwrap_or_else(|| bald_coff_types::align_of_characteristics(h.characteristics));
                            cursor = bald_pe_script_plan::environment::align(cursor, align)?;
                            p.placements[oi][si].off = cursor;
                            cursor += u64::from(h.size_of_raw_data.max(h.virtual_size));
                        }
                        for (ti, &(name, source, _, size, kind)) in tables.iter().enumerate() {
                            if !matched[ti] || !pattern.matches(name) || !spec.matches("<linker>".into(), name, 0) {
                                continue;
                            }
                            matched[ti] = false;
                            cursor = bald_pe_script_plan::environment::align(cursor, 4)?;
                            let out = &mut p.outsecs[id.index()];
                            if !writable_input {
                                out.chars &= !0x80000000;
                            }
                            out.chars = (out.chars | p_chars(kind)) & !0x80;
                            out.has_raw = true;
                            out.align = out.align.max(4);
                            if !p.order.contains(&id) {
                                p.order.push(id);
                            }
                            match kind {
                                0 => p.runtime_pseudo_reloc = Some((id, cursor, size)),
                                1 => {
                                    p.edata_idx = Some(id);
                                    p.edata_offset = cursor;
                                }
                                2 => p.script_reloc = Some((id, cursor, size)),
                                _ => move_debug(&mut p.debug_plan, id, cursor),
                            }
                            // Remove the original private output after moving its contribution.
                            if source != id && p.outsecs[source.index()].size == 0 {
                                p.order.retain(|&i| i != source);
                            }
                            cursor += size;
                        }
                    }
                }
                SecCommand::Data(data) => {
                    cursor += u64::from(data.size);
                    old_cursor += u64::from(data.size);
                }
                SecCommand::Assign(a) => {
                    let env = bald_pe_script_plan::environment::Environment::new(cursor, &values);
                    if a.is_dot() {
                        // Match the preliminary storage placeholder.
                        cursor += 1;
                        old_cursor += 1;
                    } else {
                        if let Ok(v) = bald_script_expr::eval(
                            &a.expr,
                            &bald_pe_script_plan::environment::Environment::new(old_cursor, &old_values),
                        ) {
                            old_values.insert(a.name.as_bytes(), v);
                        }
                        if let Ok(v) = bald_script_expr::eval(&a.expr, &env) {
                            values.insert(a.name.as_bytes(), v);
                        }
                    }
                }
                SecCommand::Fill(_) => {}
            }
        }
        let shift = |off: u64| -> Result<u64> {
            cursor
                .checked_add(
                    off.checked_sub(old_cursor)
                        .ok_or_else(|| anyhow::anyhow!("PE synthetic tail overlaps script body"))?,
                )
                .ok_or_else(|| anyhow::anyhow!("PE synthetic tail overflows"))
        };
        for (oi, o) in objects.iter().enumerate() {
            let mut shifted = Ok(());
            p.placements[oi].for_each_kept(|si, pl| {
                if shifted.is_ok() && !claimed[oi][si] && pl.out == id {
                    shifted = shift(pl.off).map(|off| pl.off = off);
                    p.outsecs[id.index()].chars |= o.sections[si].characteristics & 0x80000000;
                }
            });
            shifted?;
        }
        if p.symbols.common_out == Some(id) {
            p.outsecs[id.index()].chars |= 0x80000000;
            for off in p.symbols.common_place.values_mut() {
                *off = shift(*off)?;
            }
            for (off, _) in &mut p.symbols.common_spans {
                *off = shift(*off)?;
            }
        }
        for (out, off) in p.symbols.script_commons.iter_mut().filter_map(|common| common.elsewhere.as_mut()) {
            if *out == id {
                p.outsecs[id.index()].chars |= 0x80000000;
                *off = shift(*off)?;
            }
        }
        cursor = shift(old_size)?;
        p.outsecs[id.index()].size = cursor;
        if output.readonly {
            p.outsecs[id.index()].chars &= !0x80000000;
        }
    }
    Ok(())
}
fn p_chars(kind: usize) -> u32 {
    if kind == 2 { 0x42000040 } else { 0x40000040 }
}
pub fn reloc_needed(opts: &PeOptions) -> bool {
    !opts.image.fixed
        && opts.script_sections.as_ref().is_some_and(|script| {
            script.commands().iter().filter_map(Command::output).any(|o| {
                o.body.iter().any(|b| {
                    matches!(b, SecCommand::Input(spec)
                if spec.matches("<linker>".into(), b".reloc", 0))
                })
            })
        })
}
