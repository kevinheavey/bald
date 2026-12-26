//! Reframe retained Wasm sections and emitted relocations without resolving
//! symbols or relocating unchanged bodies again.
mod room;
pub mod tail;
mod targets;
use anyhow::{Context as _, Result, ensure};
use bald_wasm_binary::binary::{Reader, name, section};
use bald_wasm_object::object::Reloc;
use bald_wasm_options::Options;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(transparent)]
pub struct OldOffset(pub u64);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(transparent)]
pub struct NewOffset(pub u64);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(transparent)]
pub struct OldBody(pub u64);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(transparent)]
pub struct OldField(pub u64);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(transparent)]
pub struct CodeOffset(pub u64);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(transparent)]
pub struct BodyOffset(pub u64);

pub struct Body {
    pub offset: CodeOffset,
    pub size: u64,
    pub old_span: u64,
}
pub struct Field {
    pub body: OldBody,
    pub offset: BodyOffset,
}
pub type Bodies = BTreeMap<OldBody, Body>;
pub type Fields = BTreeMap<OldField, Field>;
pub struct Span<T> {
    pub start: T,
    pub payload: T,
    pub end: T,
}
pub struct Section {
    pub old: Span<OldOffset>,
    pub new: Span<NewOffset>,
    pub code: bool,
}
pub struct Layout {
    /// Disjoint old ranges in source-image order, as emitted by `rebuild`.
    pub sections: Vec<Section>,
    pub bodies: Bodies,
    pub fields: Fields,
    pub code_base: u64,
}
impl Layout {
    pub fn offset(&self, at: OldOffset) -> Option<NewOffset> {
        let (first, rest) = self.sections.split_first()?;
        let section = if at < first.old.end {
            (first.old.start <= at).then_some(first)?
        } else if self.sections.len() <= 32 || at < self.sections[15].old.end {
            // Short layouts and early sections are cheaper to scan directly.
            rest.iter().find(|s| s.old.start <= at && at < s.old.end)?
        } else {
            large_section(rest, at)?
        };
        if at == section.old.start {
            return Some(section.new.start);
        }
        if !section.code {
            return section.new.payload.0.checked_add(at.0.checked_sub(section.old.payload.0)?).map(NewOffset);
        }
        if let Some(field) = self.field(OldField(at.0)) {
            let body = self.body(field.body)?;
            return self.code_base.checked_add(body.offset.0)?.checked_add(field.offset.0).map(NewOffset);
        }
        let (&start, body) = self.preceding(OldBody(at.0))?;
        let delta = at.0 - start.0;
        (delta < body.old_span).then(|| NewOffset(self.code_base + body.offset.0 + delta))
    }

    /// Reposition function references in target order, looking up each
    /// target body once. A partial link keeps its delta without a field.
    pub fn patch_offsets(
        &self,
        output: &mut [u8],
        references: &mut [bald_wasm_incr_state::offsets::Reference],
    ) -> Result<()> {
        let mut previous = None;
        let mut encoded = Vec::new();
        let mut cached = None;
        for reference in references {
            let old = reference.body;
            let body = match previous {
                Some((target, new)) if target == old => new,
                _ => {
                    let new = self.offset(OldOffset(old)).context("function offset target is outside CODE")?.0;
                    previous = Some((old, new));
                    new
                }
            };
            // Nearby DWARF entries often encode the same value. Reuse
            // it only with the same mapped addend and relocation width.
            let [_, _, _, delta, width] = reference.words();
            if let Some(field) = reference.patch_field() {
                let at =
                    self.offset(OldOffset(*field.at)).context("function offset field is outside retained sections")?.0;
                let key = (body, delta, width);
                if cached != Some(key) {
                    encoded = field.value(body, self.code_base)?;
                    cached = Some(key);
                }
                let index = usize::try_from(at).context("function offset place overflow")?;
                output
                    .get_mut(index..)
                    .and_then(|b| b.get_mut(..encoded.len()))
                    .context("function offset field exceeds output")?
                    .copy_from_slice(&encoded);
                *field.at = at;
            }
            reference.body = body;
        }
        Ok(())
    }

    #[inline(always)]
    fn field(&self, at: OldField) -> Option<&Field> {
        self.fields.get(&at)
    }

    #[inline(always)]
    fn body(&self, at: OldBody) -> Option<&Body> {
        self.bodies.get(&at)
    }

    #[inline(always)]
    fn preceding(&self, at: OldBody) -> Option<(&OldBody, &Body)> {
        self.bodies.range(..=at).next_back()
    }
}
// Keep binary-search state out of the common short layout's register allocation.
#[inline(never)]
fn large_section(sections: &[Section], at: OldOffset) -> Option<&Section> {
    let index = sections.partition_point(|s| s.old.end <= at);
    sections.get(index).filter(|s| s.old.start <= at)
}

struct Input<'a> {
    id: u8,
    label: Option<String>,
    bytes: &'a [u8],
    start: usize,
    payload: usize,
    end: usize,
}
fn inputs(image: &[u8]) -> Result<Vec<Input<'_>>> {
    let mut r = Reader::new(image);
    ensure!(r.take(8)? == b"\0asm\x01\0\0\0", "invalid Wasm header");
    let mut result = Vec::new();
    while !r.done() {
        let start = r.pos;
        let id = r.byte()?;
        let bytes = r.blob()?;
        let payload = r.pos - bytes.len();
        let label = if id == 0 { Some(Reader::new(bytes).name()?) } else { None };
        result.push(Input { id, label, bytes, start, payload, end: r.pos });
    }
    Ok(result)
}
fn read_reloc(r: &mut Reader<'_>) -> Result<Reloc> {
    let kind = r.byte()?;
    let offset = r.u32()? as usize;
    let index = r.u32()?;
    let addend = match kind {
        3..=5 | 8 | 9 | 11 | 21 | 23 => i64::from(r.i32()?),
        14..=17 | 22 | 25 | 27 => r.i64()?,
        _ => 0,
    };
    Ok(Reloc { kind, offset, index, addend })
}

/// As [`rebuild`], reusing the old image buffer if CODE still fits in its
/// reserved span and there are no emitted relocation tables.
pub fn rebuild_owned(
    mut image: Vec<u8>,
    code: &[u8],
    bodies: Bodies,
    fields: Fields,
    opts: &Options,
    offsets: &[bald_wasm_incr_state::offsets::Reference],
) -> Result<(Vec<u8>, Layout)> {
    if opts.reserves_room()
        && let Some((code_base, sections)) = room::replace(&mut image, code)?
    {
        return Ok((image, Layout { sections, bodies, fields, code_base }));
    }
    rebuild(&image, code, bodies, fields, opts, offsets)
}

/// `code` is the new CODE payload. `bodies` and `fields` describe proven
/// placements inside it, relative to that payload; every other section is
/// retained, apart from its relocation table and function-offset fields.
pub fn rebuild(
    image: &[u8],
    code: &[u8],
    bodies: Bodies,
    fields: Fields,
    opts: &Options,
    offsets: &[bald_wasm_incr_state::offsets::Reference],
) -> Result<(Vec<u8>, Layout)> {
    let input = inputs(image)?;
    let code_index = input.iter().position(|s| s.id == 10).context("missing CODE")?;
    let old_base = input[code_index].payload as u64;
    let mut layout = Layout { sections: Vec::new(), bodies, fields, code_base: 0 };
    // CODE remains at its old section position, so its payload base is known
    // before following relocation tables are rebuilt.
    // An `--incremental` image pads CODE's size and has room after it
    // (`bald_wasm_room`), which takes up what CODE grows or gives back.
    let padded = input[code_index].payload - input[code_index].start == 6;
    let mut header = vec![10];
    match padded {
        true => header.extend(bald_wasm_room::padded(code.len().try_into()?)),
        false => bald_wasm_binary::binary::uint(&mut header, code.len().try_into()?),
    }
    layout.code_base = input[code_index].start as u64 + header.len() as u64;
    // Only CODE needs a placement for relocation-table offset translation.
    layout.sections.push(Section {
        old: Span {
            start: OldOffset(input[code_index].start as u64),
            payload: OldOffset(old_base),
            end: OldOffset(input[code_index].end as u64),
        },
        new: Span {
            start: NewOffset(input[code_index].start as u64),
            payload: NewOffset(layout.code_base),
            end: NewOffset(layout.code_base + code.len() as u64),
        },
        code: true,
    });
    let mut tables = BTreeMap::new();
    let mut addends = BTreeMap::new();
    if opts.emit_relocs || opts.relocatable() {
        for r in offsets {
            ensure!(
                addends.insert((r.body, r.previous_delta), r.delta).is_none_or(|old| old == r.delta),
                "ambiguous function offset addend"
            );
        }
    }
    let retained_functions = if !offsets.is_empty() && (opts.emit_relocs || opts.relocatable()) {
        Some(targets::functions(image, opts.memory64.unwrap_or(false))?)
    } else {
        None
    };
    let mut function_fields = Vec::new();
    for (index, s) in input.iter().enumerate() {
        if !s.label.as_ref().is_some_and(|n| n.starts_with("reloc.")) {
            continue;
        }
        let mut r = Reader::new(s.bytes);
        let label = r.name()?;
        let target = r.u32()?;
        let target_section = input.get(target as usize).context("invalid relocation target section")?;
        let target_base = if target_section.id == 0 {
            let mut custom = Reader::new(target_section.bytes);
            custom.name_ref()?;
            target_section.payload + custom.pos
        } else {
            target_section.payload
        };
        let mut relocs = Vec::new();
        for _ in 0..r.u32()? {
            let mut rel = read_reloc(&mut r)?;
            let original = target_base as u64 + rel.offset as u64;
            if target as usize == code_index {
                rel.offset = layout
                    .offset(OldOffset(original))
                    .context("relocation outside a retained body")?
                    .0
                    .checked_sub(layout.code_base)
                    .context("invalid CODE relocation")?
                    .try_into()?;
            }
            let old_addend = rel.addend;
            if matches!(rel.kind, 8 | 22)
                && let Some(functions) = &retained_functions
                && let Some(body) = *functions.get(rel.index()).context("invalid partial function offset symbol")?
            {
                rel.addend = *addends.get(&(body, rel.addend)).context("unrecorded function offset binding")?;
            }
            if matches!(rel.kind, 8 | 22) {
                function_fields.push((original, rel.clone(), old_addend));
            }
            relocs.push(rel);
        }
        r.finish()?;
        // A resized body's fields can change order; emit the writer's order.
        relocs.sort_by_key(|r| r.offset);
        let mut payload = Vec::new();
        name(&mut payload, &label);
        payload.extend(bald_wasm_reloc_sections::payload(target, &relocs)?);
        tables.insert(index, payload);
    }
    layout.sections.clear();
    // Rebuilding a large module usually keeps its overall size. Leave
    // space for the new CODE even when it has no room section.
    let growth = (header.len() + code.len()).saturating_sub(input[code_index].end - input[code_index].start);
    let mut output = Vec::with_capacity(image.len() + growth);
    output.extend_from_slice(&image[..8]);
    let mut code_len = 0;
    for (index, s) in input.iter().enumerate() {
        let start = output.len();
        let room = padded && index == code_index + 1 && s.label.as_deref() == Some(bald_wasm_room::NAME);
        let payload = if s.id == 10 {
            output.extend_from_slice(&header);
            output.extend_from_slice(code);
            code_len = output.len() - start;
            output.len() - code.len()
        } else if room {
            let zeros = bald_wasm_room::code_room(code_len);
            output.push(0);
            output.extend(bald_wasm_room::padded((1 + bald_wasm_room::NAME.len() + zeros).try_into()?));
            output.push(bald_wasm_room::NAME.len() as u8);
            output.extend(bald_wasm_room::NAME.as_bytes());
            output.resize(output.len() + zeros, 0);
            start + 6
        } else if let Some(table) = tables.get(&index) {
            section(&mut output, s.id, table);
            output.len() - table.len()
        } else {
            // Unchanged, header and all.
            output.extend_from_slice(&image[s.start..s.end]);
            start + (s.payload - s.start)
        };
        layout.sections.push(Section {
            old: Span {
                start: OldOffset(s.start as u64),
                payload: OldOffset(s.payload as u64),
                end: OldOffset(s.end as u64),
            },
            new: Span {
                start: NewOffset(start as u64),
                payload: NewOffset(payload as u64),
                end: NewOffset(output.len() as u64),
            },
            code: s.id == 10,
        });
    }
    if !function_fields.is_empty() {
        let functions = match retained_functions {
            Some(functions) => functions,
            None => targets::functions(image, opts.memory64.unwrap_or(false))?,
        };
        for (old_at, rel, old_addend) in function_fields {
            let Some(old_body) = *functions.get(rel.index()).context("invalid retained function-offset symbol")? else {
                continue;
            };
            let new_body = layout.offset(OldOffset(old_body)).context("function outside CODE")?;
            let value = i128::from(new_body.0 - layout.code_base) + i128::from(rel.addend);
            let old_value = i128::from(old_body - old_base) + i128::from(old_addend);
            let width = rel.width();
            let old = image.get(old_at as usize..old_at as usize + width).context("invalid function offset field")?;
            let recorded = if width == 4 {
                u32::from_le_bytes(old.try_into()?) as u64
            } else {
                u64::from_le_bytes(old.try_into()?)
            };
            ensure!(u64::try_from(old_value)? == recorded, "function offset field disagrees with its relocation");
            let at: usize = layout
                .offset(OldOffset(old_at))
                .context("relocation place is outside retained sections")?
                .0
                .try_into()?;
            rel.write_value(output.get_mut(at..at + width).context("relocation exceeds output")?, value.try_into()?)?;
        }
    }
    Ok((output, layout))
}
