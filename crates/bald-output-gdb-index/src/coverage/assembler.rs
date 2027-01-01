//! Prove that a missing pubnames contribution has no indexable DIEs.
//!
//! GDB's `tag_interesting_for_index` excludes `DW_TAG_label`. A flat assembler
//! CU containing only labels therefore needs its address ranges, but no name
//! entries. Unknown languages, child tags, forms and split units fail closed.
//! https://gnu.googlesource.com/binutils-gdb/+/refs/heads/master/gdb/dwarf2/abbrev.c

use bald_dwarf_read::{
    AttrSpec, DW_FORM_ADDR, DW_FORM_DATA1, DW_FORM_DATA2, DW_FORM_DATA4, DW_FORM_DATA8, DW_FORM_FLAG,
    DW_FORM_FLAG_PRESENT, DW_FORM_IMPLICIT_CONST, DW_FORM_LINE_STRP, DW_FORM_SDATA, DW_FORM_SEC_OFFSET, DW_FORM_STRING,
    DW_FORM_STRP, DW_FORM_UDATA, Reader, Value,
};
use bald_failure::Failure;
use std::collections::BTreeMap;

use bald_output_gdb_units::{DebugSections, Unit};

const DW_TAG_COMPILE_UNIT: u64 = 0x11;
const DW_TAG_LABEL: u64 = 0x0a;
const DW_AT_LANGUAGE: u64 = 0x13;
const DW_LANG_MIPS_ASSEMBLER: u64 = 0x8001;

struct Decl {
    tag: u64,
    children: bool,
    attrs: Vec<AttrSpec>,
}

/// The unit's abbreviations, given up at the first that `accept` refuses:
/// thousands of units can share one large table.
fn declarations(
    sections: &DebugSections<'_>,
    unit: &Unit,
    accept: impl Fn(u64, &Decl) -> bool,
) -> Option<BTreeMap<u64, Decl>> {
    let mut reader = Reader::at(sections.abbrev, usize::try_from(unit.abbrev_offset).ok()?).ok()?;
    let mut decls = BTreeMap::new();
    loop {
        let code = reader.uleb().ok()?;
        if code == 0 {
            return Some(decls);
        }
        let tag = reader.uleb().ok()?;
        let children = match reader.u8().ok()? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let mut attrs: Vec<AttrSpec> = Vec::new();
        loop {
            let (attr, form) = (reader.uleb().ok()?, reader.uleb().ok()?);
            if attr == 0 && form == 0 {
                break;
            }
            // This is a bounded proof of a simple shape, not a DWARF limit.
            if attr == 0 || form == 0 || attrs.len() == 16 || attrs.iter().any(|spec| spec.attr == attr) {
                return None;
            }

            attrs.push(AttrSpec::read(attr, form, &mut reader).ok()?);
        }
        let decl = Decl { tag, children, attrs };
        if !accept(code, &decl) || decls.insert(code, decl).is_some() {
            return None;
        }
    }
}

fn attributes<const ROOT: bool>(reader: &mut Reader<'_>, decl: &Decl, unit: &Unit) -> Option<u64> {
    let mut language = 0;
    for spec in &decl.attrs {
        let allowed = if ROOT {
            // name, stmt_list, PCs, language, comp_dir, producer, UTF8,
            // ranges and the address/range bases. No imports or .dwo links.
            matches!(spec.attr, 0x03 | 0x10 | 0x11 | 0x12 | 0x13 | 0x1b | 0x25 | 0x53 | 0x55 | 0x73 | 0x74)
        } else {
            // A label's name, PCs, declaration coordinates and visibility.
            matches!(spec.attr, 0x03 | 0x11 | 0x12 | 0x39 | 0x3a | 0x3b | 0x3f)
        };
        if !allowed
            || !matches!(
                spec.form(),
                DW_FORM_ADDR
                    | DW_FORM_DATA1
                    | DW_FORM_DATA2
                    | DW_FORM_DATA4
                    | DW_FORM_DATA8
                    | DW_FORM_FLAG
                    | DW_FORM_FLAG_PRESENT
                    | DW_FORM_IMPLICIT_CONST
                    | DW_FORM_LINE_STRP
                    | DW_FORM_SDATA
                    | DW_FORM_SEC_OFFSET
                    | DW_FORM_STRING
                    | DW_FORM_STRP
                    | DW_FORM_UDATA
            )
        {
            return None;
        }
        let value = spec.value(reader, unit.addr_size, unit.offset_size, unit.version).ok()?;
        if spec.attr == DW_AT_LANGUAGE {
            let Value::Num(value) = value else {
                return None;
            };
            language = value;
        }
    }
    Some(language)
}

/// Accept only a completely read, flat label-only assembler compilation unit.
pub(super) fn label_only_assembler(sections: &DebugSections<'_>, unit: &Unit) -> bool {
    prove(sections, unit).is_ok()
}

fn prove(sections: &DebugSections<'_>, unit: &Unit) -> Result<(), Failure> {
    if !(2..=5).contains(&unit.version) || unit.type_unit.is_some() {
        return Err(Failure::Unproven);
    }
    if unit.version == 5 {
        let at = usize::try_from(unit.offset)
            .map_err(|_| Failure::DoesNotFit)?
            .checked_add(if unit.offset_size == 8 { 14 } else { 6 })
            .ok_or(Failure::DoesNotFit)?;
        if sections.info.get(at).copied().ok_or(Failure::Unproven)? != 1 {
            return Err(Failure::Unproven); // Skeleton, split, partial and type units stay conservative.
        }
    }
    let bytes = sections.info.get(..unit.end_offset).ok_or(Failure::Unproven)?;
    let mut reader = Reader::at(bytes, unit.die_offset).map_err(|_| Failure::Unproven)?.with_endian(sections.endian);
    let root = reader.uleb().map_err(|_| Failure::Unproven)?;
    let start = reader.bytes.position();
    let assembler = |reader: &mut Reader<'_>, decl: &Decl| {
        decl.tag == DW_TAG_COMPILE_UNIT && attributes::<true>(reader, decl, unit) == Some(DW_LANG_MIPS_ASSEMBLER)
    };
    let decls = declarations(sections, unit, |code, decl| {
        code != root
            || Reader::at(bytes, start).is_ok_and(|reader| assembler(&mut reader.with_endian(sections.endian), decl))
    })
    .ok_or(Failure::Unproven)?;
    let root = decls.get(&root).ok_or(Failure::Unproven)?;
    if !assembler(&mut reader, root) {
        return Err(Failure::Unproven);
    }
    if root.children {
        loop {
            let code = reader.uleb().map_err(|_| Failure::Unproven)?;
            if code == 0 {
                break;
            }
            let child = decls.get(&code).ok_or(Failure::Unproven)?;
            if child.tag != DW_TAG_LABEL || child.children {
                return Err(Failure::Unproven);
            }
            attributes::<false>(&mut reader, child, unit).ok_or(Failure::Unproven)?;
        }
    }
    reader.bytes.remaining().iter().all(|&byte| byte == 0).then_some(()).ok_or(Failure::Unproven)
}

#[cfg(test)]
mod tests;
