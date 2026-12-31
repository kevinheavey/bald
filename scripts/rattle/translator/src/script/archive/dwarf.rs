//! Cross-check Rust declarations with the C compiler's types in the exact
//! archive member defining each symbol. This evidence is about the two
//! declarations. It is not a contract for the function or its callers.
use super::*;
use gimli::{self as g, AttributeValue as Attr, Reader, Relocate, RelocateReader};
use object::read::RelocationMap;
use std::rc::Rc;

#[derive(Clone, Debug)]
struct Fixups(Rc<RelocationMap>);

impl Relocate for Fixups {
    fn relocate_address(&self, offset: usize, value: u64) -> g::Result<u64> {
        Ok(self.0.relocate(offset as u64, value))
    }
    fn relocate_offset(&self, offset: usize, value: usize) -> g::Result<usize> {
        Ok(self.0.relocate(offset as u64, value as u64) as usize)
    }
}

type Input<'a> = RelocateReader<g::EndianSlice<'a, g::LittleEndian>, Fixups>;
type Entry<'a> = g::DebuggingInformationEntry<Input<'a>>;

// A type does not depend on the runtime address of a thread-local
// variable. Admit the GCC TLS fixup only inside a variable's location
// expression. Account for every such offset after parsing the DIEs.
fn load<'a>(file: &ElfFile64<'a, object::LittleEndian>) -> Result<(g::Dwarf<Input<'a>>, BTreeSet<usize>)> {
    use object::{RelocationFlags, RelocationTarget, elf};
    let mut tls = BTreeSet::new();
    let dwarf = g::Dwarf::load(|id| -> Result<_> {
        let mut map = RelocationMap::default();
        let mut data = &[][..];
        // Location lists only describe machine locations over PC ranges.
        // Never consult these sections for declarations or type layouts.
        if !matches!(id, g::SectionId::DebugLoc | g::SectionId::DebugLocLists)
            && let Some(s) = file.section_by_name(id.name())
        {
            data = s.data()?;
            for (offset, relocation) in s.relocations() {
                if id == g::SectionId::DebugInfo
                    && matches!(relocation.flags(), RelocationFlags::Elf { r_type: elf::R_X86_64_DTPOFF32 })
                {
                    let RelocationTarget::Symbol(index) = relocation.target() else {
                        bail!("expected a thread-local symbol")
                    };
                    let target = file.symbol_by_index(index)?;
                    ensure!(
                        target.kind() == SymbolKind::Tls
                            && target.section_index().is_some()
                            && !target.is_weak()
                            && relocation.addend() == 0
                            && !relocation.has_implicit_addend()
                            && tls.insert(usize::try_from(offset)?),
                        "invalid native TLS location"
                    );
                } else {
                    map.add(file, offset, relocation)?;
                }
            }
        }
        Ok(RelocateReader::new(g::EndianSlice::new(data, g::LittleEndian), Fixups(Rc::new(map))))
    })?;
    Ok((dwarf, tls))
}

fn variable_location<'a>(die: &Entry<'a>, dwarf: &g::Dwarf<Input<'a>>, tls: &mut BTreeSet<usize>) -> Result<()> {
    use g::Section;
    if !tls.is_empty()
        && die.tag() == g::DW_TAG_variable
        && let Some(Attr::Exprloc(expr)) = die.attr_value(g::DW_AT_location)
        && expr.0.len() == 10
    {
        let mut bytes = [0; 10];
        bytes[0] = g::DW_OP_const8u.0;
        bytes[9] = g::DW_OP_GNU_push_tls_address.0;
        if *expr.0.to_slice()? == bytes {
            tls.remove(&(expr.0.offset_from(dwarf.debug_info.reader()) + 1));
        }
    }
    Ok(())
}

fn flag(die: &Entry<'_>, at: g::DwAt) -> bool {
    matches!(die.attr_value(at), Some(Attr::Flag(true)))
}

fn number(die: &Entry<'_>, at: g::DwAt) -> Result<u64> {
    die.attr(at).and_then(|a| a.udata_value()).with_context(|| format!("expected constant {at:?}"))
}

struct ContextForUnit<'a, 's> {
    dwarf: &'a g::Dwarf<Input<'s>>,
    unit: &'a g::Unit<Input<'s>>,
}

impl<'s> ContextForUnit<'_, 's> {
    fn name(&self, die: &Entry<'s>) -> Result<String> {
        let attr = die.attr_value(g::DW_AT_name).context("missing C name")?;
        Ok(self.dwarf.attr_string(self.unit, attr)?.to_string()?.into_owned())
    }

    fn children(&self, die: &Entry<'s>) -> Result<Vec<Entry<'s>>> {
        let mut tree = self.unit.entries_tree(Some(die.offset()))?;
        let mut nodes = tree.root()?.children();
        let mut out = vec![];
        while let Some(node) = nodes.next()? {
            out.push(node.entry().clone());
        }
        Ok(out)
    }

    // Retain const on the immediate pointee. A missing type is C void.
    fn referent(&self, die: &Entry<'s>) -> Result<(bool, Option<Entry<'s>>)> {
        let mut target = die.attr_value(g::DW_AT_type);
        let mut frozen = false;
        for _ in 0..32 {
            let Some(attr) = target else { return Ok((frozen, None)) };
            let Attr::UnitRef(offset) = attr else { bail!("cross-unit type reference") };
            let ty = self.unit.entry(offset)?;
            match ty.tag() {
                g::DW_TAG_typedef | g::DW_TAG_restrict_type => (),
                g::DW_TAG_const_type => frozen = true,
                _ => return Ok((frozen, Some(ty))),
            }
            target = ty.attr_value(g::DW_AT_type);
        }
        bail!("excessive C type indirection")
    }

    // Rust can use an uninhabited enum as an opaque pointee. Require the
    // corresponding name on this pointer's actual C typedef chain, which
    // can differ from the underlying struct tag.
    fn handle(&self, ptr: &Entry<'s>, rust: &Value) -> Result<()> {
        let mut next = ptr.attr_value(g::DW_AT_type);
        let mut named = false;
        for _ in 0..32 {
            let Some(Attr::UnitRef(offset)) = next else { bail!("missing opaque handle") };
            let t = self.unit.entry(offset)?;
            match t.tag() {
                g::DW_TAG_typedef => {
                    named |= rust[1] == self.name(&t)?;
                }
                g::DW_TAG_const_type | g::DW_TAG_restrict_type => {}
                g::DW_TAG_structure_type if named => return Ok(()),
                _ => bail!("expected matching typedef to a C struct for {rust}"),
            }
            next = t.attr_value(g::DW_AT_type);
        }
        bail!("excessive opaque pointer indirection")
    }

    fn unsigned_variants(&self, t: &Entry<'s>) -> Result<Vec<Value>> {
        ensure!(
            number(t, g::DW_AT_byte_size)? == 4
                && matches!(t.attr_value(g::DW_AT_encoding), Some(Attr::Encoding(g::DW_ATE_unsigned))),
            "expected an unsigned 32-bit C enum"
        );
        let mut values = vec![];
        for e in self.children(t)? {
            ensure!(e.tag() == g::DW_TAG_enumerator, "unsupported C enumeration member");
            let value = u32::try_from(number(&e, g::DW_AT_const_value)?)?;
            values.push(json!([self.name(&e)?, value]));
        }
        ensure!(!values.is_empty(), "incomplete C enumeration");
        Ok(values)
    }

    // Direct unsafe input only. The x86-64 System V ABI passes each
    // alternative as the same 32-bit integer. Keep every advertised
    // Rust constant within the named C domain, and make the remaining
    // caller obligation visible. Nothing is inferred for raw integers,
    // callbacks, returns or records.
    fn enum_input(&self, param: &Entry<'s>, t: &Entry<'s>, alias: &Value) -> Result<Value> {
        let Some(Attr::UnitRef(offset)) = param.attr_value(g::DW_AT_type) else { bail!("missing C enum typedef") };
        let def = self.unit.entry(offset)?;
        ensure!(def.tag() == g::DW_TAG_typedef && alias[1] == self.name(&def)?, "different C enum typedef");
        let variants = self.unsigned_variants(t)?;
        ensure!(
            variants.iter().all(|v| v[1].as_u64().is_some_and(|i| i <= i32::MAX as u64)),
            "C enum exceeds the signed alias"
        );
        let cases = alias[2].as_array().context("missing Rust enum constants")?;
        let mut seen = BTreeSet::new();
        ensure!(
            !cases.is_empty() && cases.iter().all(|case| variants.contains(case) && seen.insert(case[0].as_str())),
            "Rust enum constants differ from C"
        );
        Ok(json!({"typedef":alias[1],"rust":"i32","native":"unsigned 32-bit enum",
            "variants":variants, "rust_constants":cases,"requires_review":true,
            "obligation":"The unsafe caller must pass a discriminant accepted by the C function."}))
    }

    fn function(
        &self,
        die: &Entry<'s>,
        abi: &Value,
        mut inputs: Option<&mut BTreeMap<usize, Value>>,
    ) -> Result<Option<Vec<Value>>> {
        ensure!(abi[0] == "fn" && flag(die, g::DW_AT_prototyped), "expected a prototyped C function");
        ensure!(
            matches!(
                die.attr_value(g::DW_AT_calling_convention),
                None | Some(Attr::CallingConvention(g::DW_CC_normal))
            ),
            "unexpected C calling convention"
        );
        let args = abi[1].as_array().context("expected Rust parameters")?;
        let nodes = self.children(die)?;
        ensure!(!nodes.iter().any(|n| n.tag() == g::DW_TAG_unspecified_parameters), "variadic C definition");
        let params: Vec<_> = nodes.iter().filter(|n| n.tag() == g::DW_TAG_formal_parameter).collect();
        ensure!(params.len() == args.len(), "parameter count differs from the C definition");
        for (i, (param, arg)) in params.into_iter().zip(args).enumerate() {
            ensure!(!flag(param, g::DW_AT_artificial), "artificial function parameter");
            let native = self.referent(param)?.1;
            if let Some(ref mut checks) = inputs
                && arg == "i32"
                && let Some(t) = &native
                && t.tag() == g::DW_TAG_enumeration_type
                && let Some(alias) = abi[3].as_array().and_then(|a| a.iter().find(|v| v[0] == i))
            {
                checks
                    .insert(i, self.enum_input(param, t, alias).with_context(|| format!("enum parameter {}", i + 1))?);
            } else {
                self.ty(native, arg).with_context(|| format!("parameter {}", i + 1))?;
            }
        }
        let output = self.referent(die)?.1;
        // Bindgen also exposes C enums as raw integers. Every u32 bit
        // pattern is valid in the Rust return slot. Do not infer the
        // converse for inputs or callbacks.
        if die.tag() == g::DW_TAG_subprogram
            && abi[2] == "u32"
            && let Some(t) = &output
            && t.tag() == g::DW_TAG_enumeration_type
        {
            return Ok(Some(self.unsigned_variants(t)?));
        }
        self.ty(output, &abi[2]).context("return type")?;
        Ok(None)
    }

    fn ty(&self, ty: Option<Entry<'s>>, rust: &Value) -> Result<()> {
        let Some(t) = ty else {
            ensure!(rust == "void", "expected C void, found Rust {rust}");
            return Ok(());
        };
        match t.tag() {
            g::DW_TAG_base_type => {
                let bits = number(&t, g::DW_AT_byte_size)? * 8;
                if matches!(t.attr_value(g::DW_AT_encoding), Some(Attr::Encoding(g::DW_ATE_boolean))) {
                    ensure!(bits == 8 && rust == "bool", "C Boolean differs from Rust {rust}");
                    return Ok(());
                }
                let sign = match t.attr_value(g::DW_AT_encoding) {
                    Some(Attr::Encoding(g::DW_ATE_signed | g::DW_ATE_signed_char)) => 'i',
                    Some(Attr::Encoding(g::DW_ATE_unsigned | g::DW_ATE_unsigned_char)) => 'u',
                    _ => bail!("expected integer in native declaration"),
                };
                ensure!(rust == &format!("{sign}{bits}"), "C {sign}{bits} differs from Rust {rust}");
            }
            g::DW_TAG_pointer_type => {
                ensure!(number(&t, g::DW_AT_byte_size)? == 8, "unexpected native pointer width");
                let (frozen, target) = self.referent(&t)?;
                if let Some(f) = &target
                    && f.tag() == g::DW_TAG_subroutine_type
                {
                    return self.function(f, rust, None).map(|_| ());
                }
                let qualifier = if frozen { "const" } else { "mut" };
                ensure!(rust[0] == qualifier, "C *{qualifier} differs from Rust {rust}");
                if rust[1][0] == "handle" {
                    self.handle(&t, &rust[1])?;
                } else {
                    self.ty(target, &rust[1])?;
                }
            }
            g::DW_TAG_structure_type if rust[0] == "opaque" => {
                ensure!(rust[1] == self.name(&t)?, "wrong opaque C struct for {rust}");
            }
            g::DW_TAG_structure_type => self.record(&t, rust)?,
            g::DW_TAG_enumeration_type => {
                ensure!(rust[0] == "enum" && rust[1] == "u32", "expected a repr(u32) Rust enum");
                let values = self.unsigned_variants(&t)?;
                ensure!(rust[2] == json!(values), "enum cases or discriminants differ from C");
            }
            tag => bail!("unsupported native type {tag:?}"),
        }
        Ok(())
    }

    fn record(&self, t: &Entry<'s>, rust: &Value) -> Result<()> {
        ensure!(
            rust[0] == "record" && rust[1] == number(t, g::DW_AT_byte_size)?,
            "native record size differs from Rust"
        );
        if t.attr(g::DW_AT_alignment).is_some() {
            ensure!(rust[2] == number(t, g::DW_AT_alignment)?, "native record alignment differs from Rust");
        }
        let members = self.children(t)?;
        let fields = rust[3].as_array().context("expected Rust fields")?;
        ensure!(members.len() == fields.len(), "native record field count differs from Rust");
        for (part, field) in members.iter().zip(fields) {
            ensure!(
                part.tag() == g::DW_TAG_member
                    && part.attr(g::DW_AT_bit_size).is_none()
                    && field[0] == self.name(part)?
                    && field[1] == number(part, g::DW_AT_data_member_location)?,
                "native record layout differs at field {}",
                field[0]
            );
            self.ty(self.referent(part)?.1, &field[2]).with_context(|| format!("field {}", field[0]))?;
        }
        Ok(())
    }
}

pub(super) fn check(data: &[u8], library: &Library, bindings: &BTreeMap<String, Value>) -> Result<Value> {
    let inventory = library.cargo.as_ref().context("missing native inventory")?;
    let mut pending: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut results = BTreeMap::new();
    for name in bindings.keys() {
        let member = &library.exports[name];
        if inventory.debug.contains(member) {
            pending.entry(member).or_default().insert(name);
        } else {
            // Only the existing exact, integer-only archive path can get here.
            results.insert(name.to_owned(), json!({"source":"Rust only"}));
        }
    }
    for item in ArchiveFile::parse(data)?.members() {
        let item = item?;
        let member = std::str::from_utf8(item.name())?;
        let Some(names) = pending.remove(member) else { continue };
        let file = ElfFile64::<object::LittleEndian>::parse(item.data(data)?)?;
        let (dwarf, mut tls) = load(&file).with_context(|| format!("loading native type information for {member}"))?;
        let mut units = dwarf.units();
        while let Some(header) = units.next()? {
            let unit = dwarf.unit(header)?;
            let mut cursor = unit.entries();
            let root = cursor.next_dfs()?.context("empty unit")?;
            let lang = root.attr_value(g::DW_AT_language);
            let is_c = matches!(
                lang,
                Some(Attr::Language(g::DW_LANG_C | g::DW_LANG_C89 | g::DW_LANG_C99 | g::DW_LANG_C11 | g::DW_LANG_C17))
            );
            let cx = ContextForUnit { dwarf: &dwarf, unit: &unit };
            while let Some(die) = cursor.next_dfs()? {
                variable_location(die, &dwarf, &mut tls)?;
                if die.tag() != g::DW_TAG_subprogram
                    || flag(die, g::DW_AT_declaration)
                    || !flag(die, g::DW_AT_external)
                    || die.attr(g::DW_AT_name).is_none()
                {
                    continue;
                }
                let name = cx.name(die)?;
                if !names.contains(name.as_str()) {
                    continue;
                }
                ensure!(is_c && die.attr(g::DW_AT_linkage_name).is_none(), "expected a direct C definition for {name}");
                // Optimized C functions can share one body. GCC can omit
                // the address on a non-declaration DIE in that case. Check
                // the actual, strong ELF definition in this same member.
                let symbol = file.symbol_by_name(&name).context("missing C function symbol")?;
                let section = file.section_by_index(symbol.section_index().context("function without section")?)?;
                ensure!(
                    symbol.is_global()
                        && symbol.kind() == SymbolKind::Text
                        && symbol.is_definition()
                        && symbol.size() > 0
                        && symbol.address().checked_add(symbol.size()).is_some_and(|end| end <= section.size()),
                    "missing native function body for {name}"
                );
                let mut inputs = BTreeMap::new();
                let allow = (bindings[&name]["safety"] == "unsafe").then_some(&mut inputs);
                let constants = cx
                    .function(die, &bindings[&name]["abi"], allow)
                    .with_context(|| format!("native signature of {name} in {member}"))?;
                let mut origin = json!({"source":"C DWARF and Rust","member":member,
                    "section":section.name()?,"offset":symbol.address(),"size":symbol.size(),
                    "unit":unit.header.offset().to_debug_info_offset(&unit.header).context("expected ordinary C debug information")?.0,
                    "entry":die.offset().0});
                if !inputs.is_empty() {
                    origin["enum_inputs"] = json!(inputs);
                }
                if let Some(constants) = constants {
                    origin["unsigned_enum_result"] = json!(constants);
                }
                ensure!(results.insert(name.clone(), origin).is_none(), "ambiguous C definition of {name}");
            }
        }
        ensure!(tls.is_empty(), "TLS relocation outside a native variable location");
        for name in names {
            ensure!(results.contains_key(name), "missing C type for {name} in {member}");
        }
    }
    ensure!(pending.is_empty() && results.keys().eq(bindings.keys()), "incomplete C type check");
    Ok(json!(results))
}
