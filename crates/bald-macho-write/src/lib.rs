use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_write_inputs::{ImportedSymbols, SymtabInputs, View};
use bald_par::Par;
use rustc_hash::FxHashMap;

use bald_macho_commands::out_sec_number;
use bald_macho_ids::{DylibOrdinal, ObjectId, OutputSectionId, OutputSymbolId};
use bald_macho_names::NameTable;
use bald_macho_types::{
    BIND_SPECIAL_DYLIB_MAIN_EXECUTABLE, N_ABS, N_EXT, N_PEXT, N_SECT, N_UNDF, N_WEAK_REF, Nlist64,
    REFERENCED_DYNAMICALLY,
};

mod records;
use bald_macho_strtab::{Chunk, Claims};
use bald_macho_symtab_events::{Event, Name, symbol};

pub struct BuiltSymtab {
    pub nlists: Vec<Nlist64>,
    pub strtab: Vec<u8>,
    pub import_index: NameMap<OutputSymbolId>,
    pub nlocal: u32,
    pub ndef: u32,
}

/// The symbol table up to its imports, of which there will be about
/// `imports`. It needs the image's layout, but not its contents.
pub fn build_defined(par: &Par, input: &SymtabInputs<'_>, imports: &NameSet) -> Result<DefinedSymbols> {
    let input = &View::new(input);
    let header_name = input.header_symbol;
    // Any section will do: a header symbol without one is absolute, so it
    // would not slide with the image.
    let in_text = |name: Option<&str>| {
        input.out_secs.iter().position(|section| {
            section.in_segment(bald_macho_types::Segment::Text) && name.is_none_or(|name| section.sectname == name)
        })
    };
    let text_section = in_text(Some("__text"))
        .or_else(|| in_text(None))
        .or_else(|| (!input.out_secs.is_empty()).then_some(0))
        .map(|index| output_section_number(input, OutputSectionId::from_usize_unchecked(index)))
        .transpose()?
        .unwrap_or(0);
    let header_is_local = header_name != b"__mh_execute_header" || !is_exported(input, header_name);

    // The table's chunks: paths, each object's debug map, each object's
    // locals, the linker's own locals, each object's definitions, and the
    // linker's own.
    let claims = Claims::new(input.names);
    let count = input.objects.len();
    let locals_at = 1 + count;
    let own_locals_at = locals_at + count;
    let defined_at = own_locals_at + 1;
    let common_owners = input.common_syms.iter().map(|s| (s.name, s.object)).collect();
    let paths = bald_macho_debug::OsoPathResolver::default();
    let gather_debug_map = |par: &Par| {
        if !input.debug_map {
            return Ok(no_chunks(count));
        }
        records::per_object(
            par,
            input,
            (&claims, 1),
            || paths.clone(),
            |paths, id, object| records::debug_map(input, &common_owners, paths, id, object),
        )
    };
    let gather_locals = |par: &Par| {
        if input.discard_locals {
            return Ok(no_chunks(count));
        }
        records::per_object(
            par,
            input,
            (&claims, locals_at),
            || (),
            |(), id, object| records::local_symbols(input, id, object),
        )
    };
    let gather_defined = |par: &Par| {
        records::per_object(
            par,
            input,
            (&claims, defined_at),
            || (),
            |(), id, object| records::defined_symbols(input, id, object),
        )
    };
    let (debug_map, (locals, defined)) = par.join(gather_debug_map, |par| par.join(gather_locals, gather_defined));
    let (debug_map, locals, defined) = (debug_map?, locals?, defined?);

    let ast = |path: &String| Event::Symbol {
        name: Name::Owned(path.clone().into_bytes()),
        n_type: bald_macho_types::N_AST,
        n_sect: 0,
        n_desc: 0,
        n_value: 0,
    };
    let mut own = OwnSymbols::default();
    let mut own_locals = Vec::new();
    // Selector stubs are linker-defined private symbols, independent of the
    // undefined selector names in the input objects.
    let mut objc: Vec<_> = input.objc_stubs.iter().collect();
    objc.sort_unstable_by_key(|(_, address)| **address);
    if let Some(&(_, &first)) = objc.first() {
        // All selector stubs share their synthesized output section. Find its
        // number once, rather than scanning all sections for every selector.
        let section = input
            .out_secs
            .iter()
            .position(|s| first >= s.addr && first - s.addr < s.extent.allocated())
            .context("Objective-C stub has no output section")?;
        let number = output_section_number(input, OutputSectionId::from_usize_unchecked(section))?;
        own_locals.extend(objc.iter().map(|&(&name, &address)| symbol(Name::Named(name), N_SECT, number, address)));
    }
    let header = (header_name, text_section, input.base);
    if header_is_local {
        own_locals.push(own.header_symbol::<false>(header, !input.aliases.is_empty()));
    }
    own.common_symbols::<true>(input, &mut own_locals);
    if !input.aliases.is_empty() {
        for event in defined.iter().flat_map(Chunk::events) {
            if let Event::Defined(name, definition) = event {
                own.defined_at.insert(name, *definition);
            }
        }
    }
    let mut own_defined = Vec::new();
    own.common_symbols::<false>(input, &mut own_defined);
    if !header_is_local {
        own_defined.push(own.header_symbol::<true>(header, !input.aliases.is_empty()));
    }

    let mut chunks = Vec::with_capacity(defined_at + count + 1);
    chunks.push(claims.chunk(0, input.ast_paths.iter().map(ast).collect()));
    chunks.extend(debug_map);
    chunks.extend(locals);
    chunks.push(claims.chunk(own_locals_at, own_locals));
    chunks.extend(defined);
    chunks.push(claims.chunk(defined_at + count, own_defined));
    let more = (input.aliases.iter().map(|(_, name)| name.len() + 1))
        .chain(imports.iter().map(|name| input.names[name].len() + 1))
        .fold((0, 0), |(rows, bytes), len| (rows + 1, bytes + len));
    let (nlists, strtab, starts) = bald_macho_strtab::write(par, input.names, claims, chunks, more)?;

    let mut builder = SymtabBuilder { nlists, strtab };
    let mut nlocal = u32::try_from(starts[defined_at]).map_err(|e| int_context(e, "too many local Mach-O symbols"))?;
    builder.write_aliases(input, &own.defined_at, &mut nlocal)?;
    let defined_end =
        u32::try_from(builder.nlists.len()).map_err(|e| int_context(e, "too many defined Mach-O symbols"))?;
    let ndef = defined_end.checked_sub(nlocal).context("Mach-O defined-symbol range precedes locals")?;
    Ok(DefinedSymbols { builder, nlocal, ndef })
}

/// A symbol table that lacks its imports.
pub struct DefinedSymbols {
    builder: SymtabBuilder,
    nlocal: u32,
    ndef: u32,
}

impl DefinedSymbols {
    pub fn with_imports(mut self, imports: ImportedSymbols<'_>, names: &NameTable) -> Result<BuiltSymtab> {
        let import_index = self.builder.write_imports(imports, names)?;
        let SymtabBuilder { nlists, strtab } = self.builder;
        Ok(BuiltSymtab { nlists, strtab, import_index, nlocal: self.nlocal, ndef: self.ndef })
    }
}

/// The chunks of a stage that has no symbols.
fn no_chunks<'data>(count: usize) -> Vec<Chunk<'data>> {
    (0..count).map(|_| Chunk::default()).collect()
}

/// The symbols that no object defines, and the definitions an `-alias` may
/// name, which are recorded only when there is one.
#[derive(Default)]
struct OwnSymbols<'data> {
    defined_at: FxHashMap<&'data [u8], Nlist64>,
}

impl<'data> OwnSymbols<'data> {
    fn common_symbols<const LOCAL: bool>(&mut self, input: &View<'_, 'data>, events: &mut Vec<Event<'data>>) {
        use bald_macho_link_synthetics::common::{Visibility, records};
        let options = Visibility {
            local: LOCAL,
            discard_locals: input.discard_locals,
            local_symbols: input.local_symbols,
            exported: input.exported,
            unexported: input.unexported,
        };
        for (common, emit) in records(input.common_syms, input.names, options) {
            let Nlist64 { n_sect, n_desc, n_value, .. } = common.record();
            if !input.aliases.is_empty() {
                self.defined_at.insert(&input.names[common.name], common.record());
            }
            if emit {
                let n_type = N_SECT | if LOCAL { N_PEXT } else { N_EXT };
                events.push(Event::Symbol { name: Name::Named(common.name), n_type, n_sect, n_desc, n_value });
            }
        }
    }

    /// The header symbol. With `aliases`, record it and `___dso_handle`
    /// (the same address) as definitions an `-alias` may name.
    fn header_symbol<const EXTERNAL: bool>(
        &mut self,
        (name, n_sect, n_value): (&'static [u8], u8, u64),
        aliases: bool,
    ) -> Event<'data> {
        let n_type = (if n_sect == 0 { N_ABS } else { N_SECT }) | if EXTERNAL { N_EXT } else { 0 };
        let n_desc = REFERENCED_DYNAMICALLY;
        if aliases {
            for name in [name, b"___dso_handle"] {
                self.defined_at.entry(name).or_insert(Nlist64 { n_strx: 0, n_type, n_sect, n_desc, n_value });
            }
        }
        Event::Symbol { name: Name::Bytes(name), n_type, n_sect, n_desc, n_value }
    }
}

struct SymtabBuilder {
    nlists: Vec<Nlist64>,
    strtab: Vec<u8>,
}

impl SymtabBuilder {
    fn write_aliases(
        &mut self,
        input: &View<'_, '_>,
        defined_at: &FxHashMap<&[u8], Nlist64>,
        nlocal: &mut u32,
    ) -> Result<()> {
        let aliases = bald_macho_aliases::collect(
            input.aliases,
            |name| defined_at.get(name).copied(),
            |name| is_exported(input, name),
            input.discard_locals,
        );
        let mut locals = Vec::new();
        for (name, mut symbol) in aliases {
            symbol.n_strx = bald_macho_strtab::append(&mut self.strtab, name)?;
            if symbol.n_type & N_EXT == 0 {
                locals.push(symbol);
            } else {
                self.nlists.push(symbol);
            }
        }
        let added = locals.len();
        self.nlists.extend(locals);
        self.nlists[*nlocal as usize..].rotate_right(added);
        *nlocal += added as u32;
        Ok(())
    }

    fn write_imports(&mut self, imports: ImportedSymbols<'_>, names: &NameTable) -> Result<NameMap<OutputSymbolId>> {
        let ImportedSymbols { names: imports, ordinals: import_ordinals, weak, weak_definitions } = imports;
        let mut import_index = NameMap::default();
        for &name in imports {
            let bytes = &names[name];
            let n_strx = bald_macho_strtab::append(&mut self.strtab, bytes)?;
            let ordinal = match import_ordinals.get(&name).copied().unwrap_or(DylibOrdinal::SELF).raw() {
                // n_desc holds an 8-bit ordinal and 0xfe/0xff are special, so
                // a dylib past MAX_LIBRARY_ORDINAL (0xfd) is named as
                // DYNAMIC_LOOKUP_ORDINAL here; dyld binds it from the fixups,
                // which carry the full ordinal.
                value @ 1..=0xfd => value as u16,
                value if value >= 1 => 0xfe,
                // `-bundle_loader`'s exports: EXECUTABLE_ORDINAL, as ld64 and
                // lld write it; anything else is DYNAMIC_LOOKUP_ORDINAL.
                value if value == i64::from(BIND_SPECIAL_DYLIB_MAIN_EXECUTABLE) => 0xff,
                _ => 0xfe,
            };
            import_index
                .insert(name, OutputSymbolId::try_from_index(self.nlists.len()).context("too many Mach-O symbols")?);
            self.nlists.push(Nlist64 {
                n_strx,
                n_type: N_UNDF | N_EXT,
                n_sect: 0,
                n_desc: (ordinal << 8)
                    | if weak.contains(&name) { N_WEAK_REF } else { 0 }
                    | if weak_definitions.contains(&name) { 0x80 } else { 0 },
                n_value: 0,
            });
        }
        Ok(import_index)
    }
}

fn output_section_number(input: &View<'_, '_>, output_section: OutputSectionId) -> Result<u8> {
    u8::try_from(out_sec_number(input.sec_order, output_section))
        .map_err(|e| int_context(e, "Mach-O section number exceeds u8"))
}

fn is_exported(input: &View<'_, '_>, name: &[u8]) -> bool {
    input.policy.is_exported(name)
}

/// One object's share of the symbol table, as `build_symtab` writes it, each
/// entry with its name and `n_strx` unset. An incremental patch regenerates
/// a changed object's entries with this.
pub struct ObjectSymbols {
    pub debug_map: Vec<(Vec<u8>, Nlist64)>,
    pub locals: Vec<(Vec<u8>, Nlist64)>,
    pub defined: Vec<(Vec<u8>, Nlist64)>,
    /// Chosen definitions before export-list filtering, for alias reconstruction.
    pub alias_targets: Vec<(Vec<u8>, Nlist64)>,
}

pub fn object_symbols(input: &SymtabInputs<'_>, object_id: ObjectId) -> Result<ObjectSymbols> {
    let input = &View::new(input);
    let object = &input.objects[object_id.index()];
    let entries = |events: Vec<Event<'_>>| -> Vec<(Vec<u8>, Nlist64)> {
        (events.into_iter())
            .filter_map(|event| match event {
                Event::Symbol { name, n_type, n_sect, n_desc, n_value } => Some((
                    match name {
                        Name::Bytes(bytes) => bytes.to_vec(),
                        Name::Owned(text) => text,
                        Name::Named(id) => input.names.get(id).to_vec(),
                        Name::Text(_) => unreachable!("only a string table numbers its texts"),
                    },
                    Nlist64 { n_strx: 0, n_type, n_sect, n_desc, n_value },
                )),
                Event::Intern(_) | Event::Defined(..) => None,
            })
            .collect()
    };
    let debug_map = if input.debug_map {
        let mut paths = bald_macho_debug::OsoPathResolver::default();
        let common_owners = input.common_syms.iter().map(|s| (s.name, s.object)).collect();
        entries(records::debug_map(input, &common_owners, &mut paths, object_id, object)?)
    } else {
        Vec::new()
    };
    let locals =
        if input.discard_locals { Vec::new() } else { entries(records::local_symbols(input, object_id, object)?) };
    let definitions = records::defined_symbols(input, object_id, object)?;
    let alias_targets = if input.aliases.is_empty() {
        Vec::new()
    } else {
        definitions
            .iter()
            .filter_map(|event| match event {
                Event::Defined(name, symbol) => Some((name.to_vec(), *symbol)),
                Event::Symbol { .. } | Event::Intern(_) => None,
            })
            .collect()
    };
    Ok(ObjectSymbols { alias_targets, debug_map, locals, defined: entries(definitions) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn import_ordinals_past_the_n_desc_byte_are_dynamic_lookup() {
        let mut names = NameTable::default();
        let ids: Vec<_> = [b"_a".as_slice(), b"_b", b"_c", b"_d", b"_e"]
            .into_iter()
            .map(|name| names.intern_unchecked(name))
            .collect();
        let ordinals: NameMap<DylibOrdinal> =
            ids.iter().zip([1, 0xfd, 0xfe, 0xff, 0x100]).map(|(&id, raw)| (id, DylibOrdinal::from_raw(raw))).collect();
        let mut builder = SymtabBuilder { nlists: Vec::new(), strtab: vec![0] };
        let none = NameSet::default();
        let imports = ImportedSymbols { names: &ids, ordinals: &ordinals, weak: &none, weak_definitions: &none };
        builder.write_imports(imports, &names).unwrap();
        let descs: Vec<u16> = builder.nlists.iter().map(|n| n.n_desc).collect();
        assert_eq!(descs, [0x0100, 0xfd00, 0xfe00, 0xfe00, 0xfe00]);
    }
}
