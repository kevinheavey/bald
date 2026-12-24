//! LLVM's signature variants are resolved in encounter order. Weak/strong
//! replacement is evaluated against the primary variant, while recovery chooses
//! the first defined variant. This differs from ordinary same-type resolution.

use crate::link::same_function_type;
use crate::object::Object;
use anyhow::Result;
use bald_input_archive::display_name as member;
use bald_wasm_binary::Ref;
use hashbrown::HashMap;
use std::collections::BTreeMap;

pub struct Resolution {
    pub selected: Ref,
    /// The references to each other variant, after the symbol that stands
    /// for it in wasm-ld's warning: its definition, else the declaration
    /// that made it.
    pub stubs: Vec<(Ref, Vec<Ref>)>,
    pub primary_loses: bool,
    /// The references bound to the selected variant: wasm-ld's --wrap
    /// redirects only those bound to the variant that held the name before
    /// LTO, which is `stubs[wrapped_stub]` when it loses.
    pub selected_refs: Vec<Ref>,
    pub wrapped_stub: Option<usize>,
}
struct Variant {
    /// Whose type the variant has: none for an untyped IR definition.
    ty: Option<Ref>,
    binding: Binding,
    refs: Vec<Ref>,
}
/// What fixes a variant's type: nothing yet, a direct call, or a definition.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Binding {
    Declared,
    Called,
    Defined(Ref),
    /// An IR definition that does not prevail (weak or not): it holds the
    /// name, untyped unless a reference typed it, until a native definition
    /// replaces it.
    Bitcode(bool),
}
impl Binding {
    fn definition(self) -> Option<Ref> {
        match self {
            Self::Defined(r) => Some(r),
            Self::Declared | Self::Called | Self::Bitcode(_) => None,
        }
    }
}
/// Whether `new` replaces what the variant holds (SymbolTable.cpp
/// shouldReplace). A non-prevailing IR definition loses to a strong native
/// one; LTO already reported a duplicate.
fn replaces(
    objects: &[Object],
    held: Binding,
    new: Ref,
    opts: &crate::Options,
    warnings: &mut Vec<String>,
) -> Result<bool> {
    match held {
        Binding::Bitcode(_) => Ok(!objects[new.0].symbols[new.1].weak()),
        held @ (Binding::Declared | Binding::Called | Binding::Defined(_)) => {
            replace(objects, held.definition(), new, opts, warnings)
        }
    }
}
fn replace(
    objects: &[Object],
    existing: Option<Ref>,
    new: Ref,
    opts: &crate::Options,
    warnings: &mut Vec<String>,
) -> Result<bool> {
    let Some(old) = existing else { return Ok(true) };
    let old_symbol = &objects[old.0].symbols[old.1];
    let new_symbol = &objects[new.0].symbols[new.1];
    if new_symbol.weak() {
        return Ok(false);
    }
    if old_symbol.weak() {
        return Ok(true);
    }
    if opts.allow_multiple_definition {
        return Ok(false);
    }
    let message = format!(
        "duplicate symbol {} in {} and {}",
        bald_args_diagnostics::symbol_name(new_symbol.name.as_bytes(), opts.diagnostics.demangle, true),
        member(&objects[old.0].name),
        member(&objects[new.0].name)
    );
    if !opts.no_inhibit_exec {
        return Err(bald_error::resolution(message));
    }
    warnings.push(message);
    Ok(true)
}

/// LTO's definition replaces the IR one if the type it took agrees;
/// otherwise that symbol is left undefined and the compiled one is a
/// variant. `before_lto` is the primary variant when LTO's objects start.
fn compile_ir(
    objects: &[Object],
    opts: &crate::Options,
    warnings: &mut Vec<String>,
    (ir, ir_variant, before_lto): (Option<Ref>, Option<usize>, usize),
    variants: &mut Vec<Variant>,
    primary: &mut usize,
) -> Result<()> {
    let (Some(g), Some(held)) = (ir, ir_variant) else { return Ok(()) };
    if before_lto != held {
        // LTO undefines the IR symbol, typed as it was. The compiled
        // definition meets the name's table symbol, which a native variant
        // holds by now: wasm-ld checks it against that one, whichever
        // variant then takes it (SymbolTable.cpp addDefinedFunction,
        // `shouldReplace(s, ...)`). A weak compiled definition so loses to a
        // native one even in the IR symbol's own variant, whose references
        // then trap; two strong ones are duplicates.
        variants[held].binding = Binding::Called;
        variants[held].refs.retain(|&r| r != g);
        if variants[held].ty.is_none() {
            variants[held].ty = Some(g);
        }
        let table = variants[before_lto].binding;
        let same_as_table = match variants[before_lto].ty {
            Some(t) => same_function_type(objects, t, g)?,
            None => true,
        };
        let found = if table == Binding::Declared || same_as_table {
            Some(before_lto)
        } else {
            (variants.iter()).position(|v| v.ty.is_some_and(|v| same_function_type(objects, v, g).unwrap_or(false)))
        };
        let target = match found {
            Some(target) => {
                if replaces(objects, table, g, opts, warnings)? {
                    variants[target].binding = Binding::Defined(g);
                    if variants[target].ty.is_none() {
                        variants[target].ty = Some(g);
                    }
                }
                target
            }
            None => {
                variants.push(Variant { ty: Some(g), binding: Binding::Defined(g), refs: vec![] });
                variants.len() - 1
            }
        };
        variants[target].refs.push(g);
        *primary = target;
        return Ok(());
    }
    match variants[held].ty {
        Some(t) if !same_function_type(objects, t, g)? => {
            variants[held].binding = Binding::Called;
            variants[held].refs.retain(|&r| r != g);
            let found = (variants.iter())
                .position(|v| v.ty.is_some_and(|v| same_function_type(objects, v, g).unwrap_or(false)));
            let target = found.unwrap_or(variants.len());
            if found.is_none() {
                variants.push(Variant { ty: Some(g), binding: Binding::Called, refs: vec![] });
            }
            let existing = variants[target].binding.definition();
            if existing.is_none() || replace(objects, existing, g, opts, warnings)? {
                variants[target].binding = Binding::Defined(g);
            }
            variants[target].refs.push(g);
            *primary = target;
        }
        _ => variants[held].ty = Some(g),
    }
    Ok(())
}

/// Where wasm-ld meets the IR definition of a name, as an [`encounter`]
/// key: after every symbol whose key is not greater.
///
/// [`encounter`]: crate::link::encounter
pub type BitcodePosition<'a> = &'a dyn Fn(&str) -> Option<(usize, std::cmp::Reverse<usize>, usize)>;

/// Where wasm-ld meets the first IR definition of a name, as for
/// [`BitcodePosition`], and whether it is weak: consulted only for names
/// without a prevailing IR definition.
pub type BitcodeHolder<'a> = &'a dyn Fn(&str) -> Option<((usize, std::cmp::Reverse<usize>, usize), bool)>;

/// Names whose compiled definition has another type than a native
/// reference. wasm-ld types the IR definition by the first native reference
/// it meets (or keeps the type of a native definition it replaces); LTO
/// undefines that symbol, typed, and the compiled definition of another type
/// becomes a variant that wins. The references bound to the IR symbol then
/// trap, address-only ones too, or under --wrap move to the wrapper, which
/// has their type (SymbolTable.cpp addUndefinedFunction, addDefinedFunction,
/// handleSymbolVariants; LTO.cpp undefine; Driver.cpp addWrappedSymbols).
/// These need the variant pass, whose IR definition is met where its
/// bitcode is.
pub fn ir_mismatches<'a>(objects: &[Object<'a>], active: &[bool], generated: &[usize]) -> Result<Vec<&'a str>> {
    let mut names = Vec::new();
    if generated.is_empty() {
        return Ok(names);
    }
    let mut compiled = HashMap::new();
    for &oi in generated.iter().filter(|&&oi| active[oi]) {
        for (si, s) in objects[oi].symbols.iter().enumerate() {
            if s.kind == 0 && !s.local() && !s.undefined() && !objects[oi].discarded(s) {
                compiled.entry(s.name).or_insert((oi, si));
            }
        }
    }
    for (oi, o) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        if compiled.is_empty() {
            break;
        }
        if generated.contains(&oi) {
            continue;
        }
        for (si, s) in o.symbols.iter().enumerate() {
            if s.kind == 0
                && s.undefined()
                && !s.local()
                && let Some(&g) = compiled.get(s.name)
                && !same_function_type(objects, g, (oi, si))?
            {
                compiled.remove(s.name);
                names.push(s.name);
            }
        }
    }
    Ok(names)
}

/// What [`analyze`] knows of the LTO inputs.
pub struct Bitcode<'x> {
    /// Where each prevailing IR definition is met.
    pub position: BitcodePosition<'x>,
    pub holder: BitcodeHolder<'x>,
    /// Where wasm-ld first meets an IR reference to each name.
    pub reference: BitcodePosition<'x>,
    /// The objects LTO generated.
    pub generated: &'x [usize],
}

pub fn analyze(
    objects: &[Object],
    active: &[bool],
    opts: &crate::Options,
    warnings: &mut Vec<String>,
    suspensions: &[(usize, usize, usize)],
    bitcode: Bitcode<'_>,
    wrapped_ir: &[&str],
) -> Result<BTreeMap<String, Resolution>> {
    let Bitcode { position: bitcode_position, holder: bitcode_holder, reference: ir_reference, generated } = bitcode;
    let mut first_definitions = HashMap::new();
    let mut candidates: hashbrown::HashSet<&str> = wrapped_ir.iter().copied().collect();
    for (oi, o) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
        for (si, s) in o.symbols.iter().enumerate() {
            if s.kind == 0 && !s.local() && !s.undefined() && !o.discarded(s) {
                let first = *first_definitions.entry(s.name).or_insert((oi, si));
                if first != (oi, si) && !same_function_type(objects, first, (oi, si))? {
                    candidates.insert(s.name);
                }
            }
        }
    }
    let mut result = BTreeMap::new();
    if candidates.is_empty() {
        return Ok(result);
    }
    let mut groups: BTreeMap<&str, Vec<Ref>> = BTreeMap::new();
    for (oi, o) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
        for (si, s) in o.symbols.iter().enumerate() {
            if s.kind == 0 && !s.local() && !o.discarded(s) && candidates.contains(s.name) {
                groups.entry(s.name).or_default().push((oi, si));
            }
        }
    }
    // A symbol preceding an extraction is encountered before that
    // member's symbols, including undefined calls that fix variant types.
    // At the same completion count the outermost parse finishes last.
    if !suspensions.is_empty() {
        let mut breaks = BTreeMap::new();
        for &(object, through, done) in suspensions {
            breaks.insert((object, through), done);
        }
        for refs in groups.values_mut() {
            refs.sort_unstable_by_key(|&(oi, si)| {
                let done = breaks.range((oi, si)..=(oi, usize::MAX)).next().map_or(oi, |(_, &done)| done);
                (done, std::cmp::Reverse(oi), si)
            });
        }
    }
    let same = |a: Option<Ref>, b: Ref| a.map_or(Ok(true), |a| same_function_type(objects, a, b));
    for (name, mut refs) in groups {
        // A prevailing IR definition is met untyped where its bitcode file is,
        // and is typed by what it meets until LTO compiles it.
        let mut ir = None;
        if let Some(position) = bitcode_position(name)
            && let Some(at) =
                refs.iter().position(|&(oi, si)| generated.contains(&oi) && !objects[oi].symbols[si].undefined())
        {
            let r = refs.remove(at);
            // Before LTO's own objects, which wasm-ld adds after every input.
            let at = (refs.iter())
                .position(|&r| generated.contains(&r.0) || crate::link::encounter(objects, r) > position)
                .unwrap_or(refs.len());
            refs.insert(at, r);
            ir = Some((r, position));
        }
        let (ir, ir_at) = (ir.map(|(r, _)| r), ir.map(|(_, at)| at));
        // Where IR first refers to the name: wasm-ld adds that reference
        // untyped but called directly (BitcodeFile::parse), so a later direct
        // call of another type than the symbol took is a variant of its own
        // (SymbolTable.cpp addUndefinedFunction).
        let (mut ir_call, mut ir_called) = (ir_reference(name), false);
        let mut variants: Vec<Variant> = Vec::new();
        let mut primary = 0;
        let mut ir_variant = None;
        // A non-prevailing IR definition holds the name untyped from where its
        // bitcode is met: a native definition of any type it has not been
        // typed against only replaces it, or loses to it, without a variant
        // (SymbolTable.cpp signatureMatches, addDefinedFunction).
        let mut holder = if ir.is_none() { bitcode_holder(name) } else { None };
        // Where an archive member first offered the name to a weak
        // reference (see Object::weak_offers).
        let mut offer = (refs.iter())
            .filter_map(|&(oi, si)| objects[oi].weak_offers.iter().find(|&&(s, _)| s == si))
            .map(|&(_, listed)| (listed, std::cmp::Reverse(usize::MAX), 0))
            .min();
        // Whether the name is a LazySymbol: offered while only weak
        // references had met it, and not yet extracted.
        let (mut lazy, mut met_strong, mut met_definition) = (false, false, false);
        let mut before_lto = None;
        for r in refs {
            // wasm-ld adds LTO's objects in order: those after the one that
            // compiles the IR definition meet the compiled definition, which
            // took the name (SymbolTable.cpp addDefinedFunction's replace).
            if before_lto.is_none() && ir.is_some_and(|g| generated.contains(&r.0) && r.0 > g.0) {
                before_lto = Some(primary);
                compile_ir(objects, opts, warnings, (ir, ir_variant, primary), &mut variants, &mut primary)?;
            }
            let symbol = &objects[r.0].symbols[r.1];
            let ty = r;
            let direct = objects[r.0].is_called_directly(r.1);
            if let Some((at, weak)) = holder
                && (generated.contains(&r.0) || at < crate::link::encounter(objects, r))
            {
                holder = None;
                met_definition = true;
                match variants.get_mut(primary) {
                    None => variants.push(Variant { ty: None, binding: Binding::Bitcode(weak), refs: vec![] }),
                    // An undefined symbol is replaced; its type is kept.
                    Some(v) if v.binding.definition().is_none() => v.binding = Binding::Bitcode(weak),
                    Some(v) => {
                        if let Some(d) = v.binding.definition()
                            && !weak
                            && objects[d.0].symbols[d.1].weak()
                        {
                            v.binding = Binding::Bitcode(weak);
                        }
                    }
                }
            }
            if offer.is_some_and(|at| at < crate::link::encounter(objects, r)) {
                offer = None;
                if !met_strong && !met_definition {
                    // addLazy replaces a weak undefined symbol with a
                    // LazySymbol that keeps its signature but not its calls
                    // (SymbolTable.cpp addLazy).
                    lazy = true;
                    if let Some(v) = variants.get_mut(primary) {
                        v.binding = Binding::Declared;
                    }
                }
            }
            let at = if Some(r) == ir { ir_at } else { Some(crate::link::encounter(objects, r)) };
            if ir_call.is_some_and(|c| Some(c) < at) {
                ir_call = None;
                if !lazy {
                    ir_called = variants.is_empty();
                    if let Some(v) = variants.get_mut(primary).filter(|v| v.binding == Binding::Declared) {
                        v.binding = Binding::Called;
                    }
                }
            }
            met_definition |= !symbol.undefined() || Some(r) == ir;
            // A reference that meets the LazySymbol only extracts it, or
            // marks it weak: the definition then replaces it unchecked.
            let extracts = symbol.undefined() && objects[r.0].suspensions.iter().any(|&(trigger, _)| trigger == r.1);
            if symbol.undefined() && (extracts || (lazy && symbol.weak())) {
                lazy &= !extracts;
                // A weak reference retypes the LazySymbol (addUndefinedFunction).
                let retype = (lazy && !extracts && !generated.contains(&r.0)).then_some(r);
                match variants.get_mut(primary) {
                    Some(v) => {
                        v.ty = retype.or(v.ty);
                        v.refs.push(r);
                    }
                    None => variants.push(Variant { ty: retype, binding: Binding::Declared, refs: vec![r] }),
                }
                continue;
            }
            met_strong |= symbol.undefined() && !symbol.weak();
            lazy &= symbol.undefined();
            if Some(r) == ir {
                if variants.is_empty() {
                    variants.push(Variant { ty: None, binding: Binding::Defined(r), refs: vec![r] });
                } else {
                    variants[primary].binding = Binding::Defined(r);
                    variants[primary].refs.push(r);
                }
                ir_variant = Some(primary);
                continue;
            }
            if variants.is_empty() {
                variants.push(Variant {
                    ty: Some(ty),
                    binding: if !symbol.undefined() {
                        Binding::Defined(r)
                    } else if direct || ir_called {
                        Binding::Called
                    } else {
                        Binding::Declared
                    },
                    refs: vec![r],
                });
                continue;
            }
            if symbol.undefined() && variants[primary].ty.is_none() {
                variants[primary].ty = Some(ty);
            }
            let p = &variants[primary];
            if symbol.undefined() {
                let mut target = primary;
                if direct && !same(p.ty, ty)? {
                    if p.binding == Binding::Declared {
                        variants[primary].ty = Some(ty);
                    } else if let Some(index) = variants
                        .iter()
                        .position(|v| v.ty.is_some_and(|v| same_function_type(objects, v, ty).unwrap_or(false)))
                    {
                        target = index;
                    } else {
                        target = variants.len();
                        variants.push(Variant { ty: Some(ty), binding: Binding::Called, refs: vec![] });
                    }
                }
                if direct && variants[primary].binding == Binding::Declared {
                    variants[primary].binding = Binding::Called;
                }
                variants[target].refs.push(r);
            } else {
                let mismatch = p.binding != Binding::Declared && !same(p.ty, ty)?;
                let mut target = primary;
                // LTO already let the IR definition prevail over native ones.
                let prevails = |d: Option<Ref>| d.is_some() && d == ir;
                if mismatch {
                    if let Some(index) = variants
                        .iter()
                        .position(|v| v.ty.is_some_and(|v| same_function_type(objects, v, ty).unwrap_or(false)))
                    {
                        target = index;
                        // wasm-ld checks the replacement against the table's
                        // symbol (`shouldReplace(s, ...)`). An IR one that
                        // prevails keeps its own variant: this other one
                        // takes a strong definition (LTO reported a
                        // duplicate of two strong ones).
                        let existing = variants[primary].binding;
                        let takes = if prevails(existing.definition()) {
                            !symbol.weak()
                        } else {
                            replaces(objects, existing, r, opts, warnings)?
                        };
                        if takes {
                            variants[target].binding = Binding::Defined(r);
                        }
                    } else {
                        target = variants.len();
                        variants.push(Variant { ty: Some(ty), binding: Binding::Defined(r), refs: vec![] });
                    }
                    primary = target;
                } else if !prevails(p.binding.definition()) && replaces(objects, p.binding, r, opts, warnings)? {
                    variants[target].binding = Binding::Defined(r);
                    variants[target].ty = Some(ty);
                }
                variants[target].refs.push(r);
            }
        }
        let before_lto = match before_lto {
            Some(before_lto) => before_lto,
            None => {
                let before_lto = primary;
                compile_ir(objects, opts, warnings, (ir, ir_variant, primary), &mut variants, &mut primary)?;
                before_lto
            }
        };
        let winner = variants.iter().position(|v| v.binding.definition().is_some()).expect("group has definitions");
        let mut selected_refs = std::mem::take(&mut variants[winner].refs);
        // An IR definition no native one replaced was not compiled: as an
        // undefined symbol it has the type it took, or, untyped, binds to the
        // winner.
        for v in &mut variants {
            if let Binding::Bitcode(_) = v.binding {
                v.binding = Binding::Called;
                if v.ty.is_none() {
                    selected_refs.append(&mut v.refs);
                }
            }
        }
        result.insert(
            name.into(),
            Resolution {
                selected: variants[winner].binding.definition().unwrap(),
                primary_loses: primary != winner,
                wrapped_stub: (before_lto != winner).then(|| before_lto - usize::from(before_lto > winner)),
                selected_refs,
                stubs: variants
                    .into_iter()
                    .enumerate()
                    .filter(|(i, v)| {
                        *i != winner && (v.ty.is_some() || v.binding.definition().is_some() || !v.refs.is_empty())
                    })
                    .map(|(_, v)| (v.binding.definition().or(v.ty).expect("a stub variant is typed"), v.refs))
                    .collect(),
            },
        );
    }
    Ok(result)
}
