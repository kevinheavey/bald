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
}
impl Binding {
    fn definition(self) -> Option<Ref> {
        match self {
            Self::Defined(r) => Some(r),
            Self::Declared | Self::Called => None,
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
        new_symbol.name,
        member(&objects[old.0].name),
        member(&objects[new.0].name)
    );
    if !opts.no_inhibit_exec {
        return Err(bald_error::resolution(message));
    }
    warnings.push(message);
    Ok(true)
}

/// Where wasm-ld meets the IR definition of a name: before that object.
pub type BitcodePosition<'a> = &'a dyn Fn(&str) -> Option<usize>;

pub fn analyze(
    objects: &[Object],
    active: &[bool],
    opts: &crate::Options,
    warnings: &mut Vec<String>,
    suspensions: &[(usize, usize, usize)],
    (bitcode_position, generated): (BitcodePosition<'_>, &[usize]),
) -> Result<BTreeMap<String, Resolution>> {
    let mut first_definitions = HashMap::new();
    let mut candidates = hashbrown::HashSet::new();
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
            && let Some(at) = refs.iter().position(|&(oi, si)| generated.contains(&oi) && !objects[oi].symbols[si].undefined())
        {
            let r = refs.remove(at);
            let at = refs.iter().position(|&(oi, _)| oi >= position && !generated.contains(&oi)).unwrap_or(refs.len());
            refs.insert(at, r);
            ir = Some(r);
        }
        let mut variants: Vec<Variant> = Vec::new();
        let mut primary = 0;
        let mut ir_variant = None;
        for r in refs {
            let symbol = &objects[r.0].symbols[r.1];
            let ty = r;
            let direct = objects[r.0].is_called_directly(r.1);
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
                    } else if direct {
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
                    } else if let Some(index) =
                        variants.iter().position(|v| v.ty.is_some_and(|v| same_function_type(objects, v, ty).unwrap_or(false)))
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
                    if let Some(index) =
                        variants.iter().position(|v| v.ty.is_some_and(|v| same_function_type(objects, v, ty).unwrap_or(false)))
                    {
                        target = index;
                        let existing = variants[primary].binding.definition();
                        if !prevails(existing) && replace(objects, existing, r, opts, warnings)? {
                            variants[target].binding = Binding::Defined(r);
                        }
                    } else {
                        target = variants.len();
                        variants.push(Variant { ty: Some(ty), binding: Binding::Defined(r), refs: vec![] });
                    }
                    primary = target;
                } else if !prevails(p.binding.definition()) && replace(objects, p.binding.definition(), r, opts, warnings)? {
                    variants[target].binding = Binding::Defined(r);
                    variants[target].ty = Some(ty);
                }
                variants[target].refs.push(r);
            }
        }
        let before_lto = primary;
        // LTO's definition replaces the IR one if the type it took agrees;
        // otherwise that symbol is left undefined and the compiled one is a variant.
        if let (Some(g), Some(held)) = (ir, ir_variant) {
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
                    primary = target;
                }
                _ => variants[held].ty = Some(g),
            }
        }
        let winner = variants.iter().position(|v| v.binding.definition().is_some()).expect("group has definitions");
        let selected_refs = std::mem::take(&mut variants[winner].refs);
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
                    .filter(|(i, _)| *i != winner)
                    .map(|(_, v)| (v.binding.definition().or(v.ty).expect("a stub variant is typed"), v.refs))
                    .collect(),
            },
        );
    }
    Ok(result)
}
