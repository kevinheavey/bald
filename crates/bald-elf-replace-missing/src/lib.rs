//! What an edit's changed objects stop defining, newly use, or move to
//! another changed object's copy.
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_types::{SHN_UNDEF, STB_GLOBAL, STB_LOCAL, STB_WEAK};
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A reference to the TLS runtime that no relocation of the object uses.
pub fn tls_runtime(par: &bald_par::Par, image: &Image<'_>, object: &Object<'_>, index: usize) -> bool {
    matches!(object.symbol_name(index), b"__tls_get_addr" | b"_GLOBAL_OFFSET_TABLE_")
        && !(0..object.elf.sections.len()).any(|section| {
            (object.applied_relocations_of(par, section, image.tls_calls).iter()).any(|r| r.sym as usize == index)
        })
}
/// The names that go, those newly used, and those that move to another
/// changed object's copy.
pub type Missing = (Vec<Vec<u8>>, Vec<(Vec<u8>, bool)>, Vec<Vec<u8>>);
pub fn missing<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'a>],
    reach: &mut Reach<'a>,
    asked: &FxHashSet<Vec<u8>>,
) -> Missing {
    reach.extend(par, image, changed);
    let defined = &reach.defined;
    let mut dropped: Vec<Vec<u8>> = (changed.iter())
        .flat_map(|c| c.old.globals.keys())
        .filter(|name| !defined.contains(name.as_slice()))
        .cloned()
        .collect();
    dropped.sort_unstable();
    dropped.dedup();
    let names: FxHashSet<_> =
        reach.references.keys().copied().filter(|name| !defined.contains(name) && !asked.contains(*name)).collect();
    let globals = image.globals(par, &names);
    let imports = image.imports(par, &names);
    let mut needed: Vec<_> = names
        .into_iter()
        .filter_map(|name| {
            let weak = reach.references[name];
            ((dropped.binary_search_by(|old| old.as_slice().cmp(name)).is_ok() || !globals.contains_key(name))
                && imports.get(name).is_none_or(|import| import.weak && !weak))
            .then(|| (name.to_vec(), weak))
        })
        .collect();
    needed.sort_unstable();
    // A name whose old owner stops defining it, while another changed object
    // still has a weak or unique copy, goes to the first copy in the link's
    // order: an unchanged object's copy, which the image lacks, may come
    // before the changed one. A strong definition wins over every copy.
    let mut moved = Vec::new();
    for c in changed {
        let names = c.old.globals.keys().filter(|name| {
            let name = name.as_slice();
            defined.contains(name) && !reach.strong.contains(name) && !asked.contains(name)
        });
        let names: Vec<&Vec<u8>> = names.collect();
        if names.is_empty() {
            continue;
        }
        let own: FxHashSet<&[u8]> = (c.object.symbols.iter().enumerate())
            .filter(|(_, symbol)| symbol.binding() != STB_LOCAL && symbol.in_section())
            .map(|(i, _)| c.object.symbol_name(i))
            .collect();
        moved.extend(names.into_iter().filter(|name| !own.contains(name.as_slice())).cloned());
    }
    moved.sort_unstable();
    moved.dedup();
    (dropped, needed, moved)
}
/// Definitions and references accumulate as `complete` appends objects and
/// reaches more sections of objects already in the image.
#[derive(Default)]
pub struct Reach<'a> {
    read: usize,
    defined: FxHashSet<&'a [u8]>,
    /// Those of `defined` a changed object defines strongly.
    strong: FxHashSet<&'a [u8]>,
    references: FxHashMap<&'a [u8], bool>,
    /// The globals present objects define in sections the image lacks.
    definers: FxHashMap<&'a [u8], Vec<(usize, usize)>>,
    roots: Vec<Vec<usize>>,
    live: Vec<Vec<bool>>,
}

/// A strong definition outside a COMDAT group wins over every weak copy:
/// group copies are chosen before symbols, whatever their binding.
fn strong_definition(object: &Object<'_>, symbol: &bald_elf_replace_elf::Symbol) -> bool {
    symbol.binding() == STB_GLOBAL && object.group_of.get(symbol.shndx as usize).copied().flatten().is_none()
}

fn present(c: &Changed<'_>, section: usize) -> bool {
    c.old.present.as_ref().is_some_and(|p| p.contains_key(&section))
}

impl<'a> Reach<'a> {
    fn reference(&mut self, name: &'a [u8], weak: bool, queue: &mut Vec<&'a [u8]>) {
        self.references.entry(name).and_modify(|weak_only| *weak_only &= weak).or_insert_with(|| {
            queue.push(name);
            weak
        });
    }

    fn extend(&mut self, par: &bald_par::Par, image: &Image<'_>, changed: &[Changed<'a>]) {
        let start = std::mem::replace(&mut self.read, changed.len());
        self.roots.resize(changed.len(), Vec::new());
        self.live.resize(changed.len(), Vec::new());
        let mut queue = Vec::new();
        for c in changed[start..].iter().filter(|c| c.old.present.is_none()) {
            for (i, symbol) in c.object.symbols.iter().enumerate() {
                if symbol.binding() == STB_LOCAL {
                    continue;
                }
                let name = c.object.symbol_name(i);
                if symbol.in_section() {
                    self.defined.insert(name);
                    if strong_definition(&c.object, symbol) {
                        self.strong.insert(name);
                    }
                } else if symbol.shndx == u32::from(SHN_UNDEF)
                    && !name.is_empty()
                    && !tls_runtime(par, image, &c.object, i)
                {
                    self.reference(name, symbol.binding() == STB_WEAK, &mut queue);
                }
            }
        }
        type Read<'a> = (usize, Vec<&'a [u8]>, Vec<&'a [u8]>, Vec<(&'a [u8], usize)>);
        let read: Vec<Read<'a>> = (par.iter(&changed[start..]).enumerate())
            .filter(|(_, c)| c.old.present.is_some())
            .map(|(at, c)| {
                let (mut defines, mut strong, mut absent) = (Vec::new(), Vec::new(), Vec::new());
                for (i, symbol) in c.object.symbols.iter().enumerate() {
                    if symbol.binding() == STB_LOCAL || !symbol.in_section() {
                        continue;
                    }
                    let name = c.object.symbol_name(i);
                    defines.push(name);
                    if strong_definition(&c.object, symbol) {
                        strong.push(name);
                    }
                    if !present(c, symbol.shndx as usize) {
                        absent.push((name, symbol.shndx as usize));
                    }
                }
                (start + at, defines, strong, absent)
            })
            .collect();
        let mut grown = Vec::new();
        for (at, defines, strong, absent) in read {
            self.defined.extend(defines);
            self.strong.extend(strong);
            for (name, section) in absent {
                self.definers.entry(name).or_default().push((at, section));
                if self.references.contains_key(name) && !self.roots[at].contains(&section) {
                    self.roots[at].push(section);
                    grown.push(at);
                }
            }
        }
        self.walk(par, image, changed, queue, grown);
    }

    fn walk(
        &mut self,
        par: &bald_par::Par,
        image: &Image<'_>,
        changed: &[Changed<'a>],
        mut queue: Vec<&'a [u8]>,
        mut grown: Vec<usize>,
    ) {
        loop {
            for name in queue.drain(..) {
                for &(at, section) in self.definers.get(name).into_iter().flatten() {
                    if !self.roots[at].contains(&section) {
                        self.roots[at].push(section);
                        grown.push(at);
                    }
                }
            }
            grown.sort_unstable();
            grown.dedup();
            if grown.is_empty() {
                return;
            }
            let roots = &self.roots;
            let walked: Vec<_> = (par.iter(&grown))
                .map_par(|par, &at| {
                    let c = &changed[at];
                    let object = &c.object;
                    let mut sorted = roots[at].clone();
                    sorted.sort_unstable();
                    let live = bald_elf_replace_live::live(par, object, sorted, &|i| present(c, i), &|_| true);
                    let mut found = Vec::new();
                    for section in (0..live.len()).filter(|&i| live[i] && self.live[at].get(i) != Some(&true)) {
                        for rela in object.applied_relocations_of(par, section, image.tls_calls) {
                            let index = rela.sym as usize;
                            let Some(symbol) = object.symbols.get(index) else {
                                continue;
                            };
                            let name = object.symbol_name(index);
                            if symbol.binding() != STB_LOCAL && symbol.shndx == u32::from(SHN_UNDEF) && !name.is_empty()
                            {
                                found.push((name, symbol.binding() == STB_WEAK));
                            }
                        }
                    }
                    (at, live, found)
                })
                .collect();
            grown.clear();
            for (at, live, found) in walked {
                self.live[at] = live;
                for (name, weak) in found {
                    self.reference(name, weak, &mut queue);
                }
            }
        }
    }
}
