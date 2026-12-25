//! Which sections others reach: each one's relocations are read once, when
//! it is first reached, and each name is resolved for its first reference.
use crate::gc::Bindings;
use anyhow::{Context as _, Result, bail};
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_par::{Mutex, Once, Par, Scope};
use bald_pe_comdat::Comdat;
use bald_pe_externals::referred::{Referred, note};
use bald_pe_names::names::NONE;
use bald_pe_write_types::InputSectionRef;
use rayon::iter::ParallelIterator as _;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// A worker with this many sections to visit leaves half to others, those it
/// reached first: they lead to more.
const SPLIT: usize = 32;

pub(crate) struct Walk<'r, 'a, 'i> {
    objects: &'r [CoffObject<'a>],
    kept: &'r [Vec<bool>],
    roles: &'r [Vec<Option<Comdat>>],
    bindings: &'r Bindings<'a, 'i>,
    /// By object and section: those reached.
    reached: Vec<Vec<AtomicBool>>,
    /// Each object's associative sections, with what they go with, by that.
    children: Vec<Vec<(u32, u32)>>,
    /// By name ID: those a reached section referred to.
    names: Vec<AtomicBool>,
    /// The same by symbol, of an object whose symbols have no IDs.
    symbols: Vec<Once<Vec<AtomicBool>>>,
    referred: Referred,
    /// The first bad section reached, in input order.
    error: Mutex<Option<(InputSectionRef, anyhow::Error)>>,
}

/// Set a flag: whether it was not set before.
fn set(flag: &AtomicBool) -> bool {
    // Most are set already: do not take the line for those.
    !flag.load(Relaxed) && !flag.swap(true, Relaxed)
}

fn unset(count: usize) -> Vec<AtomicBool> {
    (0..count).map(|_| AtomicBool::new(false)).collect()
}

impl<'r, 'a, 'i> Walk<'r, 'a, 'i> {
    pub(crate) fn new(
        par: &Par,
        objects: &'r [CoffObject<'a>],
        kept: &'r [Vec<bool>],
        roles: &'r [Vec<Option<Comdat>>],
        bindings: &'r Bindings<'a, 'i>,
        names: usize,
    ) -> Self {
        let rows: Vec<_> = par
            .into_iter(0..objects.len())
            .map(|oi| {
                let kept = (0u32..).zip(&kept[oi]).filter(|(_, kept)| **kept);
                let mut children: Vec<(u32, u32)> = kept
                    .filter_map(|(child, _)| match roles[oi][child as usize] {
                        Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => {
                            Some((parent.index() as u32, child))
                        }
                        _ => None,
                    })
                    .collect();
                children.sort_unstable();
                (unset(roles[oi].len()), children)
            })
            .collect();
        let (reached, children) = rows.into_iter().unzip();
        let names = par.into_iter(0..names).map(|_| AtomicBool::new(false)).collect();
        let symbols = objects.iter().map(|_| Once::new()).collect();
        let referred = Referred::new(par, objects.len(), |object| objects[object].symbols.len());
        Self { objects, kept, roles, bindings, reached, children, names, symbols, referred, error: Mutex::new(None) }
    }

    /// Reach `target`: whether nothing had before.
    pub(crate) fn reach(&self, target: InputSectionRef) -> bool {
        set(&self.reached[target.object().index()][target.section().index()])
    }

    pub(crate) fn is_reached(&self, section: InputSectionRef) -> bool {
        self.reached[section.object().index()][section.section().index()].load(Relaxed)
    }

    /// What was reached, and the symbols that those sections refer to.
    pub(crate) fn finish(self) -> (Vec<Vec<AtomicBool>>, Referred) {
        (self.reached, self.referred)
    }

    /// Reach what the sections in `work`, each reached, lead to.
    pub(crate) fn run(&self, par: &Par, work: &[InputSectionRef]) -> Result<()> {
        par.scope(|_, scope| {
            for work in work.chunks(SPLIT) {
                scope.spawn(move |_, scope| self.visit(scope, work.to_vec()));
            }
        });
        self.error.with(Option::take).map_or(Ok(()), |(_, error)| Err(error))
    }

    fn visit<'s>(&'s self, scope: Scope<'_, 's>, mut stack: Vec<InputSectionRef>)
    where
        'r: 's,
    {
        while let Some(section) = stack.pop() {
            if let Err(error) = self.section(section, &mut stack) {
                let object = &self.objects[section.object().index()];
                self.error.with(|first| {
                    if first.as_ref().is_none_or(|(before, _)| section < *before) {
                        *first = Some((section, error.context(object.name.clone())));
                    }
                });
            }
            if stack.len() >= SPLIT {
                let rest: Vec<_> = stack.drain(..SPLIT / 2).collect();
                scope.spawn(move |_, scope| self.visit(scope, rest));
            }
        }
    }

    /// Push the sections that `section` is the first to reach.
    fn section(&self, section: InputSectionRef, stack: &mut Vec<InputSectionRef>) -> Result<()> {
        let (oi, si) = (section.object().index(), section.section().index());
        let object = &self.objects[oi];
        let ids = self.bindings.symbol_ids.get(oi).copied().flatten();
        let mut push = |target: InputSectionRef| {
            if self.reach(target) {
                stack.push(target);
            }
        };
        let referred = self.referred.of(oi);
        // It will have no address, and something may refer to it.
        if object.is_droppable_section(si) {
            self.referred.note_loose(oi);
        }
        for relocation in object.relocs(si) {
            let index = relocation.symbol.index();
            note(referred, index);
            if let Some(&id) = ids.and_then(|ids| ids.get(index))
                && id != NONE
            {
                if set(&self.names[id as usize]) {
                    let name = || object.symbol_name(&object.symbols.at(index));
                    self.bindings.resolve_at(Some(id as usize), name).into_iter().for_each(&mut push);
                }
                continue;
            }
            let Some(symbol) = object.symbols.get(index) else {
                bail!("COFF relocation symbol is outside the symbol table");
            };
            if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
                if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
                    self.referred.note_loose(oi);
                }
                if set(&self.symbols[oi].get_or_init(|| unset(object.symbols.len()))[index]) {
                    self.bindings.resolve(object.symbol_name(&symbol)).into_iter().for_each(&mut push);
                }
                continue;
            }
            let target = symbol.section_number as usize - 1;
            if *self.kept[oi].get(target).context("COFF relocation target names a missing input section")? {
                push(InputSectionRef::from_indices_unchecked(oi, target));
            } else {
                self.referred.note_loose(oi);
                if let Some(Comdat::Leader { key, .. }) = &self.roles[oi][target] {
                    self.bindings.resolve(key.name(object)).into_iter().for_each(&mut push);
                }
            }
        }
        let children = &self.children[oi];
        let of = children.partition_point(|&(parent, _)| (parent as usize) < si);
        let own = children[of..].iter().take_while(|&&(parent, _)| parent as usize == si);
        own.for_each(|&(_, child)| push(InputSectionRef::from_indices_unchecked(oi, child as usize)));
        Ok(())
    }
}
