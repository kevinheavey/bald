//! Which sections others reach: each one's relocations are read once, when
//! it is first reached, and each name is resolved for its first reference.
use anyhow::{Result, bail};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, Symbol};
use bald_par::{Mutex, Once, Par, Scope};
use bald_pe_comdat::Comdat;
use bald_pe_externals::referred::{Referred, note};
use bald_pe_gc_bindings::Bindings;
use bald_pe_names::names::NONE;
use bald_pe_write_types::InputSectionRef;
use rayon::iter::ParallelIterator as _;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering::Relaxed};

/// A worker with this many sections to visit leaves half to others, those it
/// reached first: they lead to more.
const SPLIT: usize = 32;

/// What the walk reads.
#[derive(Clone, Copy)]
pub(crate) struct Graph<'r, 'a, 'i> {
    objects: &'r [CoffObject<'a>],
    kept: &'r [Vec<bool>],
    roles: &'r [Vec<Option<Comdat>>],
    bindings: &'r Bindings<'a, 'i>,
}

/// What workers share, seen from a section of one object. Of those that set a
/// mark, the first alone hears that it was not set.
pub(crate) trait Marks {
    fn reach(&mut self, target: InputSectionRef) -> bool;
    /// Refer to the name with this ID.
    fn name(&mut self, id: u32) -> bool;
    /// Refer to the name of this symbol, which has no ID.
    fn symbol(&mut self, index: usize) -> bool;
    /// Tell that a section reached refers to this symbol.
    fn note(&mut self, index: usize);
    /// Tell that one may refer to a local symbol without an address.
    fn note_loose(&mut self);
}

/// A worker's part in the walk.
trait Worker {
    /// Push the sections that `section` is the first to reach.
    fn expand(&mut self, section: InputSectionRef, stack: &mut Vec<InputSectionRef>);
    /// Leave sections to others.
    fn spawn(&mut self, work: Vec<InputSectionRef>);
}

/// Expand the sections of `stack` and all that they lead to, or leave them to others.
fn visit(worker: &mut impl Worker, mut stack: Vec<InputSectionRef>) {
    while let Some(section) = stack.pop() {
        worker.expand(section, &mut stack);
        if stack.len() >= SPLIT {
            let rest = stack.split_off(SPLIT / 2);
            worker.spawn(std::mem::replace(&mut stack, rest));
        }
    }
}

/// Push `target` if there is one that nothing had reached.
#[inline(always)]
fn push(marks: &mut impl Marks, stack: &mut Vec<InputSectionRef>, target: Option<InputSectionRef>) {
    if let Some(target) = target
        && marks.reach(target)
    {
        stack.push(target);
    }
}

#[inline(always)]
fn symbol(object: &CoffObject<'_>, index: usize) -> Option<Symbol> {
    object.symbols.get_inline(index)
}

/// The ID of the name of an object's symbol, if it has one.
#[inline(always)]
fn id(ids: Option<&[u32]>, index: usize) -> Option<u32> {
    match ids {
        Some(ids) if index < ids.len() && ids[index] != NONE => Some(ids[index]),
        _ => None,
    }
}

/// Where the name of the symbol at `index` leads, which has this ID.
#[inline(always)]
fn by_id(bindings: &Bindings<'_, '_>, id: u32, object: &CoffObject<'_>, index: usize) -> Option<InputSectionRef> {
    bindings.resolve_at(Some(id as usize), || object.symbol_name(&object.symbols.at(index)))
}

/// The name of the COMDAT that a section with this role leads.
#[inline(always)]
fn led<'n>(role: &Option<Comdat>, object: &'n CoffObject<'_>) -> Option<&'n [u8]> {
    match role {
        Some(Comdat::Leader { key, .. }) => Some(key.name(object)),
        _ => None,
    }
}

impl Graph<'_, '_, '_> {
    /// Push the sections that a relocation for the symbol at `index` of
    /// `object`, the one at `oi`, is the first to reach.
    #[inline(always)]
    fn follow(
        &self,
        oi: usize,
        object: &CoffObject<'_>,
        ids: Option<&[u32]>,
        index: usize,
        marks: &mut impl Marks,
        stack: &mut Vec<InputSectionRef>,
    ) -> Result<()> {
        marks.note(index);
        if let Some(id) = id(ids, index) {
            if marks.name(id) {
                push(marks, stack, by_id(self.bindings, id, object, index));
            }
            return Ok(());
        }
        let Some(symbol) = symbol(object, index) else {
            bail!("COFF relocation symbol is outside the symbol table");
        };
        let external = symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL;
        if external || symbol.section_number <= 0 {
            if !external {
                marks.note_loose();
            }
            if marks.symbol(index) {
                push(marks, stack, self.bindings.resolve(object.symbol_name(&symbol)));
            }
            return Ok(());
        }
        let target = symbol.section_number as usize - 1;
        let Some(&kept) = self.kept[oi].get(target) else {
            bail!("COFF relocation target names a missing input section");
        };
        if kept {
            push(marks, stack, Some(InputSectionRef::from_indices_unchecked(oi, target)));
            return Ok(());
        }
        marks.note_loose();
        if let Some(name) = led(&self.roles[oi][target], object) {
            push(marks, stack, self.bindings.resolve(name));
        }
        Ok(())
    }

    /// Push the sections that `section` is the first to reach. `referred` are
    /// the symbols of its relocations, and `children` its object's
    /// associative sections, with what they go with, by that.
    #[inline(always)]
    fn expand(
        &self,
        section: InputSectionRef,
        referred: impl Iterator<Item = usize>,
        children: &[(u32, u32)],
        marks: &mut impl Marks,
        stack: &mut Vec<InputSectionRef>,
    ) -> Result<()> {
        let (oi, si) = (section.object().index(), section.section().index());
        let object = &self.objects[oi];
        let ids = self.bindings.symbol_ids.get(oi).copied().flatten();
        // It will have no address, and something may refer to it.
        if object.is_droppable_section(si) {
            marks.note_loose();
        }
        for index in referred {
            self.follow(oi, object, ids, index, marks, stack)?;
        }
        let mut at = children.partition_point(|&(parent, _)| (parent as usize) < si);
        while let Some(&(parent, child)) = children.get(at)
            && parent as usize == si
        {
            push(marks, stack, Some(InputSectionRef::from_indices_unchecked(oi, child as usize)));
            at += 1;
        }
        Ok(())
    }
}

pub(crate) struct Walk<'r, 'a, 'i> {
    graph: Graph<'r, 'a, 'i>,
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

/// The marks of a [`Walk`] as a section of the object at `oi` sees them.
struct Shared<'w, 'r, 'a, 'i> {
    walk: &'w Walk<'r, 'a, 'i>,
    oi: usize,
    referred: &'w [AtomicU8],
}

impl Marks for Shared<'_, '_, '_, '_> {
    #[inline(always)]
    fn reach(&mut self, target: InputSectionRef) -> bool {
        self.walk.reach(target)
    }
    #[inline(always)]
    fn name(&mut self, id: u32) -> bool {
        set(&self.walk.names[id as usize])
    }
    #[inline(always)]
    fn symbol(&mut self, index: usize) -> bool {
        let count = || unset(self.walk.graph.objects[self.oi].symbols.len());
        set(&self.walk.symbols[self.oi].get_or_init(count)[index])
    }
    #[inline(always)]
    fn note(&mut self, index: usize) {
        note(self.referred, index);
    }
    #[inline(always)]
    fn note_loose(&mut self) {
        self.walk.referred.note_loose(self.oi);
    }
}

/// A worker of the scope that [`Walk::run`] opens.
struct Spawner<'b, 's, 'r, 'a, 'i> {
    walk: &'s Walk<'r, 'a, 'i>,
    scope: Scope<'b, 's>,
}

impl<'s, 'r: 's, 'a: 's, 'i: 's> Worker for Spawner<'_, 's, 'r, 'a, 'i> {
    #[inline(always)]
    fn expand(&mut self, section: InputSectionRef, stack: &mut Vec<InputSectionRef>) {
        self.walk.take(section, stack);
    }
    fn spawn(&mut self, work: Vec<InputSectionRef>) {
        let walk = self.walk;
        self.scope.spawn(move |_, scope| visit(&mut Spawner { walk, scope }, work));
    }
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
            .map(|oi| (unset(roles[oi].len()), children(&kept[oi], &roles[oi])))
            .collect();
        let (reached, children) = rows.into_iter().unzip();
        let names = par.into_iter(0..names).map(|_| AtomicBool::new(false)).collect();
        let symbols = objects.iter().map(|_| Once::new()).collect();
        let referred = Referred::new(par, objects.len(), |object| objects[object].symbols.len());
        let graph = Graph { objects, kept, roles, bindings };
        Self { graph, reached, children, names, symbols, referred, error: Mutex::new(None) }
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
                scope.spawn(move |_, scope| visit(&mut Spawner { walk: self, scope }, work.to_vec()));
            }
        });
        self.error.with(Option::take).map_or(Ok(()), |(_, error)| Err(error))
    }

    /// Push what `section` is the first to reach, and keep its error if it is the first in input order.
    fn take(&self, section: InputSectionRef, stack: &mut Vec<InputSectionRef>) {
        let oi = section.object().index();
        let object = &self.graph.objects[oi];
        let mut marks = Shared { walk: self, oi, referred: self.referred.of(oi) };
        let referred = object.relocs(section.section().index()).map(|relocation| relocation.symbol.index());
        if let Err(error) = self.graph.expand(section, referred, &self.children[oi], &mut marks, stack) {
            self.error.with(|first| {
                if first.as_ref().is_none_or(|(before, _)| section < *before) {
                    *first = Some((section, error.context(object.name.clone())));
                }
            });
        }
    }
}

/// An object's associative sections that selection kept, with what they go with, by that.
fn children(kept: &[bool], roles: &[Option<Comdat>]) -> Vec<(u32, u32)> {
    let mut children = Vec::new();
    for (child, role) in roles.iter().enumerate() {
        if let Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) = role
            && kept[child]
        {
            children.push((parent.index() as u32, child as u32));
        }
    }
    children.sort_unstable();
    children
}
