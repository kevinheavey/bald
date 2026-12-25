//! Script expression roots and section-relative alias edges follow the frontend.
use bald_input_types::{FileRef, InputSectionId, InputSymbolId};
use bald_resolve_types::{Definition, Resolution};
use bald_script_env::{BaseEnv, SectionRef, SymbolOrigin};
use bald_script_expr::{Expr, eval::SymbolSection};
use bald_script_name::Name;
use bald_script_sections::{Command, SecCommand, Sections};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::{Cell, RefCell};
pub mod cli;
mod conditional;

/// LLD roots every symbol its script expressions name (a `DEFINED`-guarded
/// read too) in active definitions, while GNU follows actual
/// relocations to section-relative aliases rather than rooting every RHS.
pub fn roots(
    undefined: &[Name],
    script: Option<&Sections>,
    aliases: &[(String, String)],
    resolution: &Resolution<'_>,
    lld: bool,
) -> Option<Vec<Name>> {
    if !lld {
        return None;
    }
    let mut references = Vec::new();
    if let Some(script) = script {
        for declaration in script.phdrs() {
            for e in declaration.at.iter().chain(&declaration.flags) {
                e.extraction_refs(&mut references, true);
            }
        }
        for region in script.regions() {
            region.origin.extraction_refs(&mut references, true);
            region.length.extraction_refs(&mut references, true);
        }
        for command in script.commands() {
            match command {
                Command::Assign(a) => assignment_refs(a, resolution, &mut references),
                Command::Assert(e, _) => e.extraction_refs(&mut references, true),
                Command::Output(output) => {
                    for e in output.addr.iter().chain(&output.align).chain(&output.subalign).chain(&output.at) {
                        e.extraction_refs(&mut references, true);
                    }
                    for command in &output.body {
                        match command {
                            SecCommand::Assign(a) => assignment_refs(a, resolution, &mut references),
                            SecCommand::Data(d) => d.expr.extraction_refs(&mut references, true),
                            SecCommand::Input(_) | SecCommand::Fill(_) => {}
                        }
                    }
                }
                Command::Discard(_) => {}
            }
        }
    }
    references.extend(aliases.iter().map(|(_, target)| target.as_bytes()));
    if references.is_empty() {
        None
    } else {
        Some(undefined.iter().cloned().chain(references.into_iter().map(Into::into)).collect())
    }
}

fn assignment_refs<'a>(a: &'a bald_script_expr::Assign, resolution: &Resolution<'_>, out: &mut Vec<&'a [u8]>) {
    if !a.provide || resolution.active_provide(a.name.as_bytes()) {
        a.expr.extraction_refs(out, true);
    }
}

type Value = Option<(u64, SymbolSection)>;
struct AliasEnv<'a, 'link> {
    /// Each name's last assignment, and its place among them all.
    assignments: FxHashMap<&'a [u8], (usize, &'a Expr)>,
    /// The place of the first assignment of each name that an input section
    /// defines too, if made from that definition: what it and any earlier
    /// assignment read is the input's.
    replaced: FxHashMap<&'a [u8], usize>,
    /// The place of the assignment being evaluated.
    reader: Cell<usize>,
    /// `ORIGIN()`/`LENGTH()` are known before layout (GNU ld PR 23648).
    script: &'a Sections,
    resolution: &'a Resolution<'link>,
    files: &'a [FileRef<'link>],
    memo: RefCell<FxHashMap<Vec<u8>, Value>>,
}
impl AliasEnv<'_, '_> {
    /// The input's symbol that the assignment at `reader` gets for `name`,
    /// which only a later one, or that one itself, replaces.
    fn original(&self, name: &[u8], reader: usize) -> Option<InputSymbolId> {
        self.replaced.get(name).filter(|&&first| reader <= first)?;
        original(self.resolution, name)
    }
    fn alias(&self, name: &[u8]) -> Value {
        if let Some(value) = self.memo.borrow().get(name) {
            return value.clone();
        }
        let expr = *self.assignments.get(name)?;
        // Long alias chains are walked with an explicit stack: each dependency
        // is evaluated before its user, so evaluation never recurses deeply.
        // A pending entry, made when a name is entered, bounds cycles.
        let mut stack = vec![(name, expr, false)];
        let mut refs = Vec::new();
        while let Some((current, (place, expr), entered)) = stack.pop() {
            if entered {
                let outer = self.reader.replace(place);
                let value = bald_script_expr::eval::eval_in_section(expr, self, None).ok();
                self.reader.set(outer);
                self.memo.borrow_mut().insert(current.to_vec(), value);
                continue;
            }
            if self.memo.borrow().contains_key(current) {
                continue;
            }
            self.memo.borrow_mut().insert(current.to_vec(), None);
            stack.push((current, (place, expr), true));
            refs.clear();
            expr.value_refs(&mut refs);
            for &dependency in refs.iter().rev() {
                if self.memo.borrow().contains_key(dependency)
                    || self.original(dependency, place).is_some()
                    || !self.resolution.lookup(dependency).is_some_and(|g| matches!(g.def, Definition::LinkerDefined))
                {
                    continue;
                }
                if let Some(&expr) = self.assignments.get(dependency) {
                    stack.push((dependency, expr, false));
                }
            }
        }
        self.memo.borrow().get(name).cloned().flatten()
    }
}
impl BaseEnv for AliasEnv<'_, '_> {
    fn dot(&self) -> u64 {
        0
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        match self.resolution.lookup(name)?.def {
            Definition::Section(symbol) => Some(self.files[symbol.file.index()].symbols[symbol.sym.index()].st_value),
            Definition::Absolute { value, .. } => Some(value),
            Definition::LinkerDefined => match self.original(name, self.reader.get()) {
                Some(symbol) => Some(self.files[symbol.file.index()].symbols[symbol.sym.index()].st_value),
                None => self.alias(name).map(|(value, _)| value),
            },
            Definition::Common { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::Dynamic { .. }
            | Definition::DiscardedCommon { .. } => None,
        }
    }
    fn symbol_section(&self, name: &[u8]) -> Option<SectionRef> {
        let global = self.resolution.lookup(name)?;
        match global.def {
            Definition::Section(symbol)
                if self.files[symbol.file.index()].sym_real_section(symbol.sym.index()).is_some() =>
            {
                Some(global.name().into())
            }
            Definition::LinkerDefined if self.original(name, self.reader.get()).is_some() => Some(global.name().into()),
            Definition::LinkerDefined => match self.alias(name)?.1 {
                SymbolSection::Section(owner)
                | SymbolSection::Input(owner)
                | SymbolSection::BodyDot(owner)
                | SymbolSection::DotIn(owner) => Some(owner),
                SymbolSection::Absolute | SymbolSection::Dot => None,
            },
            Definition::Section(_)
            | Definition::Absolute { .. }
            | Definition::Common { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::Dynamic { .. }
            | Definition::DiscardedCommon { .. } => None,
        }
    }
    fn symbol_provenance(&self, name: &[u8]) -> (Option<SectionRef>, SymbolOrigin) {
        let input = self.resolution.lookup(name).is_some_and(|global| {
            matches!(global.def, Definition::Section(_))
                || matches!(global.def, Definition::LinkerDefined) && self.original(name, self.reader.get()).is_some()
                || matches!(global.def, Definition::LinkerDefined)
                    && self.alias(name).is_some_and(|(_, section)| matches!(section, SymbolSection::Input(_)))
        });
        (self.symbol_section(name), if input { SymbolOrigin::Input } else { SymbolOrigin::Ordinary })
    }
    fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
        Some((0, 0))
    }
    fn region(&self, name: &[u8]) -> Option<(u64, u64)> {
        let region = self.script.regions().iter().find(|region| region.name.as_bytes() == name)?;
        let origin = bald_script_expr::eval(&region.origin, self).ok()?;
        Some((origin, bald_script_expr::eval(&region.length, self).ok()?))
    }
    fn headers_size(&self) -> u64 {
        0
    }
    fn max_page_size(&self) -> u64 {
        4096
    }
    fn common_page_size(&self) -> u64 {
        4096
    }
}

/// The sections that uses of a script's symbols keep: those of GNU's aliases,
/// and those that held a symbol whose first new value is made from the old.
pub fn edges(
    script: Option<&Sections>,
    resolution: &Resolution<'_>,
    files: &[FileRef<'_>],
) -> FxHashMap<Vec<u8>, InputSectionId> {
    let Some(script) = script else {
        return FxHashMap::default();
    };
    let mut edges = if script.lld { FxHashMap::default() } else { alias_edges(script, resolution, files) };
    if !resolution.original_script_defs.is_empty() {
        let mut assigned = FxHashSet::default();
        for assignment in script.effective_assignments() {
            let name = assignment.name.as_bytes();
            if assigned.insert(name)
                && assignment.expr.reads_value(name)
                && let Some(symbol) = original(resolution, name)
                && let Some(section) = files[symbol.file.index()].sym_real_section(symbol.sym.index())
            {
                edges.entry(name.to_vec()).or_insert(InputSectionId::new(symbol.file, section));
            }
            // Another name for such a symbol keeps the section as well.
            if !script.lld
                && let Expr::Sym(target) = &assignment.expr
                && let Some(&section) = edges.get(target.as_bytes())
            {
                edges.entry(name.to_vec()).or_insert(section);
            }
        }
    }
    edges
}

/// The definition in an input section that assignments of `name` replace.
fn original(resolution: &Resolution<'_>, name: &[u8]) -> Option<InputSymbolId> {
    match resolution.original_script_defs.get(&resolution.lookup_idx(name)?) {
        Some(&Definition::Section(symbol)) => Some(symbol),
        _ => None,
    }
}

/// GNU's script aliases are GC edges only when their typed result belongs
/// to an input section. ABSOLUTE aliases never turn an entry into a root.
fn alias_edges(
    script: &Sections,
    resolution: &Resolution<'_>,
    files: &[FileRef<'_>],
) -> FxHashMap<Vec<u8>, InputSectionId> {
    let made = script
        .effective_assignments()
        .enumerate()
        .filter(|(_, a)| resolution.lookup(&a.name).is_some_and(|g| matches!(g.def, Definition::LinkerDefined)));
    let mut assignments = FxHashMap::default();
    let mut replaced = FxHashMap::default();
    for (place, assignment) in made {
        let name = assignment.name.as_bytes();
        let first = assignments.insert(name, (place, &assignment.expr)).is_none();
        if first
            && assignment.expr.reads_value(name)
            && !resolution.original_script_defs.is_empty()
            && original(resolution, name)
                .is_some_and(|symbol| files[symbol.file.index()].sym_real_section(symbol.sym.index()).is_some())
        {
            replaced.insert(name, place);
        }
    }
    let env =
        AliasEnv { assignments, replaced, reader: Cell::new(0), script, resolution, files, memo: RefCell::default() };
    env.assignments
        .keys()
        .filter_map(|&name| {
            let (_, SymbolSection::Section(SectionRef::Name(owner)) | SymbolSection::Input(SectionRef::Name(owner))) =
                env.alias(name)?
            else {
                return None;
            };
            let symbol = match resolution.lookup(&owner)?.def {
                Definition::Section(symbol) => symbol,
                Definition::LinkerDefined => original(resolution, &owner)?,
                Definition::Absolute { .. }
                | Definition::Common { .. }
                | Definition::WeakUndef
                | Definition::DeferredUndef
                | Definition::Dynamic { .. }
                | Definition::DiscardedCommon { .. } => return None,
            };
            let section = files[symbol.file.index()].sym_real_section(symbol.sym.index())?;
            Some((name.to_vec(), InputSectionId::new(symbol.file, section)))
        })
        .collect()
}

/// GNU still publishes a --defsym alias after its unreferenced target is
/// collected: its script value becomes the absolute zero, unlike the target.
pub fn discarded_alias_values(
    resolution: &mut Resolution<'_>,
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    lld: bool,
) {
    if lld {
        return;
    }
    for &index in &resolution.defsym_aliases {
        let global = &mut resolution.globals[index.index()];
        if let Definition::Section(reference) = global.def
            && let Some(section) = files[reference.file.index()].sym_real_section(reference.sym.index())
            && discarded[reference.file.index()].as_ref().is_some_and(|bits| bits[section.index()])
        {
            global.def = Definition::Absolute { value: 0, size: 0, sym_type: 0, version_name: false };
        }
    }
}

#[derive(Default)]
pub struct ScriptReads<'a> {
    /// Read wherever the script stands: an assignment, a data command, an address.
    always: Vec<&'a [u8]>,
    /// Read by a `PROVIDE(name = ...)`, which only counts once that
    /// `PROVIDE` is itself taken up.
    pub provides: Vec<(&'a [u8], Vec<&'a [u8]>)>,
    source_always: usize,
    refinable: Option<&'a Sections>,
}

/// The names a script's expressions read, apart by whether a `PROVIDE`'s
/// expression reads them. `DEFINED()` is not a read.
pub fn script_reads(sections: &Sections) -> ScriptReads<'_> {
    collect_reads(sections, None)
}

impl<'a> ScriptReads<'a> {
    pub fn always(&self) -> &[&'a [u8]] {
        &self.always
    }
    /// The names of `provides`.
    pub fn provided(&self) -> FxHashSet<&'a [u8]> {
        self.provides.iter().map(|&(name, _)| name).collect()
    }
    pub fn into_always(self) -> Vec<&'a [u8]> {
        self.always
    }
    pub fn extend_always(&mut self, names: impl IntoIterator<Item = &'a [u8]>) {
        self.always.extend(names);
    }
    /// Refine only definitely absent input names, preserving caller-added roots.
    /// The caller must exclude names a later linker phase could still define.
    pub fn without_absent(&self, absent: &dyn Fn(&[u8]) -> bool) -> Option<Self> {
        let sections = self.refinable?;
        if self.provides.is_empty() {
            return None;
        }
        let changed = std::cell::Cell::new(false);
        let observe = |name: &[u8]| {
            let absent = absent(name);
            changed.set(changed.get() || absent);
            absent
        };
        let mut reads = collect_reads(sections, Some(&observe));
        if !changed.get() {
            return None;
        }
        reads.always.extend_from_slice(&self.always[self.source_always..]);
        Some(reads)
    }
}

fn collect_reads<'a>(sections: &'a Sections, absent: conditional::Absent<'_>) -> ScriptReads<'a> {
    fn assignment<'a>(
        lld: bool,
        a: &'a bald_script_expr::Assign,
        reads: &mut ScriptReads<'a>,
        provided: &mut FxHashSet<&'a [u8]>,
        selected: &Option<conditional::Reads<'a, '_>>,
    ) {
        if a.provide && !a.is_dot() {
            // GNU takes the first PROVIDE of a demanded name. Later
            // alternatives never evaluate their operands or create demand.
            if !lld && !provided.insert(a.name.as_bytes()) {
                return;
            }
            let mut read = Vec::new();
            conditional::collect(&a.expr, lld, selected, &mut read);
            reads.provides.push((a.name.as_bytes(), read));
        } else {
            conditional::collect(&a.expr, lld, selected, &mut reads.always);
        }
    }
    let mut reads = ScriptReads::default();
    let mut selected = conditional::Reads::new(sections, absent);
    let mut provided = FxHashSet::default();
    // LLD evaluates PHDR AT after script symbols exist; FLAGS is an earlier
    // parser-time expression and must not activate otherwise-unused PROVIDEs.
    for declaration in sections.phdrs() {
        if let Some(expression) = &declaration.at {
            conditional::collect(expression, sections.lld, &selected, &mut reads.always);
        }
    }
    for command in sections.commands().iter() {
        match command {
            Command::Assign(a) => {
                assignment(sections.lld, a, &mut reads, &mut provided, &selected);
                if let Some(selected) = &mut selected {
                    selected.observe(a);
                }
            }
            Command::Assert(e, _) => conditional::collect(e, sections.lld, &selected, &mut reads.always),
            Command::Output(os) => {
                let exprs = [&os.addr, &os.align, &os.subalign, &os.at];
                for e in exprs.into_iter().flatten() {
                    conditional::collect(e, sections.lld, &selected, &mut reads.always);
                }
                for c in &os.body {
                    match c {
                        SecCommand::Assign(a) => {
                            assignment(sections.lld, a, &mut reads, &mut provided, &selected);
                            // Conditional and reordered descriptions may never
                            // contribute this definition to GNU's script walk.
                            if let Some(selected) = &mut selected
                                && os.only_if_write.is_none()
                                && !os.overwrite
                                && !os.ordering_fragment
                                && os.overlay.is_none()
                                && !os.class_reference
                                && !os.special
                            {
                                selected.observe(a);
                            }
                        }
                        SecCommand::Data(d) => {
                            conditional::collect(&d.expr, sections.lld, &selected, &mut reads.always)
                        }
                        SecCommand::Input(_) | SecCommand::Fill(_) => {}
                    }
                }
            }
            Command::Discard(_) => {}
        }
    }
    reads.refinable = selected.as_ref().is_some_and(|selected| selected.unknown_defined.get()).then_some(sections);
    reads.source_always = reads.always.len();
    reads
}
