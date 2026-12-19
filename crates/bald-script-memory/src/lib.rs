//! Demand-driven evaluation of constant MEMORY dependencies.
mod fold;
use anyhow::{Result, anyhow, bail};
use bald_script_env::BaseEnv;
use bald_script_expr::{ConstEnv, Expr};
use bald_script_sections::{Command, SecCommand, Sections};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::{Cell, RefCell};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node<'a> {
    /// A symbol's assignment, by its position among that name's assignments.
    Symbol(&'a [u8], usize),
    Origin(usize),
    Length(usize),
}
struct MemoryEnv<'a> {
    sections: &'a Sections,
    constants: ConstEnv,
    headers_used: &'a Cell<bool>,
    headers_size: u64,
    symbols: &'a dyn Fn(&[u8]) -> Option<u64>,
    definitions: &'a dyn Fn(&[u8]) -> bool,
    /// Each assignment's command index, expression and PROVIDE flag.
    assignments: FxHashMap<&'a [u8], Vec<(usize, &'a Expr, bool)>>,
    evaluating: Cell<Option<(&'a [u8], usize)>>,
    values: RefCell<FxHashMap<Node<'a>, u64>>,
    active: RefCell<FxHashSet<Node<'a>>>,
    failure: RefCell<Option<String>>,
    current: Cell<usize>,
    last_region: Cell<usize>,
    symbol_position: Cell<Option<usize>>,
    implicit_align: Cell<bool>,
    cursor: u64,
    invalid_symbols: RefCell<FxHashSet<&'a [u8]>>,
}
impl<'a> MemoryEnv<'a> {
    fn value(&self, node: Node<'a>) -> Result<u64> {
        if let Some(&value) = self.values.borrow().get(&node) {
            if let Node::Symbol(name, _) = node
                && !self.sections.lld
                && self.invalid_symbols.borrow().contains(name)
            {
                self.implicit_align.set(true);
            }
            return Ok(value);
        }
        if self.active.borrow().len() >= 256 {
            bail!("cyclic or excessively deep MEMORY expression dependency");
        }
        let expression = match node {
            Node::Symbol(name, ordinal) => self.assignments[name].get(ordinal).map(|&(_, expression, _)| expression),
            Node::Origin(index) => Some(&self.sections.regions()[index].origin),
            Node::Length(index) => Some(&self.sections.regions()[index].length),
        };
        // Literals cannot recurse or read the environment. Keep memoization
        // and the depth check, but skip cycle-set insertion and expression eval.
        if let Some(Expr::Num(value)) = expression {
            self.values.borrow_mut().insert(node, *value);
            return Ok(*value);
        }
        if !self.active.borrow_mut().insert(node) {
            bail!("cyclic or excessively deep MEMORY expression dependency");
        }
        let previous = self.symbol_position.get();
        let frame = if let Node::Symbol(name, ordinal) = node { Some((name, ordinal)) } else { None };
        let previous_frame = self.evaluating.replace(frame);
        if let Some((name, ordinal)) = frame {
            self.symbol_position.set(Some(self.assignments[name][ordinal].0));
        }
        let previous_align = self.implicit_align.replace(false);
        let mut result = expression
            .ok_or_else(|| bald_error::resolution("undefined symbol in MEMORY expression"))
            .and_then(|expression| fold::evaluate(expression, self, matches!(node, Node::Symbol(..)), self.cursor));
        self.symbol_position.set(previous);
        self.evaluating.set(previous_frame);
        self.active.borrow_mut().remove(&node);
        let invalid = self.implicit_align.replace(previous_align);
        if invalid && self.sections.lld {
            result = Err(anyhow!("location counter is unavailable in MEMORY expressions"));
        } else if invalid {
            match node {
                Node::Symbol(name, _) => {
                    self.invalid_symbols.borrow_mut().insert(name);
                    self.implicit_align.set(true);
                }
                Node::Origin(index) | Node::Length(index) if result.is_ok() => {
                    let origin = matches!(node, Node::Origin(_));
                    self.sections
                        .lazy_warnings
                        .invalid_memory_field(self.sections.regions()[index].name.as_bytes(), origin);
                    result = Ok(if origin { 0 } else { u64::MAX });
                }
                Node::Origin(_) | Node::Length(_) => {}
            }
        }
        if let Ok(value) = result {
            self.values.borrow_mut().insert(node, value);
        }
        result
    }
    fn query(&self, node: Node<'a>) -> Option<u64> {
        self.value(node)
            .map_err(|error| {
                self.failure.borrow_mut().get_or_insert_with(|| error.to_string());
            })
            .ok()
    }
    fn region_node<const ORIGIN: bool>(&self, name: &[u8]) -> Option<u64> {
        let name = self.sections.region_of(name);
        let regions = self.sections.regions();
        // Keep short searches direct; cache the index of longer lookups.
        // Values and forward-reference defaults still depend on current.
        let prefix = regions.len().min(4);
        let index = if let Some(index) = regions[..prefix].iter().position(|r| r.name == name) {
            index
        } else {
            let last = self.last_region.get();
            if regions.get(last).is_some_and(|region| region.name == name) {
                last
            } else {
                let Some(index) = regions[prefix..].iter().position(|r| r.name == name) else {
                    return bald_script_decls::undeclared_region(name, self.sections.lld, &self.sections.lazy_warnings)
                        .map(|value| if ORIGIN { value.0 } else { value.1 });
                };
                let index = prefix + index;
                self.last_region.set(index);
                index
            }
        };
        if index >= self.current.get() {
            return self.initial_region::<ORIGIN>(index);
        }
        self.query(if ORIGIN { Node::Origin(index) } else { Node::Length(index) })
    }
    /// ld.lld keeps a PROVIDE that another script expression reads.
    #[cold]
    fn lld_provided(&self, name: &[u8]) -> bool {
        let regions = self.sections.regions().iter().flat_map(|region| [&region.origin, &region.length]);
        self.sections.lld
            && (self.sections.symbol_assignments().filter(|a| a.name.as_bytes() != name).map(|a| &a.expr))
                .chain(regions)
                .any(|expression| expression.any(&|e| matches!(e, Expr::Sym(read) if read.as_bytes() == name)))
    }
    // These query sites are exceptional: ordinary MEMORY graphs refer back to
    // prior regions. Keep their frontend-specific initialization off that path.
    #[cold]
    #[inline(never)]
    fn initial_region<const ORIGIN: bool>(&self, index: usize) -> Option<u64> {
        if self.sections.lld {
            return None;
        }
        let default = if ORIGIN { 0 } else { u64::MAX };
        if index == self.current.get() {
            let node = if ORIGIN { Node::Origin(index) } else { Node::Length(index) };
            return Some(self.values.borrow().get(&node).copied().unwrap_or(default));
        }
        Some(default)
    }
}
impl BaseEnv for MemoryEnv<'_> {
    fn lld(&self) -> bool {
        self.sections.lld
    }
    fn note_headers_read(&self) {
        self.headers_used.set(true);
    }
    fn headers_size(&self) -> u64 {
        if !self.sections.lld {
            self.implicit_align.set(true);
        }
        self.headers_size
    }
    fn dot(&self) -> u64 {
        self.implicit_align.set(true);
        BaseEnv::dot(&self.constants)
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        // An input definition comes first here (GNU ld 2.44 reads an object's
        // value for `ORIGIN = sym` even when the script assigns sym), and an
        // assignment of the symbol keeps a PROVIDE from applying.
        if let Some(value) = (self.symbols)(name) {
            return Some(value);
        }
        {
            let (&name, list) = self.assignments.get_key_value(name)?;
            let assigned = list.iter().rposition(|&(_, _, provide)| !provide);
            // A self-read sees the symbol's previous assignment, or none.
            let ordinal = match self.evaluating.get() {
                Some((current, ordinal)) if current == name => ordinal.checked_sub(1)?,
                _ => assigned.unwrap_or(list.len() - 1),
            };
            let index = list[ordinal].0;
            if !self.sections.lld && self.symbol_position.get().is_some_and(|at| index > at) {
                return Some(0);
            }
            self.query(Node::Symbol(name, ordinal))
        }
    }
    fn defined(&self, name: &[u8]) -> bool {
        // Definition tests must not force a location-dependent symbol value.
        if (self.definitions)(name) || self.sections.cli_defined.contains(self.sections.lld, name) {
            return true;
        }
        if let Some((_, ordinal)) = self.evaluating.get().filter(|&(current, _)| current == name) {
            return ordinal > 0;
        }
        // GNU tests definitions in statement order: a symbol assigned later
        // (an appended --defsym included) is not yet defined.
        let at = if self.sections.lld {
            self.sections.regions()[self.current.get()].command_index
        } else {
            self.symbol_position.get().unwrap_or(usize::MAX)
        };
        self.sections.commands().iter().take(at).any(|command| {
            match command {
            Command::Assign(assign) => assign.name.as_bytes() == name && (!assign.provide || self.lld_provided(name)),
            Command::Output(output) => output.body.iter().any(|command| {
                matches!(command, SecCommand::Assign(assign) if assign.name.as_bytes() == name && !assign.provide)
            }),
            Command::Discard(_) | Command::Assert(..) => false,
        }
        })
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        BaseEnv::section(&self.constants, name)
    }
    fn region_origin(&self, name: &[u8]) -> Option<u64> {
        self.region_node::<true>(name)
    }
    fn region_length(&self, name: &[u8]) -> Option<u64> {
        self.region_node::<false>(name)
    }
    fn max_page_size(&self) -> u64 {
        BaseEnv::max_page_size(&self.constants)
    }
    fn common_page_size(&self) -> u64 {
        BaseEnv::common_page_size(&self.constants)
    }
    /// Command-line segment bases exist before MEMORY is evaluated, as
    /// they do for the layout environment that later reads the same field.
    fn segment_start(&self, name: &str) -> Option<u64> {
        self.sections.overrides().segment(name)
    }
}
/// Each field is memoized independently: LENGTH may depend on its own ORIGIN.
/// No dependency tables are built on links without MEMORY.
pub fn evaluate(sections: &Sections, page: u64, symbols: &dyn Fn(&[u8]) -> Option<u64>) -> Result<Vec<(u64, u64)>> {
    evaluate_defined(sections, page, symbols, &|name| symbols(name).is_some())
}

/// Evaluate MEMORY with input-symbol definition state independent of values.
pub fn evaluate_defined(
    sections: &Sections,
    page: u64,
    symbols: &dyn Fn(&[u8]) -> Option<u64>,
    definitions: &dyn Fn(&[u8]) -> bool,
) -> Result<Vec<(u64, u64)>> {
    evaluate_defined_observed(sections, page, symbols, definitions, &Cell::new(false))
}

/// Read one field at its consumer cursor, with no graph/allocation for literals.
pub fn field_at(
    sections: &Sections,
    page: u64,
    cursor: u64,
    name: &[u8],
    origin: bool,
    symbols: &dyn Fn(&[u8]) -> Option<u64>,
    definitions: &dyn Fn(&[u8]) -> bool,
) -> Result<Option<u64>> {
    field_at_runtime(sections, page, cursor, 0, name, origin, symbols, definitions)
}
/// Read a field with header values from the active layout pass.
#[expect(clippy::too_many_arguments)]
pub fn field_at_runtime(
    sections: &Sections,
    page: u64,
    cursor: u64,
    headers_size: u64,
    name: &[u8],
    origin: bool,
    symbols: &dyn Fn(&[u8]) -> Option<u64>,
    definitions: &dyn Fn(&[u8]) -> bool,
) -> Result<Option<u64>> {
    let name = sections.region_of(name);
    let Some(index) = sections.regions().iter().position(|region| region.name == name) else {
        return Ok(None);
    };
    let region = &sections.regions()[index];
    if let Expr::Num(value) = if origin { &region.origin } else { &region.length } {
        return Ok(Some(*value));
    }
    let values = evaluate_runtime(sections, page, cursor, headers_size, symbols, definitions, &Cell::new(false))?;
    Ok(values.get(index).map(|&(start, length)| if origin { start } else { length }))
}

/// Evaluate MEMORY while retaining actually executed header-size reads.
pub fn evaluate_defined_observed(
    sections: &Sections,
    page: u64,
    symbols: &dyn Fn(&[u8]) -> Option<u64>,
    definitions: &dyn Fn(&[u8]) -> bool,
    headers_used: &Cell<bool>,
) -> Result<Vec<(u64, u64)>> {
    evaluate_observed(sections, page, 0, 0, symbols, definitions, headers_used)
}
/// Layout-time MEMORY evaluation with the current ELF header size.
pub fn evaluate_runtime(
    sections: &Sections,
    page: u64,
    cursor: u64,
    headers_size: u64,
    symbols: &dyn Fn(&[u8]) -> Option<u64>,
    definitions: &dyn Fn(&[u8]) -> bool,
    headers_used: &Cell<bool>,
) -> Result<Vec<(u64, u64)>> {
    evaluate_observed(sections, page, cursor, headers_size, symbols, definitions, headers_used)
}
fn evaluate_observed(
    sections: &Sections,
    page: u64,
    cursor: u64,
    headers_size: u64,
    symbols: &dyn Fn(&[u8]) -> Option<u64>,
    definitions: &dyn Fn(&[u8]) -> bool,
    headers_used: &Cell<bool>,
) -> Result<Vec<(u64, u64)>> {
    if sections.regions().is_empty() {
        return Ok(Vec::new());
    }
    // Constant-only MEMORY is the common firmware path and needs no graph.
    let mut values = Vec::with_capacity(sections.regions().len());
    for region in sections.regions() {
        let (Expr::Num(origin), Expr::Num(length)) = (&region.origin, &region.length) else { break };
        values.push((*origin, *length));
    }
    if values.len() == sections.regions().len() {
        return Ok(values);
    }
    // Preserve the graph's usual memoization order for mixed inputs.
    values.clear();
    let mut assignments = FxHashMap::default();
    for (index, command) in sections.commands().iter().enumerate() {
        match command {
            Command::Assign(assign) if !assign.is_dot() => {
                assignments.entry(assign.name.as_bytes()).or_insert_with(Vec::new).push((
                    index,
                    &assign.expr,
                    assign.provide,
                ));
            }
            Command::Output(output) => {
                for command in &output.body {
                    if let SecCommand::Assign(assign) = command
                        && !assign.is_dot()
                    {
                        assignments.entry(assign.name.as_bytes()).or_insert_with(Vec::new).push((
                            index,
                            &assign.expr,
                            assign.provide,
                        ));
                    }
                }
            }
            Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => {}
        }
    }
    let environment = MemoryEnv {
        sections,
        headers_used,
        headers_size,
        constants: ConstEnv { lld: sections.lld, max_page_size: page, common_page_size: sections.common_page_size() },
        symbols,
        definitions,
        assignments,
        evaluating: Cell::new(None),
        values: RefCell::default(),
        active: RefCell::default(),
        failure: RefCell::default(),
        current: Cell::new(0),
        last_region: Cell::new(usize::MAX),
        symbol_position: Cell::new(None),
        implicit_align: Cell::new(false),
        cursor,
        invalid_symbols: RefCell::default(),
    };
    for (index, region) in sections.regions().iter().enumerate() {
        environment.current.set(index);
        let origin = environment.value(Node::Origin(index));
        let length = environment.value(Node::Length(index));
        if let Some(error) = environment.failure.borrow_mut().take() {
            bail!("memory region `{}`: {error}", region.name);
        }
        values.push((
            origin.map_err(|error| anyhow!("memory region `{}` ORIGIN: {error}", region.name))?,
            length.map_err(|error| anyhow!("memory region `{}` LENGTH: {error}", region.name))?,
        ));
    }
    Ok(values)
}
