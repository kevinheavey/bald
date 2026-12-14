//! Expand implicit scripts, preserving the lookup order and group boundaries.
use crate::options::{Flags, Operand};
use crate::{Error, Error::Unsupported, Files, Input, Script, search};
use bald_validate_paths::{
    Paths,
    script::{Directive, is_script, parse},
};
use std::path::PathBuf;

struct Discovery<'a> {
    symbols: &'a mut bald_validate_paths::symbols::Rules,
    placement: &'a mut bald_validate_paths::placement::Placement,
    paths: Paths<'a>,
    directories: &'a mut Vec<PathBuf>,
    nostdlib: bool,
    inputs: Vec<Input>,
    scripts: Vec<Script>,
    stack: Vec<(PathBuf, bool)>,
    budget: usize,
    next_group: usize,
    unchecked: &'a mut Vec<String>,
}

impl Discovery<'_> {
    fn include(&mut self, op: Operand<'_>, included: bool, first: usize, files: &mut Files<'_>) -> Result<(), Error> {
        // A GNU INCLUDE contributes text to the enclosing script. LLD
        // resolves relative inputs beside the file containing the directive.
        let origin = self.stack.iter().rev().find(|(_, inc)| !inc || !self.paths.gnu).map(|(p, _)| p.as_path());
        let (logical, file) = search::resolve(self.paths, self.directories, op, origin, included, files)?;
        let bytes = &file.bytes;
        if !is_script(bytes) {
            if included {
                return Err(Unsupported(format!("expected a script in INCLUDE: {}", file.path.display())));
            }
            // Unknown opaque input formats remain subject to the object reader.
            self.inputs.push(file);
            return Ok(());
        }
        if self.stack.len() >= 16 || self.stack.iter().any(|(p, _)| *p == logical) {
            return Err(Unsupported(format!("recursive or deeply nested script {}", file.path.display())));
        }
        self.budget =
            self.budget.checked_sub(bytes.len()).ok_or_else(|| Unsupported("script expansion exceeds 8 MiB".into()))?;
        let data = bytes.clone();
        let text = std::str::from_utf8(&data).map_err(|_| Unsupported("expected a UTF-8 input script".into()))?;
        let directives = parse(text).map_err(|e| Unsupported(format!("{}: {e}", file.path.display())))?;
        let index = self.scripts.len();
        let inherited = file.group;
        let state = file.state;
        self.stack.push((logical, included));
        self.scripts.push(Script { file, inputs: self.inputs.len()..self.inputs.len() });
        for directive in directives {
            let (group, items) = match directive {
                Directive::Extern(name) => {
                    self.symbols.force(name, false)?;
                    continue;
                }
                Directive::Constraint(rule) => {
                    self.placement.add(rule).map_err(Unsupported)?;
                    continue;
                }
                Directive::Search(name) => {
                    // GNU may use later search directories for earlier inputs.
                    // Check only a prefix before the first input of this script.
                    if self.nostdlib || self.inputs.len() != first {
                        return Err(Unsupported("late or disabled script SEARCH_DIR".into()));
                    }
                    self.directories.push(PathBuf::from(name));
                    continue;
                }
                Directive::Include(name) => {
                    self.include(Operand { name, library: false, state, group: inherited }, true, first, files)?;
                    continue;
                }
                Directive::List { group, items } => (group, items),
            };
            let group = match (inherited, group) {
                (Some(id), true) => {
                    // Inventory must still discover dependencies, but a single
                    // group id cannot describe nested GNU archive rescans.
                    self.unchecked.push("nested script GROUP".into());
                    Some(id)
                }
                (None, true) => {
                    self.next_group += 1;
                    Some(self.next_group)
                }
                (_, false) => inherited,
            };
            for (word, needed) in items {
                let mut state = state;
                state.as_needed |= needed;
                let (name, library) = if let Some(name) = word.strip_prefix("-l") {
                    (name, true)
                } else if word.starts_with('-') {
                    return Err(Unsupported(format!("script input option {word}")));
                } else {
                    (word, false)
                };
                self.include(Operand { name, library, state, group }, false, self.inputs.len(), files)?;
            }
        }
        self.scripts[index].inputs.end = self.inputs.len();
        self.stack.pop();
        Ok(())
    }
}

pub(crate) fn discover(
    paths: Paths<'_>,
    directories: &mut Vec<PathBuf>,
    flags: &mut Flags<'_>,
    files: &mut Files<'_>,
) -> Result<(Vec<Input>, Vec<Script>), Error> {
    let mut d = Discovery {
        paths,
        directories,
        symbols: &mut flags.symbols,
        placement: &mut flags.placement,
        nostdlib: flags.nostdlib,
        inputs: Vec::new(),
        scripts: Vec::new(),
        stack: Vec::new(),
        budget: 8 * 1024 * 1024,
        next_group: flags.operands.iter().filter_map(|op| op.group).max().unwrap_or(0),
        unchecked: &mut flags.unchecked,
    };
    if let Some(name) = flags.layout {
        let path = paths.physical(std::path::Path::new(name));
        let bytes = files.require(&path)?;
        d.placement.script(&bytes)?;
        let file = Input { path, bytes, thin: vec![], state: Default::default(), group: None, missing: vec![] };
        d.scripts.push(Script { file, inputs: 0..0 });
    }
    for op in flags.operands.drain(..) {
        d.include(op, false, d.inputs.len(), files)?;
    }
    if d.inputs.is_empty() {
        return Err(Unsupported("no inputs after expanding scripts".into()));
    }
    Ok((d.inputs, d.scripts))
}
