//! The input sections each statement of a script names. Looking the statements
//! up by section name takes one pass over the inputs, however many there are.
use bald_coff::CoffObject;
use bald_script_sections::{Command, InputSpec, SecCommand, Sections};
use bald_script_spec_index::{SpecAt, SpecIndex, SpecIndexBuilder};
use rustc_hash::FxHashMap;

/// Input statements in the order they are visited.
#[derive(Default)]
pub struct Statements<'a> {
    specs: Vec<(usize, usize, &'a [InputSpec])>,
    index: SpecIndexBuilder<'a>,
}
impl<'a> Statements<'a> {
    /// Add statement `item` of `command`, naming what any of `specs` does.
    pub fn add(&mut self, command: usize, item: usize, specs: &'a [InputSpec]) {
        let at = SpecAt { ordinary: true, priority: self.specs.len(), cmd_index: command as u32, item_index: item };
        specs.iter().for_each(|spec| self.index.add(at, spec.sections()));
        self.specs.push((command, item, specs));
    }
    pub fn add_body(&mut self, command: usize, body: &'a [SecCommand]) {
        for (item, body) in body.iter().enumerate() {
            if let SecCommand::Input(spec) = body {
                self.add(command, item, std::slice::from_ref(spec));
            }
        }
    }
    pub fn finish(self) -> Lookup<'a> {
        Lookup { specs: self.specs, index: self.index.finish() }
    }
}

pub struct Lookup<'a> {
    specs: Vec<(usize, usize, &'a [InputSpec])>,
    index: SpecIndex,
}
impl Lookup<'_> {
    /// The statements naming an object's section, as (command, item), in order.
    pub fn naming<'n>(
        &'n self,
        object: &'n CoffObject<'_>,
        section: usize,
    ) -> impl Iterator<Item = (usize, usize)> + 'n {
        let name = object.section_name_at(section);
        self.index.candidates(name).filter_map(move |at| {
            let (command, item, specs) = self.specs[at.priority];
            let source = object.origin.source(&object.name);
            specs.iter().any(|spec| spec.matches(source, name, 0)).then_some((command, item))
        })
    }
}

/// Per statement, the inputs it can claim, in input order. An input whose
/// claim by an earlier statement is certain is left out.
pub(crate) struct Named(FxHashMap<(usize, usize), Vec<(usize, usize)>>);
impl Named {
    /// Only a discard claims an input that is `dropped`.
    pub fn by(objects: &[CoffObject<'_>], script: &Sections, dropped: impl Fn(usize, usize) -> bool) -> Self {
        let commands = script.commands();
        let mut statements = Statements::default();
        for (index, command) in commands.iter().enumerate() {
            match command {
                Command::Discard(specs) => statements.add(index, 0, specs),
                Command::Output(output) => statements.add_body(index, &output.body),
                Command::Assign(_) | Command::Assert(..) => {}
            }
        }
        let lookup = statements.finish();
        let mut named = FxHashMap::<_, Vec<_>>::default();
        for (oi, object) in objects.iter().enumerate() {
            for si in 0..object.sections.len() {
                let dropped = dropped(oi, si);
                for (command, item) in lookup.naming(object, si) {
                    let output = commands[command].output();
                    if dropped && output.is_some() {
                        continue;
                    }
                    named.entry((command, item)).or_default().push((oi, si));
                    // An ONLY_IF_RO or ONLY_IF_RW section may not be there.
                    if output.is_none_or(|output| output.only_if_write.is_none()) {
                        break;
                    }
                }
            }
        }
        Self(named)
    }
    pub fn inputs(&self, command: usize, item: usize) -> &[(usize, usize)] {
        self.0.get(&(command, item)).map_or(&[], Vec::as_slice)
    }
}
