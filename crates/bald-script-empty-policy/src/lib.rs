//! References and activated symbols that retain empty LLD output descriptions.
use bald_script_expr::Expr;
use bald_script_sections::{Command, OutputSection, SecCommand, Sections};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Default)]
pub struct Retention(std::sync::Arc<bald_par::Once<Vec<bool>>>, std::cell::OnceCell<Vec<bool>>);
impl Retention {
    /// An activated PROVIDE keeps its otherwise empty LLD output description.
    pub fn with_provided(script: &Sections, provided: &FxHashSet<bald_script_expr::AssignId>) -> Self {
        let retention = Self::default();
        if script.lld && !provided.is_empty() {
            let mut kept = retained(script);
            for (index, command) in script.commands().iter().enumerate() {
                kept[index] |= command.output().is_some_and(|output| {
                    output.body.iter().any(|item| {
                        matches!(item, bald_script_sections::SecCommand::Assign(a) if a.provide && provided.contains(&a.id))
                    })
                });
            }
            let _ = retention.0.set(kept);
        }
        retention
    }

    /// Retention reasons are fixed across settling passes. LMA/address
    /// history depends on each layout pass and must start fresh.
    pub fn for_pass(&self) -> Self {
        Self(self.0.clone(), Default::default())
    }

    /// Selectors alone do not create a GNU output section; body statements do.
    pub fn has_statements(&self, output: &bald_script_sections::OutputSection) -> bool {
        output.body.iter().any(|c| !matches!(c, bald_script_sections::SecCommand::Input(_)))
    }

    pub fn address_referenced(&self, script: &Sections, command: usize, kept: impl Iterator<Item = usize>) -> bool {
        self.1
            .get_or_init(|| {
                let kept: FxHashSet<_> = kept.collect();
                let references = References::new(script);
                let holds = |o: &OutputSection| references.hold(o.name.as_bytes(), |command| kept.contains(&command));
                script.commands().iter().map(|c| c.output().is_some_and(holds)).collect()
            })
            .get(command)
            .copied()
            .unwrap_or(false)
    }

    pub fn keeps(&self, script: &Sections, command: usize) -> bool {
        self.0.get_or_init(|| retained(script)).get(command).copied().unwrap_or(false)
    }
}
fn retained(script: &Sections) -> Vec<bool> {
    let mut names: FxHashSet<_> = script.refs(section_refs).into_iter().collect();
    script
        .commands()
        .iter()
        .enumerate()
        .map(|(index, command)| {
            let Command::Output(output) = command else {
                return false;
            };
            // Of several descriptions with one name, a reference means the first.
            !script.dropped(index) && names.remove(output.name.as_bytes())
                || output
                    .body
                    .iter()
                    .any(|item| item.assign().is_some_and(|assignment| !assignment.is_dot() && !assignment.provide))
                || output
                    .addr
                    .iter()
                    .chain(&output.at)
                    .chain(&output.align)
                    .any(|expr| expr.any(&|e| matches!(e, Expr::Sym(_))))
        })
        .collect()
}

// Conditional aliases mostly contain scalar leaves. Avoid constructing the
// generic child-iterator stack for them; uncommon operators use the shared walk.
#[expect(clippy::wildcard_enum_match_arm)]
fn section_refs<'a>(expression: &'a Expr, names: &mut Vec<&'a [u8]>) {
    match expression {
        Expr::Num(_) | Expr::Sym(_) => {}
        Expr::Addr(name) | Expr::LoadAddr(name) => names.push(name),
        Expr::Cond(condition, yes, no) => {
            section_refs(condition, names);
            section_refs(yes, names);
            section_refs(no, names);
        }
        _ => expression.section_address_refs(names),
    }
}

/// The output sections whose address a script reads.
pub struct References {
    always: FxHashSet<Box<[u8]>>,
    /// Those that an AT reads, with the commands of the AT. It counts once its own section is kept.
    loads: FxHashMap<Box<[u8]>, Vec<usize>>,
}

impl References {
    pub fn new(script: &Sections) -> Self {
        let mut names = Vec::new();
        let mut loads: FxHashMap<Box<[u8]>, Vec<usize>> = FxHashMap::default();
        for p in script.phdrs() {
            for e in p.at.iter().chain(&p.flags) {
                section_refs(e, &mut names);
            }
        }
        for r in script.regions() {
            section_refs(&r.origin, &mut names);
            section_refs(&r.length, &mut names);
        }
        for (index, command) in script.commands().iter().enumerate() {
            match command {
                Command::Assign(a) => section_refs(&a.expr, &mut names),
                Command::Assert(e, _) => section_refs(e, &mut names),
                Command::Output(o) => {
                    for e in o.addr.iter().chain(&o.align) {
                        section_refs(e, &mut names);
                    }
                    if let Some(at) = &o.at {
                        let mut read = Vec::new();
                        section_refs(at, &mut read);
                        for name in read {
                            loads.entry(name.into()).or_default().push(index);
                        }
                    }
                    for c in &o.body {
                        match c {
                            SecCommand::Assign(a) => section_refs(&a.expr, &mut names),
                            SecCommand::Data(d) => section_refs(&d.expr, &mut names),
                            SecCommand::Input(_) | SecCommand::Fill(_) => {}
                        }
                    }
                }
                Command::Discard(_) => {}
            }
        }
        Self { always: names.into_iter().collect::<FxHashSet<_>>().into_iter().map(Box::from).collect(), loads }
    }

    fn hold(&self, name: &[u8], kept: impl Fn(usize) -> bool) -> bool {
        self.always.contains(name) || self.loads.get(name).is_some_and(|commands| commands.iter().any(|&at| kept(at)))
    }
}

/// GNU creates descriptions with body statements or address references before layout.
pub fn forward_alignment<'a>(
    sc: &Sections,
    name: &[u8],
    env: &dyn bald_script_env::Env,
    references: impl FnOnce() -> &'a References,
    kept: impl Fn(usize) -> bool,
) -> Option<u64> {
    if sc.lld {
        return None;
    }
    let output = sc.output(name)?;
    if !Retention::default().has_statements(output) && !references().hold(name, kept) {
        return None;
    }
    Some(output.align.as_ref().and_then(|e| bald_script_expr::eval(e, env).ok()).unwrap_or(1))
}

#[cfg(test)]
mod tests {
    use super::Retention;
    use bald_script_expr::{Assign, AssignId, Expr};
    use bald_script_sections::{Command, OutputSection, SecCommand, Sections};

    fn script(expression: Expr) -> Sections {
        let mut commands: Vec<_> = [".condition", ".yes", ".no", ".unreferenced"]
            .into_iter()
            .map(|name| Command::Output(Box::new(OutputSection { name: name.into(), ..Default::default() })))
            .collect();
        commands.push(Command::Assert(expression, "retention observation".into()));
        Sections::from_parsed(commands, vec![], vec![], vec![], vec![], vec![])
    }

    #[test]
    fn unselected_conditional_addresses_still_retain_empty_outputs() {
        let script = script(Expr::Cond(
            Box::new(Expr::Addr(".condition".into())),
            Box::new(Expr::Addr(".yes".into())),
            Box::new(Expr::LoadAddr(".no".into())),
        ));
        let retention = Retention::default();
        assert_eq!(
            (0..4).map(|command| retention.keeps(&script, command)).collect::<Vec<_>>(),
            [true, true, true, false]
        );
    }

    #[test]
    fn nested_operators_keep_the_shared_section_reference_semantics() {
        let script = script(Expr::Align(
            None,
            Box::new(Expr::Cond(
                Box::new(Expr::Sym("flag".into())),
                Box::new(Expr::Addr(".yes".into())),
                Box::new(Expr::LoadAddr(".no".into())),
            )),
        ));
        let retention = Retention::default();
        assert_eq!(
            (0..4).map(|command| retention.keeps(&script, command)).collect::<Vec<_>>(),
            [false, true, true, false]
        );
    }

    #[test]
    fn a_reference_retains_the_first_of_several_descriptions() {
        let output = |at| Command::Output(Box::new(OutputSection { name: ".twice".into(), at, ..Default::default() }));
        let commands = vec![output(None), output(Some(Expr::Addr(".twice".into())))];
        let script = Sections::from_parsed(commands, vec![], vec![], vec![], vec![], vec![]);
        let retention = Retention::default();
        assert_eq!((0..2).map(|command| retention.keeps(&script, command)).collect::<Vec<_>>(), [true, false]);
    }

    #[test]
    fn scalar_aliases_do_not_retain_unrelated_empty_outputs() {
        let script = script(Expr::Cond(
            Box::new(Expr::Sym("flag".into())),
            Box::new(Expr::Num(1)),
            Box::new(Expr::Sym("function".into())),
        ));
        let retention = Retention::default();
        assert!((0..4).all(|command| !retention.keeps(&script, command)));
    }

    #[test]
    fn selected_provides_retain_only_their_own_output_and_survive_new_passes() {
        let mut commands: Vec<_> = [".condition", ".yes", ".no", ".unreferenced"]
            .into_iter()
            .map(|name| Command::Output(Box::new(OutputSection { name: name.into(), ..Default::default() })))
            .collect();
        commands.push(Command::Assert(Expr::Addr(".yes".into()), "retention observation".into()));
        for (index, command) in commands.iter_mut().enumerate().take(3) {
            let Command::Output(output) = command else { unreachable!() };
            output.body.push(SecCommand::Assign(Assign {
                wrapped_name: None,
                id: AssignId::from_u32(index as u32),
                name: format!("provided{index}").into(),
                expr: Expr::Dot,
                provide: true,
                overlay_boundary: false,
                hidden: false,
            }));
        }
        let mut script = Sections::from_parsed(commands, vec![], vec![], vec![], vec![], vec![]);
        let provided = [AssignId::from_u32(0)].into_iter().collect();
        for lld in [false, true] {
            script.lld = lld;
            let retention = Retention::with_provided(&script, &provided);
            for pass in [retention.for_pass(), retention.for_pass()] {
                assert_eq!(
                    (0..4).map(|command| pass.keeps(&script, command)).collect::<Vec<_>>(),
                    [lld, true, false, false]
                );
            }
        }
    }
    #[test]
    fn plain_symbols_retain_their_empty_header_but_unused_provides_do_not() {
        let mut commands = Vec::new();
        for (index, provide) in [false, true].into_iter().enumerate() {
            let assignment = Assign {
                wrapped_name: None,
                id: AssignId::from_u32(index as u32),
                name: format!("marker{index}").into(),
                expr: Expr::Dot,
                provide,
                overlay_boundary: false,
                hidden: false,
            };
            commands.push(Command::Output(Box::new(OutputSection {
                name: format!(".marker{index}").into(),
                body: vec![SecCommand::Assign(assignment)],
                ..Default::default()
            })));
        }
        let script = Sections::from_parsed(commands, vec![], vec![], vec![], vec![], vec![]);
        let retention = Retention::default();
        assert!(retention.keeps(&script, 0));
        assert!(!retention.keeps(&script, 1));
    }
}
