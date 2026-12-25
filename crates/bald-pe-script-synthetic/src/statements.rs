//! A script's statements in the order they place what they claim.
use bald_coff::CoffObject;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use bald_script_sections::{Command, OutputSection, SecCommand, Sections};
use rustc_hash::FxHashMap;

/// Whether an output section has an effect though the image drops it as empty.
pub fn moves_dot(output: &OutputSection) -> bool {
    output.addr.is_some() || output.body.iter().any(|body| matches!(body, SecCommand::Assign(_)))
}

/// A placed input's sequence or offset, its object and section, and its size.
type Input = (u64, usize, usize, u64);

/// The placed inputs, sorted, by the (command, item) that is the first to name
/// them in their output section, or else by that. No pass changes them.
pub struct Inputs(FxHashMap<Result<(usize, usize), OutputSectionId>, Vec<Input>>);
impl Inputs {
    pub fn new(p: &Prepared<'_>, objects: &[CoffObject<'_>], script: &Sections) -> Self {
        let mut statements = bald_pe_script_plan::statements::Statements::default();
        for (index, command) in ordered(p, script).into_iter().flatten() {
            if let Command::Output(output) = command
                && let Some(id) = p.script_outputs[index]
                && (p.order.contains(&id) || moves_dot(output))
            {
                statements.add_body(index, &output.body);
            }
        }
        let lookup = statements.finish();
        let mut inputs = FxHashMap::<_, Vec<_>>::default();
        for (oi, object) in objects.iter().enumerate() {
            for (si, header) in object.sections.iter().enumerate().filter(|&(si, _)| !p.placements[oi][si].dropped()) {
                let place = p.placements[oi][si];
                let size = u64::from(header.size_of_raw_data.max(header.virtual_size));
                let mut names = lookup.naming(object, si);
                let claim = names.find(|&(command, _)| p.script_outputs[command] == Some(place.out)).ok_or(place.out);
                let sequence = if claim.is_ok() { place.script_sequence.into() } else { place.off };
                inputs.entry(claim).or_default().push((sequence, oi, si, size));
            }
        }
        inputs.values_mut().for_each(|inputs| inputs.sort_unstable());
        Self(inputs)
    }
    pub fn of(&self, claim: Result<(usize, usize), OutputSectionId>) -> &[Input] {
        self.0.get(&claim).map_or(&[], Vec::as_slice)
    }
}

/// Splice each fragment's command run at its output's final position.
pub fn ordered<'a>(p: &Prepared<'_>, script: &'a Sections) -> Vec<Result<(usize, &'a Command), OutputSectionId>> {
    if script.inserts.is_empty() {
        return script.commands().iter().enumerate().map(Ok).collect();
    }
    let mut groups = FxHashMap::<_, Vec<_>>::default();
    let mut pending = Vec::new();
    let mut last = None;
    let ids = p.script_outputs.iter().copied();
    for (index, (command, id)) in script.commands().iter().zip(ids).enumerate() {
        pending.push((index, command));
        // A section the image drops leaves its statements to the next one.
        if let Some(id) = id.filter(|id| p.order.contains(id)) {
            groups.entry(id).or_default().append(&mut pending);
            last = Some(id);
        }
    }
    if let Some(last) = last {
        groups.get_mut(&last).unwrap().append(&mut pending);
    }
    let mut result = Vec::new();
    for &id in &p.order {
        match groups.remove(&id) {
            Some(commands) => result.extend(commands.into_iter().map(Ok)),
            None => result.push(Err(id)),
        }
    }
    result.extend(pending.into_iter().map(Ok));
    result
}
