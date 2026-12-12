{
    // Initial singleton classes can never fold or change representative.
    // Their outgoing relocations cannot influence another class, so resolve
    // targets only for candidates that still need an exact refinement pass.
    for &class in classes.iter() {
        sizes[class as usize] += 1;
    }
    for (index, node) in nodes.iter_mut().enumerate() {
        let count = if sizes[classes[index] as usize] > 1 { node.targets.len() } else { 0 };
        node.targets = target_count..target_count + count;
        target_count += count;
    }
    |input: InputSectionRef, value| {
        let id = ids[input.object().index()][input.section().index()];
        id.get().map_or(Target::Section(input, value), |id| Target::Candidate(id, value))
    }
}
