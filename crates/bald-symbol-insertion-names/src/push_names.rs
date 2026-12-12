{
    parts.extend(
        (range.clone().step_by(NAMES_PER_PART))
            .map(|start| Part::Names(start..(start + NAMES_PER_PART).min(range.end), rows)),
    );
}
