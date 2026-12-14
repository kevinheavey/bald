/// The runs of `namespace` in output `out`: where they start in `runs`,
/// and how many there are.
fn group(runs: &[Run], out: u32, namespace: Namespace<'_>) -> (usize, usize) {
    let namespace = namespace.bytes();
    let first = runs.partition_point(|r| (r.out, r.namespace.as_slice()) < (out, namespace));
    (first, runs[first..].iter().take_while(|r| r.out == out && r.namespace == namespace).count())
}

/// Whether `[start, end)` in output `out` is between the runs of the lower
/// and the higher suffixes of `namespace`.
fn between(runs: &[Run], out: u32, name: SubsectionName<'_>, start: u64, end: u64) -> bool {
    let namespace = name.namespace();
    let suffix = name.suffix().bytes();
    let (first, count) = group(runs, out, namespace);
    let group = &runs[first..first + count];
    let below = group.iter().filter(|r| r.suffix.as_slice() < suffix).filter_map(|r| r.bounds).map(|b| b.1).max();
    let above = group.iter().filter(|r| r.suffix.as_slice() > suffix).filter_map(|r| r.bounds).map(|b| b.0).min();
    below.is_none_or(|below| start >= below) && above.is_none_or(|above| end <= above)
}

/// Whether section `name` may take `[start, start + size)` in output `out`.
pub fn fits(Runs(runs): &Runs, out: u32, (name, characteristics): (&[u8], u32), start: u64, size: u64) -> bool {
    ordered(name, characteristics).is_none_or(|ordered| between(runs, out, ordered, start, start + size))
}

/// Check a patch's placement of object `owner`'s section `name` at
/// `[start, end)` in output `out` against the runs, and add it to its run.
pub fn place(
    Runs(runs): &mut Runs,
    owner: u32,
    out: u32,
    (name, characteristics): (&[u8], u32),
    start: u64,
    end: u64,
) -> Result<(), String> {
    let Some(parts) = ordered(name, characteristics) else {
        return Ok(());
    };
    let namespace = parts.namespace();
    let suffix = parts.suffix().bytes();
    if !between(runs, out, parts, start, end) {
        return Err(order_error(name, namespace.bytes()));
    }
    let (first, count) = group(runs, out, namespace);
    let group = &runs[first..first + count];
    let at = match group.iter().position(|r| r.suffix == suffix) {
        Some(at) => first + at,
        None => {
            let at = first + group.iter().take_while(|r| r.suffix.as_slice() < suffix).count();
            runs.insert(at, Run::new(out, parts, Vec::new()));
            at
        }
    };
    let run = &mut runs[at];
    widen(&mut run.spans, owner, start, end);
    run.bounds = Some(run.bounds.map_or((start, end), |(lo, hi)| (lo.min(start), hi.max(end))));
    Ok(())
}
