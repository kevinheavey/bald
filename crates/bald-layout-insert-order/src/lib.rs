//! The order in which INSERT statements apply, and the sections they move.
pub mod sequence;
use bald_elf_types::Arch;
use bald_graph_components::Visit;
use bald_layout_insert_contract::default_anchor;
use bald_script_inserts::groups_at;
use bald_script_sections::Sections;
use rustc_hash::FxHashMap;
use std::ops::Range;

/// GNU INSERT groups cannot establish their own anchors through a cycle.
/// LLD moves groups in document order, so reciprocal anchors are valid. Keep this
/// work on INSERT-only links, outside ordinary output-section ordering.
pub fn group_order(sc: &Sections, arch: Arch) -> anyhow::Result<std::borrow::Cow<'static, [usize]>> {
    if sc.insert().is_none() {
        return Ok(std::borrow::Cow::Borrowed(&[]));
    }
    if sc.insert_groups().nth(1).is_none() {
        return Ok(std::borrow::Cow::Borrowed(&[0]));
    }
    if sc.lld {
        return Ok(std::borrow::Cow::Owned((0..sc.insert_groups().count()).collect()));
    }
    let groups: Vec<_> = sc.insert_groups().collect();
    let mut edges = vec![None; groups.len()];
    let described = (groups.len() > 8).then(|| {
        let mut described = FxHashMap::<_, Vec<_>>::default();
        descriptions(sc).for_each(|(ci, name)| described.entry(name).or_default().push(ci));
        described
    });
    for (i, (insert, own)) in groups.iter().enumerate() {
        let anchor = insert.anchor_bytes();
        if default_anchor(arch, anchor) {
            continue;
        }
        let external = |ci: &usize| !own.contains(ci);
        let command = match &described {
            Some(described) => described.get(anchor).and_then(|commands| commands.iter().copied().rfind(external)),
            None => descriptions(sc).filter(|&(_, name)| name == anchor).map(|(ci, _)| ci).rfind(external),
        };
        edges[i] = command.and_then(|command| Some(groups_at(sc, command).next()?.0));
    }
    let mut state = Visit::unseen_nodes(groups.len());
    let mut path = Vec::new();
    let mut order = Vec::with_capacity(groups.len());
    for start in 0..groups.len() {
        path.clear();
        let mut cursor = Some(start);
        while let Some(i) = cursor {
            match state[i] {
                Visit::Finished => break,
                Visit::OnPath => anyhow::bail!("cyclic INSERT section anchors"),
                Visit::Unseen => {}
            }
            state[i] = Visit::OnPath;
            path.push(i);
            cursor = edges[i];
        }
        for &i in path.iter().rev() {
            state[i] = Visit::Finished;
            order.push(i);
        }
    }
    // GNU forward dependencies can otherwise detach an explicitly described section.
    Ok(std::borrow::Cow::Owned(order))
}
fn descriptions(sc: &Sections) -> impl DoubleEndedIterator<Item = (usize, &[u8])> {
    let commands = sc.commands().iter().enumerate();
    commands.filter_map(|(ci, command)| Some((ci, command.output()?.name.as_bytes())))
}
/// Where the walk of [`effective_anchor`] over an absent description ends, by
/// its command, with the commands of the group whose neighbor ended it.
pub type AnchorEnds<'a> = FxHashMap<usize, (&'a [u8], bool, Option<Range<usize>>)>;
/// Empty descriptions still mark positions within an INSERT group. Resolve
/// them to a neighboring emitted description, or their group's own anchor.
/// An anchor that the inserted group `own` describes itself stays: GNU ld
/// means its default script's description. `present` must say the same for
/// all the calls that share `ends`.
pub fn effective_anchor<'a>(
    sc: &'a Sections,
    own: &Range<usize>,
    mut anchor: &'a [u8],
    mut after: bool,
    present: impl Fn(usize) -> bool,
    ends: &mut AnchorEnds<'a>,
) -> (&'a [u8], bool) {
    let mut passed = Vec::new();
    let mut by = None;
    // More steps than groups are a cycle.
    while passed.len() < sc.inserts.len() {
        let Some(ci) = sc.output_index(anchor).filter(|&ci| !present(ci)) else {
            break;
        };
        if let Some((end, side, group)) = ends.get(&ci).filter(|(.., group)| group.as_ref() != Some(own)) {
            (anchor, after, by) = (end, *side, group.clone());
            break;
        }
        let Some((_, insert, range)) = groups_at(sc, ci).next() else { break };
        if range == *own {
            // Another group would walk on.
            return (anchor, after);
        }
        passed.push(ci);
        let preceding = (range.start..ci).rfind(|&i| present(i));
        let neighbor = preceding.or_else(|| (ci + 1..range.end).find(|&i| present(i)));
        if let Some(output) = neighbor.and_then(|neighbor| sc.commands()[neighbor].output()) {
            (anchor, after, by) = (output.name.as_bytes(), preceding.is_some(), Some(range));
            break;
        }
        (anchor, after) = (insert.anchor_bytes(), insert.after());
    }
    if passed.len() < sc.inserts.len() {
        ends.extend(passed.into_iter().map(|ci| (ci, (anchor, after, by.clone()))));
    }
    (anchor, after)
}
