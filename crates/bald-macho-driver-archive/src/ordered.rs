//! Interleave eager reads with registration and recursive loading of lazy names.
use anyhow::Result;
use bald_archive_extract::IdState;
use bald_archive_providers::Symbols;

pub struct Inputs<'a> {
    pub objects: &'a [(Vec<usize>, Vec<usize>)],
    pub members: &'a [Option<Symbols<usize>>],
    pub order: &'a [usize],
    pub definers: &'a [usize],
    pub forced: &'a [bool],
}

/// Each node is recorded when its loaded bit first flips, so the private
/// sequence contains it once, in the order definitions are published: an
/// input before the members its references fetch, as ld64 and ld64.lld
/// resolve them, so the first weak copy in this order is the one they keep.
/// Consume it to separate members from eager reads.
pub struct LoadOrder {
    nodes: Vec<usize>,
    eager: usize,
}

impl LoadOrder {
    pub(crate) fn take<T>(self, members: &mut [Option<T>]) -> (Vec<T>, Vec<usize>) {
        let selected = self
            .nodes
            .iter()
            .filter_map(|node| node.checked_sub(self.eager))
            .map(|i| members[i].take().expect("first load owns the member"))
            .collect();
        (selected, self.nodes)
    }
}

pub fn extract(input: Inputs<'_>, roots: &[usize], mut cause: impl FnMut(usize, usize)) -> Result<LoadOrder> {
    let mut state = IdState::new(input.definers.len())?;
    for &id in roots {
        state.reference(id)?;
    }
    let eager = input.objects.len();
    let mut providers = vec![usize::MAX; input.definers.len()];
    let mut loaded = vec![false; eager + input.members.len()];
    let mut result = Vec::new();
    enum Task {
        Load(usize, usize),
        Reference(usize),
    }
    let mut tasks = Vec::new();
    for &node in input.order {
        let eager_reason = [usize::MAX];
        let force = node >= eager && input.forced.get(node - eager) == Some(&true);
        let pending = if node < eager || force {
            &eager_reason[..]
        } else {
            // Register each archive-index name before advancing to the next.
            &input.members[node - eager].as_ref().unwrap().defined[..]
        };
        for &id in pending {
            if node < eager || force {
                tasks.push(Task::Load(node, id));
            } else {
                if input.definers[id] != node - eager {
                    continue;
                }
                providers[id] = node;
                if state.referenced_undefined(id) {
                    tasks.push(Task::Load(node, id));
                }
            }
            while let Some(task) = tasks.pop() {
                match task {
                    Task::Reference(id) => {
                        state.reference(id)?;
                        if !state.is_defined(id) && providers[id] != usize::MAX {
                            tasks.push(Task::Load(providers[id], id));
                        }
                    }
                    Task::Load(node, reason) => {
                        if std::mem::replace(&mut loaded[node], true) {
                            continue;
                        }
                        let (defined, undefined) = if node < eager {
                            let (defined, undefined) = &input.objects[node];
                            (defined, undefined)
                        } else {
                            cause(node - eager, reason);
                            let symbols = input.members[node - eager].as_ref().unwrap();
                            (&symbols.defined, &symbols.undefined)
                        };
                        state.add_definitions(defined.iter().copied())?;
                        result.push(node);
                        tasks.extend(undefined.iter().rev().copied().map(Task::Reference));
                    }
                }
            }
        }
    }
    Ok(LoadOrder { nodes: result, eager })
}

#[test]
fn forced_and_referenced_member_is_consumed_once_in_read_order() {
    let objects = [(vec![], vec![0])];
    let members = [Some(Symbols { defined: vec![0], undefined: vec![] })];
    let input = Inputs { objects: &objects, members: &members, order: &[1, 0, 1], definers: &[0], forced: &[true] };
    let order = extract(input, &[0], |_, _| {}).unwrap();
    let (selected, nodes) = order.take(&mut [Some(7)]);
    assert_eq!(selected, [7]);
    assert_eq!(nodes, [1, 0]);
}
