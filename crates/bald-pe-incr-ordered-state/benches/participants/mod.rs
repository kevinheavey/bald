use bald_pe_incr_ordered_state::ActiveGroups;
use bald_pe_incr_ordered_state::OwnerUpdate;
use bald_pe_incr_ordered_state::{Groups, Owner, Proof};
use std::{collections::BTreeMap, hint::black_box, time::Instant};
fn owner(id: u32, groups: u8) -> Owner {
    Owner { id, groups: ActiveGroups::from_mask(groups).unwrap(), shapes: [[id as u8; 16], [0xa5; 16]] }
}
fn fixture(count: usize, shape: &str) -> (Groups<'static>, BTreeMap<u32, Owner>) {
    let seed: Vec<_> =
        (0..if shape == "updates" { 0 } else { count }).map(|i| owner((i * 2) as u32, 1 + (i % 3) as u8)).collect();
    let mut groups = Groups::new(Proof::record(
        [&[], &[]],
        bald_pe_incr_ordered_state::OrderedOwners::checked(&seed.iter().map(|o| o.base().unwrap()).collect::<Vec<_>>())
            .unwrap(),
    ));
    for i in 0..count {
        let id = (i * 2) as u32;
        match shape {
            "sparse" if i % 64 == 0 => {
                groups
                    .updates
                    .insert(id, OwnerUpdate { owner: owner(id, 1 + ((i + 1) % 3) as u8), rows: Default::default() });
            }
            "replace" => {
                groups
                    .updates
                    .insert(id, OwnerUpdate { owner: owner(id, 1 + ((i + 1) % 3) as u8), rows: Default::default() });
            }
            "retire" => {
                groups.updates.insert(id, OwnerUpdate { owner: owner(id, 0), rows: Default::default() });
            }
            "interleave" | "updates" => {
                groups.updates.insert(
                    id + 1,
                    OwnerUpdate { owner: owner(id + 1, 1 + ((i + 1) % 3) as u8), rows: Default::default() },
                );
                if shape == "interleave" && i % 4 == 0 {
                    groups.updates.insert(id, OwnerUpdate { owner: owner(id, 0), rows: Default::default() });
                }
            }
            _ => {}
        }
    }
    let mut expected: BTreeMap<_, _> = seed.into_iter().map(|o| (o.id, o)).collect();
    expected.extend(groups.updates.iter().map(|(&id, update)| (id, update.owner)));
    (groups, expected)
}
pub fn run() {
    let args: Vec<_> = std::env::args().filter(|s| s != "--bench").collect();
    let case = &args[1];
    let parts: Vec<_> = case.split('-').collect();
    let count: usize = parts[0].parse().unwrap();
    let mask: u8 = parts[2].parse().unwrap();
    let active = ActiveGroups::from_mask(mask).unwrap();
    let n: usize = args[2].parse().unwrap();
    let (groups, oracle) = fixture(count, parts[1]);
    let expected: Vec<_> = oracle.into_values().filter(|o| o.groups.mask() & mask != 0).map(|o| o.id).collect();
    let objects = count * 2 + 3;
    assert_eq!(groups.participants(ActiveGroups::from_mask(mask & 3).unwrap(), objects), Some(expected.clone()));
    let identity: Vec<_> = expected.iter().flat_map(|id| id.to_le_bytes()).collect();
    let fingerprint = twox_hash::XxHash3_128::oneshot(&identity);
    let length = expected.len();
    let begin = Instant::now();
    for _ in 0..n {
        black_box(black_box(&groups).participants(black_box(active), black_box(objects)));
    }
    let ns = begin.elapsed().as_nanos();
    assert_eq!(groups.participants(ActiveGroups::from_mask(mask & 3).unwrap(), objects), Some(expected));
    println!(
        "{{\"case\":\"{case}\",\"iterations\":{n},\"ns\":{ns},\"fingerprint\":{fingerprint},\"length\":{length}}}"
    );
}
