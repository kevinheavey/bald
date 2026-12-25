//! What a re-place leaves without a use: the bodies, names and data of
//! functions and data the edit removed or shortened, and the bodies that
//! outgrown functions' slots called before. A full link has none of them, so
//! their old bytes must not stay in the output.
use bald_wasm_replace_check::indices::{BodyIndex, Claimed, FunctionIndex};
use bald_wasm_replace_image::{Image, append::thunk, edit::Writes};
use bald_wasm_replace_state::{Object, State};
use bald_wasm_room::uleb;
use hashbrown::{HashMap, HashSet};

/// Overwrite what the `replaced` objects of `state` had in the image and
/// nothing uses after a patch that placed `bodies` and claimed data
/// (`claimed`), and made `writes`. `offered` says whether an input the state
/// does not name fully may define a name. Returns the function indices that
/// no longer have a name.
pub fn blank(
    image: &Image<'_>,
    (state, replaced): (&State, &HashSet<usize>),
    (bodies, claimed): (&HashSet<u32>, &Claimed),
    offered: impl Fn(&str) -> bool,
    writes: &mut Writes,
) -> HashSet<u64> {
    let old = || state.objects.iter().enumerate().filter(|(o, _)| replaced.contains(o)).map(|(_, object)| object);
    let unchanged = || state.objects.iter().enumerate().filter(|(o, _)| !replaced.contains(o)).map(|(_, o)| o);
    // Data first by what the patch claimed, which leaves nothing in most.
    let mut room: Vec<_> = old().flat_map(|o| &o.data).filter(|d| d.size != 0).collect();
    room.sort_unstable_by_key(|d| d.address);
    let taken = claimed.ranges();
    let free = without(room.iter().map(|d| (d.address, d.address.saturating_add(d.size))), &taken);
    let gone: Vec<_> = old().flat_map(|o| &o.functions).filter(|f| !bodies.contains(&f.body)).collect();
    let written: HashSet<u64> = writes.iter().map(|(at, _)| *at).collect();
    let mut dead: HashSet<u32> = HashSet::new();
    if !gone.is_empty() || !free.is_empty() {
        // A global name an unchanged input refers to or defines may bind here.
        let global = gone.iter().filter(|f| !f.local).map(|f| f.name.as_str());
        let left = |d: &&&bald_wasm_replace_state::Data| !d.local && !within(&taken, d.address);
        let mut names: HashSet<&str> = global.chain(room.iter().filter(left).map(|d| d.name.as_str())).collect();
        let mut held: HashSet<&str> = HashSet::new();
        // The program has many names and few are sought: most are told apart without hashing them.
        let shapes = names.iter().fold(0, |shapes, name| shapes | shape(name));
        for name in unchanged().flat_map(global_names) {
            if shapes & shape(name) != 0
                && let Some(name) = names.take(name)
            {
                held.insert(name);
            }
        }
        held.extend(names.into_iter().filter(|name| image.export_names.contains(name) || offered(name)));
        let mut sole: HashSet<u32> = gone.iter().map(|f| f.body).collect();
        unchanged().flat_map(|o| &o.functions).for_each(|f| _ = sole.remove(&f.body));
        let stays = |f: &&&bald_wasm_replace_state::Function| {
            (!f.local && held.contains(f.name.as_str()))
                || !sole.contains(&f.body)
                || image.exports.contains(&BodyIndex(f.body).function(image.import_count).0)
        };
        let staying: HashSet<u32> = gone.iter().filter(stays).map(|f| f.body).collect();
        dead.extend(gone.iter().map(|f| f.body).filter(|body| !staying.contains(body)));
        let strings = state.strings.iter().map(|&(at, len)| (at, at.saturating_add(len)));
        let theirs = unchanged().flat_map(|o| &o.data);
        let named = room.iter().copied().filter(|d| left(&d) && held.contains(d.name.as_str()));
        let data = theirs.chain(named).map(|d| (d.address, d.address.saturating_add(d.size)));
        // Only what may overlap the free parts, not all that the program has.
        let mut busy: Vec<(u64, u64)> = strings.chain(data).filter(|&range| overlaps(&free, range)).collect();
        busy.sort_unstable();
        for (start, end) in without(free.into_iter(), &busy) {
            let len = (end - start) as usize;
            if let Some(at) = image.data_at(start, len).filter(|_| image.data(start, len) != Some(&vec![0; len])) {
                writes.push((at as u64, vec![0; len]));
            }
        }
    }
    let moved = old().flat_map(|o| &o.functions).map(|f| f.body);
    let moved = moved.filter(|&b| {
        dead.contains(&b) || image.body(BodyIndex(b)).is_some_and(|(at, _)| written.contains(&(at as u64)))
    });
    let targets: HashMap<u32, u32> =
        moved.filter_map(|slot| Some((called(image, BodyIndex(slot))?.body(image.import_count)?.0, slot))).collect();
    dead.extend(orphans(image, state, targets));
    let mut unnamed = HashSet::new();
    for &body in &dead {
        let Some((at, len)) = image.body(BodyIndex(body)).filter(|&(_, len)| len > 2) else { continue };
        // No locals, `unreachable`, and its slot's `nop`s and `end`.
        let mut trap = vec![0x01; len];
        trap[..2].fill(0);
        trap[len - 1] = 0x0b;
        writes.push((at as u64, trap));
        unnamed.insert(u64::from(BodyIndex(body).function(image.import_count).0));
    }
    unnamed
}

/// The global names `object` refers to or defines, placed or not.
fn global_names(object: &Object) -> impl Iterator<Item = &str> {
    let functions = object.functions.iter().filter(|f| !f.local).map(|f| f.name.as_str());
    let data = object.data.iter().filter(|d| !d.local).map(|d| d.name.as_str());
    let others = object.uses.iter().chain(&object.dead).chain(&object.bound).map(String::as_str);
    functions.chain(data).chain(others)
}

/// A bit for the length and the last byte of `name`: names with different ones differ.
fn shape(name: &str) -> u64 {
    1 << ((name.len() + 7 * usize::from(name.as_bytes().last().copied().unwrap_or(0))) % 64)
}

/// Whether one of the sorted, disjoint `ranges` overlaps `start..end`.
fn overlaps(ranges: &[(u64, u64)], (start, end): (u64, u64)) -> bool {
    let next = ranges.partition_point(|&(_, to)| to <= start);
    ranges.get(next).is_some_and(|&(from, _)| from < end)
}

/// Whether a range of the sorted, disjoint `ranges` holds `at`.
fn within(ranges: &[(u64, u64)], at: u64) -> bool {
    let next = ranges.partition_point(|&(start, _)| start <= at);
    next.checked_sub(1).is_some_and(|i| at < ranges[i].1)
}

/// The parts of `ranges` (start, end) no range of `busy` overlaps; both are
/// sorted by start, and either may overlap itself.
fn without(ranges: impl Iterator<Item = (u64, u64)>, busy: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let (mut out, mut busy, mut done) = (Vec::new(), busy.iter().copied().peekable(), 0);
    for (start, end) in ranges {
        let mut at = start.max(done);
        while at < end {
            match busy.peek() {
                Some(&(_, to)) if to <= at => _ = busy.next(),
                Some(&(from, to)) if from <= at => at = to,
                next => {
                    let stop = next.map_or(end, |&(from, _)| from.min(end));
                    out.push((at, stop));
                    at = stop;
                }
            }
        }
        done = done.max(at);
    }
    out
}

/// The function `body` calls, when it is the slot of an outgrown function.
fn called(image: &Image<'_>, body: BodyIndex) -> Option<FunctionIndex> {
    let bytes = image.body_bytes(body)?;
    let mut at = 1;
    while *bytes.get(at)? == 0x20 {
        at += 1;
        uleb(bytes, &mut at)?;
    }
    (bytes[at] == 0x10).then(|| at += 1)?;
    let target = FunctionIndex(u32::try_from(uleb(bytes, &mut at)?).ok()?);
    (thunk(image, image.body_type(body)?, target, bytes.len())? == bytes).then_some(target)
}

/// Those of `targets` (a body, and the slot that called it) an earlier patch
/// moved an outgrown function to: no input's, of the slot's name.
fn orphans(image: &Image<'_>, state: &State, mut targets: HashMap<u32, u32>) -> Vec<u32> {
    if !targets.is_empty() {
        state.objects.iter().flat_map(|o| &o.functions).for_each(|f| _ = targets.remove(&f.body));
    }
    if targets.is_empty() {
        return Vec::new();
    }
    let index = |body: u32| BodyIndex(body).function(image.import_count).0;
    let wanted = targets.iter().flat_map(|(&body, &slot)| [index(body), index(slot)]).collect();
    let names = image.function_names(&wanted).unwrap_or_default();
    let name = |body: u32| names.get(&index(body));
    targets.into_iter().filter(|&(body, slot)| name(body).is_some() && name(body) == name(slot)).map(|t| t.0).collect()
}

#[test]
fn free_ranges_leave_out_every_busy_byte() {
    let busy = [(2, 4), (3, 6), (8, 9), (20, 30)];
    assert_eq!(
        without([(0, 10), (5, 12), (22, 25), (28, 40)].into_iter(), &busy),
        [(0, 2), (6, 8), (9, 10), (10, 12), (30, 40)]
    );
    assert_eq!(without([(1, 3)].into_iter(), &[]), [(1, 3)]);
    assert!(within(&[(2, 4), (8, 9)], 3) && !within(&[(2, 4), (8, 9)], 4) && !within(&[], 0));
    let free = [(2, 4), (8, 9)];
    for (range, expected) in [((0, 2), false), ((0, 3), true), ((3, 20), true), ((4, 8), false), ((9, 12), false)] {
        assert_eq!(overlaps(&free, range), expected, "{range:?}");
    }
    assert!(!overlaps(&[], (0, 9)));
}
