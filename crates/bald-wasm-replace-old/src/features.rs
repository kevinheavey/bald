//! Preserve features of retained code and add requirements of new bodies.
use bald_wasm_binary::binary::{Reader, name, section, uint};
use bald_wasm_object::object::{FeaturePolicy, Object};
use bald_wasm_replace_image::{Image, edit::Writes};
use bald_wasm_replace_state::Object as Record;
use std::borrow::Cow;
use std::collections::{BTreeSet, HashSet};

/// Debug edits can append to the plan, leaving its existing replacement tail intact.
pub struct DebugWrites<'a>(&'a mut Writes);

impl DebugWrites<'_> {
    pub fn push(&mut self, write: (u64, Vec<u8>)) {
        self.0.push(write);
    }
    pub fn extend(&mut self, writes: Writes) {
        self.0.extend(writes);
    }
}

pub struct MetadataShifts<'a> {
    writes: &'a mut Writes,
    features: (Option<usize>, u64),
    names: (Option<usize>, u64),
}
impl MetadataShifts<'_> {
    /// Apply the later feature displacement first, while positions still
    /// refer to the old image. Then account for the earlier name section.
    #[inline]
    pub fn plan_debug<T>(self, plan: impl FnOnce(DebugWrites<'_>) -> Result<T, String>) -> Result<T, String> {
        let start = self.writes.len();
        let result = plan(DebugWrites(self.writes))?;
        for (end, shift) in [self.features, self.names] {
            bald_wasm_replace_image::shifted(&mut self.writes[start..], end, shift);
        }
        Ok(result)
    }
}

/// Declines where a full link's check of the features the inputs use and
/// disallow, now the `kept` ones of `had` and the `new`, could refuse them,
/// and where it could drop a feature or producer: a patch only adds.
pub fn check<'a>(
    opts: &bald_wasm_options::Options,
    had: &'a [Record],
    kept: impl Iterator<Item = &'a Record> + Clone,
    new: impl Iterator<Item = &'a Object<'a>> + Clone,
) -> Result<(), String> {
    let (mut used, mut disallowed) = (HashSet::new(), HashSet::new());
    for object in kept.clone() {
        used.extend(object.features.iter().map(String::as_str));
        disallowed.extend(object.disallowed.iter().map(String::as_str));
    }
    for object in new.clone() {
        for (policy, feature) in &object.features {
            match policy {
                FeaturePolicy::Used if opts.features.as_ref().is_some_and(|allowed| !allowed.contains(feature)) => {
                    return Err(format!("{}: feature {feature} needs a full link's check", object.name));
                }
                FeaturePolicy::Used => used.insert(feature.as_str()),
                FeaturePolicy::Disallowed => disallowed.insert(feature.as_str()),
            };
        }
    }
    if opts.diagnostics.check_features {
        let shared = opts.shared_memory().then_some("shared-mem");
        if let Some(feature) = disallowed.iter().find(|&&feature| used.contains(feature) || shared == Some(feature)) {
            return Err(format!("an input disallows feature {feature}, which the link uses"));
        }
    }
    let name = |object: &'a Object<'a>| bald_input_name::stable_input_name(&object.name);
    let features = |o: &'a Object<'a>| {
        let used = o.features.iter().filter(|(policy, _)| *policy == FeaturePolicy::Used);
        used.map(move |(_, feature)| (feature.as_str(), name(o)))
    };
    let recorded = |o: &'a Record| o.features.iter().map(|feature| (feature.as_str(), o.name.as_str().into()));
    if let Some(feature) =
        droppable(had.iter().flat_map(recorded), kept.clone().flat_map(recorded).chain(new.clone().flat_map(features)))
    {
        return Err(format!("a full link may drop feature {feature}"));
    }
    let recorded = |o: &'a Record| (o.producers != 0).then(|| (o.producers, o.name.as_str().into()));
    let producers = new.map(|o| (bald_wasm_replace_facts::producers(o), name(o))).filter(|&(hash, _)| hash != 0);
    match droppable(had.iter().filter_map(recorded), kept.filter_map(recorded).chain(producers)) {
        Some(_) => Err("a full link may drop a producer".into()),
        None => Ok(()),
    }
}

/// Nor does a patch merge producers: they must be those the link had.
pub fn same_producers<'a>(
    had: &[Record],
    kept: impl Iterator<Item = &'a Record>,
    new: impl Iterator<Item = &'a Object<'a>>,
) -> Result<(), String> {
    let now = kept.map(|o| o.producers).chain(new.map(bald_wasm_replace_facts::producers));
    let had: HashSet<u64> = had.iter().map(|o| o.producers).filter(|&hash| hash != 0).collect();
    (now.filter(|&hash| hash != 0).collect::<HashSet<_>>() == had)
        .then_some(())
        .ok_or_else(|| "producers changed".into())
}

/// A claim of the inputs a link `had`, or has `now`, that may go with an
/// archive member. A claim stays while a direct input makes it. Where none
/// did, it stays with the members that make it, whose retiring is checked,
/// unless the edit changed them.
fn droppable<'a, C: Copy + Eq + std::hash::Hash>(
    had: impl Iterator<Item = (C, Cow<'a, str>)>,
    now: impl Iterator<Item = (C, Cow<'a, str>)>,
) -> Option<C> {
    let member = |(_, name): &(C, Cow<'a, str>)| name.ends_with(')');
    let (had_members, had): (HashSet<_>, HashSet<_>) = had.partition(member);
    let (members, now): (HashSet<_>, HashSet<_>) = now.partition(member);
    let claims = |of: HashSet<(C, Cow<'a, str>)>| of.into_iter().map(|(claim, _)| claim).collect::<HashSet<C>>();
    let mut lost: HashSet<C> = had_members.difference(&members).map(|&(claim, _)| claim).collect();
    lost.extend(claims(had));
    let (had_members, now) = (claims(had_members), claims(now));
    lost.extend(claims(members).difference(&had_members));
    lost.into_iter().find(|claim| !now.contains(claim))
}

/// Add the features `inputs` use to the module's, if `enabled`.
pub fn merge<'a, 'w>(
    image: &Image<'_>,
    bytes: &[u8],
    writes: &'w mut Writes,
    (size, names_end): (u64, Option<usize>),
    inputs: impl Iterator<Item = &'a Object<'a>>,
    enabled: bool,
) -> Result<(u64, MetadataShifts<'w>), String> {
    let delta = size.wrapping_sub(bytes.len() as u64);
    let mut shifts = MetadataShifts { writes, features: (None, 0), names: (names_end, delta) };
    if !enabled {
        return Ok((size, shifts));
    }
    let mut features = BTreeSet::new();
    let mut start = bytes.len();
    let mut end = start;
    for &s in image.sections.iter().filter(|s| s.id == 0) {
        if let Some((b"target_features", contents)) = bald_wasm_room::custom_name(bytes, s) {
            start = s.start;
            end = s.end;
            let mut r = Reader::new(&bytes[contents..end]);
            for _ in 0..r.u32().map_err(|e| e.to_string())? {
                if r.byte().map_err(|e| e.to_string())? != b'+' {
                    return Err("unexpected feature policy".into());
                }
                features.insert(r.name_ref().map_err(|e| e.to_string())?);
            }
            break;
        }
    }
    let count = features.len();
    for object in inputs {
        for (policy, feature) in &object.features {
            if *policy == FeaturePolicy::Used {
                features.insert(feature.as_str());
            }
        }
    }
    if count == features.len() {
        return Ok((size, shifts));
    }
    let mut payload = Vec::new();
    name(&mut payload, "target_features");
    uint(&mut payload, features.len() as u32);
    for feature in features {
        payload.push(b'+');
        name(&mut payload, feature);
    }
    let mut replacement = Vec::new();
    section(&mut replacement, 0, &payload);
    let growth = replacement.len().checked_sub(end - start).ok_or("unexpected feature section padding")?;
    shifts.features = (Some(end), growth as u64);
    if let Some(names_end) = names_end {
        if start < names_end {
            return Err("features precede names".into());
        }
        // Appending code has already copied the tail following the name section.
        let (_, tail) = shifts.writes.last_mut().ok_or("missing name section edit")?;
        let offset = tail.len() - (bytes.len() - start);
        tail.splice(offset..offset + end - start, replacement);
    } else {
        replacement.extend_from_slice(&bytes[end..]);
        shifts.writes.push((start as u64, replacement));
    }
    Ok((size + growth as u64, shifts))
}

#[test]
fn only_new_debug_edits_shift_in_old_feature_then_name_order() {
    for (features, names, expected) in [
        ((None, 0), (Some(10), 5), [8, 15, 24, 25]),
        ((Some(20), 2), (None, 0), [8, 10, 19, 22]),
        ((Some(20), 2), (Some(10), 5), [8, 15, 24, 27]),
    ] {
        let prefix = vec![(12, vec![1]), (22, vec![2])];
        let mut writes = prefix.clone();
        let shifts = MetadataShifts { writes: &mut writes, features, names };
        let result = shifts.plan_debug(|mut debug| {
            debug.push((8, vec![]));
            debug.extend(vec![(10, vec![]), (19, vec![]), (20, vec![])]);
            Ok(42)
        });
        assert_eq!(result, Ok(42));
        assert_eq!(writes[..2], prefix);
        assert!(writes[2..].iter().map(|w| w.0).eq(expected));
    }
}

#[test]
fn stripping_or_failing_skips_displacement() {
    let mut writes = vec![(22, vec![1])];
    fn shifts(writes: &mut Writes) -> MetadataShifts<'_> {
        MetadataShifts { writes, features: (Some(20), 2), names: (Some(10), 5) }
    }
    let _ = shifts(&mut writes);
    assert_eq!(writes, [(22, vec![1])]);
    let result = shifts(&mut writes).plan_debug(|mut debug| {
        debug.push((30, vec![2]));
        Err::<(), _>("bad DWARF".into())
    });
    assert_eq!(result.unwrap_err(), "bad DWARF");
    assert_eq!(writes, [(22, vec![1]), (30, vec![2])]);
}
