//! Pull-ins: definitions the previous link left out, as unused, that the
//! placed inputs now use. Each comes from the unchanged input that defines
//! it, placed as the link would have: its live chunks stay where they are,
//! and only the chunks the patch comes to use are placed anew.
use crate::{Old, Placing};
use bald_wasm_object::object::Object;
use bald_wasm_replace_check::{Inputs, adds_exports, indices::ChunkRef};
use bald_wasm_replace_image::Image;
use bald_wasm_replace_state::State;
use hashbrown::HashMap;

/// An input a patch pulls from: its record in the state, if the link
/// placed anything of it, and its stable name.
pub(crate) struct Pull {
    pub record: Option<usize>,
    pub name: String,
}

/// A pulled object's placing, its live chunks where its record has them.
fn placing<'a>(
    opts: &bald_wasm_options::Options,
    state: &State,
    pull: Pull,
    (path, bytes): (String, &'a [u8]),
) -> Result<Placing<'a>, String> {
    let object = bald_wasm_parse::parse::parse_for_link(opts, path.clone(), bytes)
        .map_err(|_| format!("{path} does not parse"))?;
    let mut functions = HashMap::new();
    let mut data = HashMap::new();
    if let Some(record) = pull.record.map(|o| &state.objects[o]) {
        for f in &record.functions {
            bald_wasm_replace_image::unique(&mut functions, (f.name.as_str(), f.local), f.body);
        }
        for d in &record.data {
            bald_wasm_replace_image::unique(&mut data, (d.name.as_str(), d.local), d.address);
        }
    } else {
        let exported = adds_exports(&object, opts);
        if exported || !object.constructors.is_empty() || !object.comdats.is_empty() {
            return Err(format!("{} would bring constructors, exports or COMDATs", pull.name));
        }
    }
    let mut bodies = vec![None; object.code.len()];
    let mut segments = vec![None; object.data.len()];
    for s in object.symbols.iter().filter(|s| !s.undefined() && !s.name.is_empty()) {
        match s.kind {
            0 => {
                let Some(ci) = (s.index as usize).checked_sub(object.imports.len()) else { continue };
                if let (Some(slot), Some(&Some(body))) = (bodies.get_mut(ci), functions.get(&(s.name, s.local()))) {
                    *slot = Some(crate::Placement::Retained(crate::BodyIndex(body)));
                }
            }
            1 => {
                if let (Some(slot), Some(&Some(at))) =
                    (segments.get_mut(s.index as usize), data.get(&(s.name, s.local())))
                {
                    *slot = Some(crate::SegmentPlacement::Existing(at - s.offset));
                }
            }
            _ => {}
        }
    }
    let (code, data) = (object.code.len(), object.data.len());
    Ok(Placing {
        object,
        bodies,
        segments,
        same: vec![false; code],
        pulled: Some(pull),
        want: (vec![false; code], vec![false; data]),
    })
}

/// Where a defined name is among the placings: the first definition.
fn define(defs: &mut HashMap<String, ChunkRef>, p: usize, object: &Object<'_>) {
    for s in object.symbols.iter().filter(|s| !s.undefined() && !s.local() && !s.name.is_empty()) {
        if let Some(chunk) = ChunkRef::defined(p, s, object.imports.len()) {
            defs.entry(s.name.to_owned()).or_insert(chunk);
        }
    }
}

/// Add the inputs that define what the placings use but the link does
/// not have, wanting just the chunks the placings come to use.
pub(crate) fn pull<'a>(
    opts: &bald_wasm_options::Options,
    image: &Image<'_>,
    (state, old): (&State, &Old<'_>),
    placings: &mut Vec<Placing<'a>>,
    inputs: &dyn Inputs<'a>,
) -> Result<(), String> {
    let dead = state.left_out();
    let mut defs = HashMap::new();
    let mut work = Vec::new();
    for (p, placing) in placings.iter().enumerate() {
        define(&mut defs, p, &placing.object);
        work.extend((0..placing.object.code.len()).map(|ci| ChunkRef::Code(p, ci)));
        work.extend((0..placing.object.data.len()).map(|di| ChunkRef::Data(p, di)));
    }
    let records: HashMap<&str, usize> = (state.objects.iter().enumerate()).map(|(o, r)| (r.name.as_str(), o)).collect();
    let mut pulled: hashbrown::HashSet<String> = hashbrown::HashSet::new();
    while let Some(current) = work.pop() {
        let p = current.object();
        let object = &placings[p].object;
        let chunk = match current {
            ChunkRef::Data(_, i) => &object.data[i],
            ChunkRef::Code(_, i) => &object.code[i],
        };
        let mut uses = Vec::new();
        let mut missing = None;
        for r in object.relocs(chunk).iter().filter(|r| !matches!(r.kind, 6 | 8 | 9)) {
            let Some(s) = object.symbols.get(r.index()) else { continue };
            match (s.kind, s.undefined()) {
                (_, false) => uses.extend(ChunkRef::defined(p, s, object.imports.len())),
                (0 | 1, true) => {
                    let import = object.imports.get(s.index as usize).filter(|_| s.kind == 0);
                    if import.is_some_and(|i| image.imports.contains_key(&(i.module, i.name))) {
                        continue;
                    }
                    if let Some(&chunk) = defs.get(s.name) {
                        uses.push(chunk);
                        continue;
                    }
                    let had = match s.kind {
                        0 => bald_wasm_replace_image::kept(&old.functions, &old.replaced, s.name).is_some(),
                        _ => bald_wasm_replace_image::kept(&old.data, &old.replaced, s.name).is_some(),
                    };
                    if !had && s.weak() {
                        return Err(format!("a weak reference to {} cannot load a member", s.name));
                    }
                    if !had {
                        missing = Some(s.name);
                        break;
                    }
                }
                _ => {}
            }
        }
        if let Some(name) = missing {
            // Its definer joins the placings, and this chunk is scanned again:
            // a direct input that left it out, or else an archive's member.
            let several = || Err(format!("several inputs left out a definition of {name}"));
            let (pull, input) = match dead.get(name) {
                Some(None) => return several(),
                // A member defining it too may be the link's choice.
                Some(&Some(_)) if !inputs.members(name).is_empty() => return several(),
                Some(&Some(o)) => {
                    let record = &state.objects[o].name;
                    let input = inputs.open(record).ok_or_else(|| format!("{record} is not an input now"))?;
                    (Pull { record: Some(o), name: record.clone() }, input)
                }
                None => {
                    let (member, bytes) = inputs.member(name).ok_or_else(|| format!("{name} is not defined"))?;
                    let pull = Pull { record: records.get(member.as_str()).copied(), name: member.clone() };
                    (pull, (member, bytes))
                }
            };
            // Nor does a loaded member record the definitions it left out.
            let loaded = |m: &String| records.get(m.as_str()).is_some_and(|o| !old.replaced.contains(o));
            if inputs.members(name).iter().any(|m| *m != pull.name && loaded(m)) {
                return several();
            }
            if pull.record.is_some_and(|o| old.replaced.contains(&o)) || !pulled.insert(pull.name.clone()) {
                return Err(format!("{name} is not defined where it was"));
            }
            let at = placings.len();
            let added = placing(opts, state, pull, input)?;
            if let Some(member) = added.pulled.as_ref().filter(|p| p.record.is_none()) {
                // Even a weak definition would shadow an existing one; and the
                // link extracts members in archive symbol-table order: a name
                // the placings use that an earlier member defines comes from it.
                let used: hashbrown::HashSet<&str> =
                    placings.iter().flat_map(|p| &p.object.symbols).filter(|s| s.undefined()).map(|s| s.name).collect();
                // A name an unchanged input refers to bound to nothing it defines.
                let refs: hashbrown::HashSet<&str> = (state.objects.iter().enumerate())
                    .filter(|(o, _)| !old.replaced.contains(o))
                    .flat_map(|(_, r)| r.uses.iter().map(String::as_str))
                    .collect();
                let has = |n| {
                    old.functions.contains_key(n)
                        || old.data.contains_key(n)
                        || defs.contains_key(n)
                        || refs.contains(n)
                };
                let other = |n| n != name && used.contains(n) && inputs.member(n).is_none_or(|(m, _)| m != member.name);
                let mut defined = added.object.symbols.iter().filter(|s| !s.local() && !s.undefined());
                if let Some(s) = defined.find(|s| has(s.name) || other(s.name)) {
                    return Err(format!("{} competes with a definition another input has or may have", s.name));
                }
            }
            placings.push(added);
            define(&mut defs, at, &placings[at].object);
            work.push(current);
        }
        for target in uses {
            let placing = &mut placings[target.object()];
            let Some(pull) = &placing.pulled else { continue };
            let (wanted, placed) = match target {
                ChunkRef::Data(_, ci) => (&mut placing.want.1[ci], placing.segments[ci].is_some()),
                ChunkRef::Code(_, ci) => (&mut placing.want.0[ci], placing.bodies[ci].is_some()),
            };
            if *wanted || placed {
                continue;
            }
            // A loaded input's chunk without a place must be one it left out.
            if pull.record.is_some_and(|o| !target.unplaced(&state.objects[o])) {
                return Err(format!("a chunk of {} has no place the state knows", pull.name));
            }
            if let ChunkRef::Data(_, ci) = target
                && (placing.object.data_passive[ci] || placing.object.data[ci].tls)
            {
                return Err(format!("{} has passive or thread-local data", pull.name));
            }
            *wanted = true;
            work.push(target);
        }
    }
    Ok(())
}
