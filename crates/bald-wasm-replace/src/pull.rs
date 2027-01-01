//! Pull-ins: definitions the previous link left out, as unused, that the
//! placed inputs now use. Each comes from the unchanged input that defines
//! it, placed as the link would have: its live chunks stay where they are,
//! and only the chunks the patch comes to use are placed anew.
use crate::{Old, Placing};
use bald_wasm_object::object::Object;
use bald_wasm_replace_check::{
    Names, binds_in_place, competing, indices::ChunkRef, loads_no_other, pulls_chunks_alone,
};
use bald_wasm_replace_image::Image;
use bald_wasm_replace_selection::Inputs;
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
    let record = pull.record.map(|o| &state.objects[o]);
    pulls_chunks_alone(&object, (&pull.name, record), state, opts)?;
    let (bodies, segments) = bald_wasm_replace_old::retained(record, &object);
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
    // The chunks to scan, each from the relocation of that place on.
    let mut work: Vec<(ChunkRef, usize)> = Vec::new();
    for (p, placing) in placings.iter().enumerate() {
        define(&mut defs, p, &placing.object);
        work.extend((0..placing.object.code.len()).map(|ci| (ChunkRef::Code(p, ci), 0)));
        work.extend((0..placing.object.data.len()).map(|di| (ChunkRef::Data(p, di), 0)));
    }
    let records: HashMap<&str, usize> = (state.objects.iter().enumerate()).map(|(o, r)| (r.name.as_str(), o)).collect();
    let mut pulled: hashbrown::HashSet<String> = hashbrown::HashSet::new();
    let mut bound: hashbrown::HashSet<&str> = hashbrown::HashSet::new();
    // Which unchanged inputs define each global name, placed or left out:
    // made once something is pulled.
    let mut definers: Option<HashMap<&str, Vec<usize>>> = None;
    let mut names = Names::default();
    while let Some((current, scanned)) = work.pop() {
        let p = current.object();
        let object = &placings[p].object;
        let chunk = match current {
            ChunkRef::Data(_, i) => &object.data[i],
            ChunkRef::Code(_, i) => &object.code[i],
        };
        let mut uses = Vec::new();
        let mut missing = None;
        for (at, r) in (scanned..).zip(object.relocs(chunk).after(scanned).iter()) {
            if matches!(r.kind, 6 | 8 | 9) {
                continue;
            }
            let Some(s) = object.symbols.get(r.index()) else { continue };
            match (s.kind, s.undefined()) {
                (_, false) => uses.extend(ChunkRef::defined(p, s, object.imports.len())),
                (0 | 1, true) => {
                    let import = object.imports.get(s.index as usize).filter(|_| s.kind == 0);
                    if import.is_some_and(|i| image.imports.contains_key(&(i.module, i.name))) {
                        continue;
                    }
                    let placed = defs.get(s.name).copied();
                    uses.extend(placed);
                    let kept = match s.kind {
                        0 => old.functions.get(s.name).copied().flatten().map(|(_, o)| o),
                        _ => old.data.get(s.name).copied().flatten().map(|(_, o)| o),
                    };
                    let kept = kept.filter(|o| !old.replaced.contains(o));
                    let had = placed.is_some() || kept.is_some();
                    if !had && s.weak() {
                        return Err(format!("a weak reference to {} cannot load a member", s.name));
                    }
                    if !had {
                        missing = Some((s.name, at));
                        break;
                    }
                    if bound.contains(s.name) {
                        continue;
                    }
                    let record = match &placings[p].pulled {
                        Some(pull) => pull.record,
                        None => records.get(bald_input_name::stable_input_name(&object.name).as_ref()).copied(),
                    };
                    let owner = match placed.map(|chunk| &placings[chunk.object()]) {
                        Some(Placing { pulled: Some(pull), .. }) => Some(pull.name.as_str().into()),
                        Some(placing) => Some(bald_input_name::stable_input_name(&placing.object.name)),
                        None => kept.map(|o| state.objects[o].name.as_str().into()),
                    };
                    let record = record.map(|o| &state.objects[o]);
                    if !binds_in_place(inputs, (s.name, s.weak()), record, owner.as_deref()) {
                        return Err(format!("a new reference to {} may load an archive's definition", s.name));
                    }
                    bound.extend((!s.weak()).then_some(s.name));
                }
                _ => {}
            }
        }
        if let Some((name, scanned)) = missing {
            // Its definer joins the placings, and this chunk is scanned on:
            // a direct input that left it out, or else an archive's member.
            let several = || Err(format!("several inputs left out a definition of {name}"));
            let (pull, input) = match dead.get(name) {
                _ if let Some(input) = inputs.unsearched() => return Err(format!("{input} may define {name}")),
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
            // A name another input defines too, even left out, is the link's to
            // choose: a weak copy loses to a strong one the link would load.
            let definers = definers.get_or_insert_with(|| state.definers(|o| old.replaced.contains(&o)));
            let own = added.pulled.as_ref().and_then(|p| p.record);
            let elsewhere = |n: &str| definers.get(n).is_some_and(|os| os.iter().any(|&o| Some(o) != own));
            let mut defined = added.object.symbols.iter().filter(|s| s.kind <= 1 && !s.local() && !s.undefined());
            if let Some(s) = defined.find(|s| elsewhere(s.name)) {
                return Err(format!("`{}` has several definitions for the link to choose among", s.name));
            }
            if let Some(member) = added.pulled.as_ref().filter(|p| p.record.is_none()) {
                // Without collection a link keeps all of a member it loads,
                // with the imports that needs, not the chunks in use.
                if !opts.module.gc.enabled() {
                    return Err(format!("the link would keep all of {}, which it did not have", member.name));
                }
                let has = |n: &str| old.functions.contains_key(n) || old.data.contains_key(n) || defs.contains_key(n);
                let joined = |m: &String| loaded(m) || pulled.contains(m);
                loads_no_other(inputs, (&member.name, &added.object), |n| has(n) || elsewhere(n), joined)?;
                let names = names.of(placings.iter().map(|p| &p.object), (state, &old.replaced));
                if let Some(rival) = competing(inputs, (&member.name, name), &added.object, names, has) {
                    return Err(format!("{rival} competes with a definition another input has or may have"));
                }
            }
            placings.push(added);
            define(&mut defs, at, &placings[at].object);
            work.push((current, scanned));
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
            work.push((target, 0));
        }
    }
    Ok(())
}
