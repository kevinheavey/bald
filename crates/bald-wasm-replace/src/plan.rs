//! Plan a re-placing patch: where every function and datum of the inputs
//! it replaces goes, and the bytes to write.
use crate::{BodyIndex, FunctionIndex, Old, Placement, Placing, Plan, Resolver, SegmentPlacement};
use bald_wasm_object::object::{Chunk, Object};
use bald_wasm_replace_check::{producers, used_features};
use bald_wasm_replace_image::{Image, append::padded, append::thunk, find_local};
use bald_wasm_replace_state::State;
use hashbrown::HashSet;

/// A function's or datum's bytes, relocated.
fn relocated(
    resolver: &mut Resolver<'_, '_>,
    oi: usize,
    placing: &Placing<'_>,
    chunk: &Chunk,
) -> Result<Vec<u8>, String> {
    let mut bytes = chunk.bytes.to_vec();
    for r in placing.object.relocs(chunk).iter() {
        let value = resolver.value(oi, placing, &r)?;
        let field = bytes.get_mut(r.offset..r.offset + r.width()).ok_or("a relocation lies outside its chunk")?;
        r.write_value(field, value).map_err(|e| e.to_string())?;
    }
    Ok(bytes)
}

/// The patch for `inputs` (path, bytes), replacing the `replaced` inputs
/// the state names, over `bytes`, the output as `state` describes it.
pub fn plan<'a>(
    opts: &bald_wasm_options::Options,
    bytes: &[u8],
    state: &State,
    replaced: &HashSet<&str>,
    inputs: &[(String, &'a [u8])],
    pull_from: &dyn bald_wasm_replace_check::Inputs<'a>,
) -> Result<Plan, String> {
    let image = Image::read(bytes)?;
    let old = Old::of(state, replaced, &image);
    let mut placings = Vec::new();
    for (path, data) in inputs {
        let object = bald_wasm_parse::parse::parse_for_link(opts, path.clone(), data)
            .map_err(|_| format!("{path} does not parse"))?;
        if object.data_passive.iter().any(|&p| p) || object.data.iter().any(|d| d.tls) {
            return Err(format!("{path} has passive or thread-local data"));
        }
        let (code, data) = (object.code.len(), object.data.len());
        placings.push(Placing {
            object,
            bodies: vec![None; code],
            segments: vec![None; data],
            same: vec![false; code],
            pulled: None,
            want: (vec![true; code], vec![true; data]),
        });
    }
    let named: Vec<&str> = opts.exports.iter().chain(&opts.export_if_defined).map(String::as_str).collect();
    let objects = old.roots_keep_their_slots(placings.iter().map(|p| &p.object).collect())?;
    let dynamic = opts.export_dynamic.then_some(&image.export_names);
    let witnesses = bald_wasm_replace_check::bindings(
        state,
        replaced,
        &objects,
        image.import_count != 0,
        (opts.export_all, &named, dynamic),
        pull_from,
    )?;
    let owned: HashSet<u32> = old.owned.values().copied().chain(old.locals.values().flatten().copied()).collect();
    // Functions keep their slots by name; global data its address.
    let mut taken = HashSet::new();
    // Data addresses claimed: no second datum takes one an old field names.
    let mut claimed = bald_wasm_replace_check::indices::Claimed::default();
    for placing in &mut placings {
        let object = &placing.object;
        let unit = bald_input_name::stable_input_name(&object.name);
        for s in object.symbols.iter().filter(|s| !s.undefined() && !s.name.is_empty()) {
            match s.kind {
                0 => {
                    let Some(ci) = (s.index as usize).checked_sub(object.imports.len()) else { continue };
                    // A name an unchanged input defines too is the same item:
                    // this copy goes last, references keep the one they have.
                    let slot = match s.local() {
                        true => find_local(&old.locals, &unit, s.name),
                        false => old.owned.get(s.name).copied(),
                    };
                    // A slot keeps its type: one of another (a renumbered closure's) goes last.
                    let typed = |slot: &u32| {
                        let ty = image.body_type(BodyIndex(*slot));
                        ty.is_some_and(|t| object.type_info.equivalent(object.functions[ci], &image.types, t))
                    };
                    if let Some(slot) = slot.filter(typed).filter(|&slot| taken.insert(slot)) {
                        placing.bodies[ci] = Some(Placement::Retained(BodyIndex(slot)));
                    }
                }
                1 => {
                    // Local data keeps its place only in a segment the link
                    // bounds, where moving it would leave its bounds.
                    let bounded =
                        || object.data_names.get(s.index as usize).is_some_and(|n| bald_wasm_replace_check::bounded(n));
                    let address = match s.local() {
                        false => old.owned_data.get(s.name).copied(),
                        true if bounded() => old.local_data.get(s.name).copied().flatten(),
                        true => None,
                    };
                    if let Some(address) = address {
                        // Unchanged inputs may hold this address: its datum
                        // stays there, moves if none does, or the patch is declined.
                        let di = s.index as usize;
                        let len = object.data.get(di).ok_or("missing data segment")?.bytes.len() as u64;
                        match address.checked_sub(s.offset).filter(|&base| old.room.fits(base, len)) {
                            Some(base) => claimed.retain(&mut placing.segments[di], base, len)?,
                            None if old.movable(opts, s, object) => {}
                            None => return Err(format!("{} outgrew its data's place", s.name)),
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let mut resolver = Resolver {
        new_types: Vec::new(),
        new_table: Vec::new(),
        image: &image,
        old: &old,
        types: Default::default(),
        functions: Default::default(),
        data: Default::default(),
    };
    // A slotted function whose bytes outside its relocated fields are its slot's
    // is the same function: what its fields hold says where its local targets are.
    for placing in &mut placings {
        for ci in 0..placing.object.code.len() {
            let Some(slot) = placing.bodies[ci] else { continue };
            let (at, len) = image.body(slot.index()).ok_or("missing retained function body")?;
            let old_body = &bytes[at..at + len];
            let chunk = &placing.object.code[ci];
            let Some(new) = padded(chunk.bytes, len) else { continue };
            let relocs: Vec<_> = placing.object.relocs(chunk).iter().collect();
            let mut mask = vec![false; len];
            for r in &relocs {
                mask.get_mut(r.offset..r.offset + r.width()).into_iter().flatten().for_each(|m| *m = true);
            }
            if (0..len).any(|i| !mask[i] && new[i] != old_body[i]) {
                continue;
            }
            let mut same = true;
            for r in &relocs {
                let Some(value) = bald_wasm_reloc_decode::decode(&old_body[r.offset..][..r.width()], r.kind) else {
                    same = false;
                    break;
                };
                let symbol = placing.object.symbols.get(r.index());
                match (r.kind, symbol) {
                    // A global weak definition's field holds the link's binding.
                    (3..=5, Some(s)) if !s.undefined() && s.kind == 1 && (s.local() || !s.weak()) => {
                        let base = (value as u64).wrapping_sub(r.addend as u64).wrapping_sub(s.offset) & 0xffff_ffff;
                        let di = s.index as usize;
                        let segment = &mut placing.segments[di];
                        if let Some(have) = segment {
                            same &= have.base() == base;
                        } else {
                            let len = placing.object.data[di].bytes.len() as u64;
                            if old.room.fits(base, len)
                                && old.pooled(&image, &placing.object, di).is_none()
                                && let Some(range) = claimed.claim(base, len)
                            {
                                *segment = Some(SegmentPlacement::Retained(range));
                            } else {
                                same = false;
                            }
                        }
                    }
                    (0, Some(s)) if !s.undefined() && (s.local() || !s.weak()) => {
                        let Some(ci2) = (s.index as usize).checked_sub(placing.object.imports.len()) else { continue };
                        let body = u32::try_from(value).ok().and_then(|i| image.defined(FunctionIndex(i)));
                        match (placing.bodies[ci2], body) {
                            (Some(have), Some(body)) => same &= have.index() == body,
                            // Only a slot the replaced inputs had: another's stays theirs.
                            (None, Some(BodyIndex(body)))
                                if owned.contains(&body)
                                    && image.body_type(BodyIndex(body)).is_some_and(|t| {
                                        placing.object.type_info.equivalent(
                                            placing.object.functions[ci2],
                                            &image.types,
                                            t,
                                        )
                                    })
                                    && taken.insert(body) =>
                            {
                                placing.bodies[ci2] = Some(Placement::Retained(BodyIndex(body)))
                            }
                            _ => same = false,
                        }
                    }
                    _ => {}
                }
            }
            // Any target still unknown is checked when the bytes are.
            placing.same[ci] = same;
        }
    }
    // Read-only constants no function told of, by their bytes.
    for placing in &mut placings {
        for di in 0..placing.object.data.len() {
            let chunk = &placing.object.data[di];
            if placing.segments[di].is_none()
                && let Some(constant) = bald_wasm_replace_old::ReusableConstant::of(&placing.object, di)
            {
                let claim = |at| claimed.claim(at, chunk.bytes.len() as u64).map(SegmentPlacement::Constant);
                let pooled = || old.pooled(&image, &placing.object, di).map(SegmentPlacement::Existing);
                placing.segments[di] = old.constant(constant).and_then(claim).or_else(pooled);
            }
        }
    }
    let replacing = placings.len();
    crate::pull::pull(opts, &image, (state, &old), &mut placings, pull_from)?;
    // The rest is new: in old data left free, or the memory room, zeros needing no bytes.
    let mut memory = state.memory;
    let mut new_data = Vec::new();
    for (oi, placing) in placings.iter_mut().enumerate() {
        for di in 0..placing.segments.len() {
            let alignment_power = placing.object.data[di].alignment().min(32);
            if let Some(base) = placing.segments[di] {
                let aligned = base.base().is_multiple_of(1u64 << alignment_power);
                aligned.then_some(()).ok_or("a retained segment needs greater alignment")?;
                continue;
            }
            if !placing.want.1[di] {
                continue;
            }
            let chunk = &placing.object.data[di];
            let len = chunk.bytes.len() as u64;
            let at = old.place_new((&mut memory, &mut claimed), (oi < replacing, &placing.object, di), len)?;
            placing.segments[di] = Some(at);
            if let SegmentPlacement::New(at) = at
                && (chunk.bytes.iter().any(|&b| b != 0) || !chunk.relocs.is_empty())
            {
                new_data.push((at, oi, di));
            }
        }
    }
    // Bounded data stays where it was, or it would leave its `__start_`/`__stop_` bounds.
    for placing in &placings {
        let names = &placing.object.data_names;
        let moved =
            |di: usize| placing.want.1[di] && !matches!(placing.segments[di], Some(SegmentPlacement::Retained(_)));
        if let Some(name) = (0..names.len()).find(|&di| moved(di) && bald_wasm_replace_check::bounded(names[di])) {
            return Err(format!("data in `{}`, which the link bounds, moves", names[name]));
        }
    }
    // New functions follow the last body.
    let mut next = image.body_count() as u32;
    let mut appended: Vec<(usize, usize)> = Vec::new();
    for (oi, placing) in placings.iter_mut().enumerate() {
        for ci in 0..placing.bodies.len() {
            if placing.bodies[ci].is_none() && placing.want.0[ci] {
                placing.bodies[ci] = Some(Placement::Appended(BodyIndex(next)));
                appended.push((oi, ci));
                next += 1;
            }
        }
    }
    // An export or a table entry names a function by its index.
    let (owned, locals) = (&old.owned, &old.locals);
    let moves = placings.iter().flat_map(|p| {
        let unit = bald_input_name::stable_input_name(&p.object.name);
        let named = p.object.symbols.iter().filter(|s| s.kind == 0 && !s.undefined() && !s.name.is_empty());
        named.map(move |s| {
            let was = if s.local() { find_local(locals, &unit, s.name) } else { owned.get(s.name).copied() };
            let ci = (s.index as usize).checked_sub(p.object.imports.len());
            (s.name, was.map(BodyIndex), ci.and_then(|ci| p.bodies.get(ci).copied().flatten()).map(Placement::index))
        })
    });
    let moved =
        bald_wasm_replace_check::moved(&image.exports, &image.table, image.import_count, state, &old.replaced, moves)?;
    for placing in &placings {
        let object = &placing.object;
        for s in object.symbols.iter().filter(|s| !s.undefined() && !s.local() && !s.name.is_empty()) {
            match s.kind {
                0 => {
                    let ci = (s.index as usize).checked_sub(object.imports.len());
                    if let Some(body) = ci.and_then(|ci| placing.bodies.get(ci).copied().flatten()) {
                        bald_wasm_replace_check::bind(&mut resolver.functions, s, body.index());
                    }
                }
                1 => {
                    if let Some(base) =
                        placing.segments.get(s.index as usize).copied().flatten().map(SegmentPlacement::base)
                    {
                        bald_wasm_replace_check::bind(&mut resolver.data, s, base + s.offset);
                    }
                }
                _ => {}
            }
        }
    }
    // Full links synthesize traps for mismatched calls and reject
    // conflicting external imports. Neither can reuse the original index.
    for p in &placings {
        bald_wasm_replace_check::signatures(&p.object, &image.types, &image.imports, &image.import_types, |name| {
            let kept = || bald_wasm_replace_image::kept(&old.functions, &old.replaced, name).map(BodyIndex);
            let body = bald_wasm_replace_check::binding(resolver.functions.get(name).copied(), kept)?.0 as usize;
            if let Some(ty) = image.body_type(BodyIndex(body as u32)) {
                return Some((&image.types, ty));
            }
            let &(oi, ci) = appended.get(body.checked_sub(image.body_count())?)?;
            let target = &placings[oi].object;
            Some((&target.type_info, target.functions[ci]))
        })?;
    }
    let mut writes = Vec::new();
    let (mut outgrown, mut renamed) = (hashbrown::HashMap::new(), Vec::new());
    let mut new_bodies: Vec<(u32, Vec<u8>, u32)> = Vec::new();
    for (oi, placing) in placings.iter().enumerate() {
        for ci in 0..placing.bodies.len() {
            if !placing.want.0[ci] {
                continue;
            }
            let placement = placing.bodies[ci].ok_or("a live function has no placement")?;
            if placing.pulled.is_some() && matches!(placement, Placement::Retained(_)) {
                continue;
            }
            let new = relocated(&mut resolver, oi, placing, &placing.object.code[ci])?;
            let body = match placement {
                Placement::Appended(body) => {
                    let ty = resolver.type_index(&placing.object, placing.object.functions[ci])?;
                    new_bodies.push((body.0, new, ty.0));
                    continue;
                }
                Placement::Retained(body) => body.0,
            };
            let (at, len) = image.body(BodyIndex(body)).ok_or("missing function body")?;
            let slot = padded(&new, len);
            if placing.same[ci] && slot.as_deref() == Some(&bytes[at..at + len]) {
                continue;
            }
            let ty = resolver.type_index(&placing.object, placing.object.functions[ci])?;
            match slot {
                Some(slot) => writes.push((at as u64, slot)),
                None => {
                    // Outgrown: the body goes last, its slot calls it.
                    let target = next;
                    next += 1;
                    outgrown.insert(body, target);
                    renamed.push((target as usize, (oi, ci)));
                    let call = thunk(
                        &image,
                        image.body_type(BodyIndex(body)).ok_or("missing function type")?,
                        BodyIndex(target).function(image.import_count),
                        len,
                    )
                    .ok_or("an outgrown slot cannot hold a call")?;
                    writes.push((at as u64, call));
                    new_bodies.push((target, new, ty.0));
                }
            }
        }
    }
    new_bodies.sort_by_key(|(body, ..)| *body);
    let wrappers = bald_wasm_replace_old::calls::patch(&image, bytes, state, &moved, &mut writes, |body| {
        let index = (body.0 as usize).checked_sub(image.body_count()).ok_or("missing moved function")?;
        let (oi, ci) = *appended.get(index).ok_or("missing moved function")?;
        let obj = &placings[oi].object;
        let ty = obj.type_info.function(obj.functions[ci]).map_err(|e| e.to_string())?;
        Ok((new_bodies[index].2, ty.params().len(), ty.results().len()))
    })?;
    let mut segments = Vec::new();
    // Kept data takes its new bytes where it lies.
    for (oi, placing) in placings.iter().take(replacing).enumerate() {
        for (di, segment) in placing.segments.iter().enumerate() {
            let Some(retained @ SegmentPlacement::Retained(_)) = segment else { continue };
            if !placing.want.1[di] {
                continue;
            }
            let at = retained.base();
            let contents = relocated(&mut resolver, oi, &placings[oi], &placings[oi].object.data[di])?;
            bald_wasm_replace_image::edit::rewrite_data(&image, bytes, at, contents, &mut writes, &mut segments);
        }
    }
    for &(at, oi, di) in &new_data {
        segments.push((at, relocated(&mut resolver, oi, &placings[oi], &placings[oi].object.data[di])?));
    }
    bald_wasm_replace_image::edit::append_data(&image, bytes, &segments, &mut writes)?;
    let mut placed_at = hashbrown::HashMap::new();
    // Every placed body is named, as is each one an outgrown function moved to.
    let (index, mut names) = (|body: usize| u64::from(image.import_count) + body as u64, Vec::new());
    for (oi, p) in placings.iter().enumerate() {
        let placed = (0..p.bodies.len()).filter(|&ci| p.want.0[ci]);
        let placed = placed.filter_map(|ci| Some((ci, index(p.bodies[ci]?.index().0 as usize))));
        let moved = renamed.iter().filter(|&&(_, (o, _))| o == oi).map(|&(target, (_, ci))| (ci, index(target)));
        bald_wasm_replace_names::names_of(&p.object, placed.chain(moved), opts.diagnostics.demangle, &mut names);
    }
    bald_wasm_replace_image::append::code(&image, bytes, &new_bodies, &mut writes, &mut placed_at)?;
    let (size, names_end) =
        bald_wasm_replace_names::rename(&image, bytes, image.body_count() as u64, &names, &mut writes)?;
    // Each body's code offset, an outgrown one's where it went.
    let code_payload = image.section::<10>().ok_or("no CODE")?.payload;
    let offset = |body: u32| -> Option<u64> {
        let body = outgrown.get(&body).copied().unwrap_or(body);
        let at = placed_at.get(&body).copied().or_else(|| image.body(BodyIndex(body)).map(|b| b.0))?;
        Some((at - code_payload) as u64)
    };
    // A patch only adds features: a full link drops those only replaced units used.
    let kept = (state.objects.iter()).filter(|o| !replaced.contains(o.name.as_str())).flat_map(|o| &o.features);
    let new = placings.iter().flat_map(|p| p.object.features.iter().map(|(_, f)| f));
    let used: HashSet<&str> = kept.chain(new).map(String::as_str).collect();
    if let Some(gone) = (state.objects.iter()).flat_map(|o| &o.features).find(|f| !used.contains(f.as_str())) {
        return Err(format!("feature {gone} is no longer used"));
    }
    // Nor does it merge producers: they must be those the link had.
    let kept = state.objects.iter().filter(|o| !replaced.contains(o.name.as_str())).map(|o| o.producers);
    let new = placings.iter().map(|p| producers(&p.object));
    let hashes = |all: &mut dyn Iterator<Item = u64>| all.filter(|&h| h != 0).collect::<HashSet<u64>>();
    if hashes(&mut kept.chain(new)) != hashes(&mut state.objects.iter().map(|o| o.producers)) {
        return Err("producers changed".into());
    }
    let (size, metadata_shifts) = bald_wasm_replace_old::features::merge(
        &image,
        bytes,
        &mut writes,
        (size, names_end),
        placings.iter().map(|p| &p.object),
        (opts.keep_metadata("target_features") && opts.features.is_none(), opts.features.as_ref()),
    )?;
    let (customs, made) = if opts.sections.strips_debug() {
        (vec![Vec::new(); placings.len()], Vec::new())
    } else {
        metadata_shifts.plan_debug(|writes| {
            crate::dwarf::plan(&image, bytes, state, replaced, &placings, &mut resolver, &offset, writes)
        })?
    };
    let size = bald_wasm_replace_image::append::sections(size, made, &mut writes)?;
    let functions: Vec<u32> = new_bodies.iter().map(|(_, _, ty)| *ty).collect();
    let prefix = (&resolver.new_types[..], &functions[..], &resolver.new_table[..]);
    let code = |f: fn(&Object) -> bool| placings.iter().any(|p| p.want.0.contains(&true) && f(&p.object));
    let uses = (code(|o| o.code_ref_funcs), code(|o| !o.tables.is_empty()));
    bald_wasm_replace_image::edit::prefix(&image, bytes, prefix, uses, &wrappers, &mut writes)?;
    let mut state = updated(state, replaced, &placings, inputs, customs, &resolver);
    (state.memory, state.witnesses) = (memory, witnesses);
    Ok(Plan { writes, size, state })
}

/// The state after the patch: the placed inputs' records replace the old ones.
fn updated(
    state: &State,
    replaced: &HashSet<&str>,
    placings: &[Placing<'_>],
    inputs: &[(String, &[u8])],
    customs: Vec<Vec<bald_wasm_replace_state::Custom>>,
    resolver: &Resolver<'_, '_>,
) -> State {
    use bald_wasm_replace_state::Object as Record;
    let mut objects: Vec<Record> =
        (state.objects.iter()).filter(|o| !replaced.contains(o.name.as_str())).cloned().collect();
    let mut customs = customs.into_iter();
    for ((placing, (path, _)), customs) in placings.iter().zip(inputs).zip(customs.by_ref()) {
        let segments = bald_wasm_replace_old::owned(&placing.segments);
        let (functions, data) = bald_wasm_replace_check::placed(&placing.object, &placing.bodies, &segments);
        let name = bald_input_name::stable_input_name(path).into_owned();
        let (interface, uses, weak_uses) = bald_wasm_replace_check::link_facts(&placing.object);
        let record = Record { name, functions, data, customs, interface, uses, weak_uses, ..Default::default() };
        let (features, producers) = (used_features(&placing.object), producers(&placing.object));
        let record = Record { features, producers, ..record };
        objects.push(resolver.old.leave_out_losers(record, &resolver.functions, &resolver.data));
    }
    // A pulled input's record gains what the patch placed of it.
    for (p, customs) in placings[inputs.len()..].iter().zip(customs) {
        let Some(pull) = &p.pulled else { continue };
        let parts = (&p.object, &p.bodies[..], &p.segments[..], &p.want);
        bald_wasm_replace_check::update_pull(&mut objects, &pull.name, parts, customs);
    }
    State { output: state.output, replaced: true, objects, strings: state.strings.clone(), ..Default::default() }
}
