//! A rebuilt archive's members, matched to those the state records by
//! their stable names: a rebuild moves members and renames rustc's units.
use bald_wasm_replace_state::State;
use hashbrown::{HashMap, HashSet};

/// A member's unique name (`archive(at OFFSET:member)`) without its header
/// offset and rustc's per-build unit suffix: the same member of a rebuilt
/// archive has the same key.
pub(crate) fn key(name: &str) -> Option<String> {
    let body = name.strip_suffix(')')?;
    let open = body.rfind("(at ")?;
    let (offset, member) = body[open + 4..].split_once(':')?;
    if offset.is_empty() || !offset.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let stable = bald_input_name::stable_input_name;
    Some(format!("{}({})", stable(&name[..open]), stable(member)))
}

/// The state's members by key; `None` for a key two of them share.
pub(crate) fn recorded(state: &State) -> HashMap<String, Option<usize>> {
    let mut keys = HashMap::new();
    for (o, object) in state.objects.iter().enumerate() {
        if let Some(key) = key(&object.name) {
            keys.entry(key).and_modify(|first: &mut Option<usize>| *first = None).or_insert(Some(o));
        }
    }
    keys
}

/// A member's content hash, as the state keeps it.
pub(crate) fn content(bytes: &[u8]) -> u64 {
    bald_input_fingerprint::probe_hash(bytes).max(1)
}

/// The WebAssembly members of archive `bytes`: header offset, name, bytes.
fn objects(bytes: &[u8]) -> Option<Vec<(usize, &str, &[u8])>> {
    let (mut next, mut long_names, mut found) = (bald_ar::ARCHIVE_MAGIC.len(), &[][..], Vec::new());
    while next < bytes.len() {
        let at = next;
        let member = bald_ar::Header::at(bytes, at).ok()?.regular_member(bytes, &mut long_names)?;
        next = member.next;
        if let Some(name) = member.name.filter(|_| member.data.starts_with(b"\0asm")) {
            found.push((at, std::str::from_utf8(name).ok()?, member.data));
        }
    }
    Some(found)
}

/// What changed in the rebuilt archives a relink re-places.
#[derive(Default)]
pub(crate) struct Rebuilt<'a> {
    /// Members whose bytes changed, under the names the state has for them.
    pub inputs: Vec<(String, &'a [u8])>,
    /// The state's members these replace, or the rebuild dropped.
    pub replaced: Vec<String>,
    /// Each member's content hash, by key.
    pub contents: HashMap<String, u64>,
    /// The names the members the link did not have define.
    fresh: Vec<&'a str>,
    /// The names each changed member defines, by the state's name for it.
    defines: HashMap<String, Vec<&'a str>>,
}

impl<'a> Rebuilt<'a> {
    /// Split archive `bytes`, at `path`, into its members against the
    /// state's (`keys`).
    pub(crate) fn add(
        &mut self,
        state: &State,
        keys: &HashMap<String, Option<usize>>,
        (path, bytes): (&str, &'a [u8]),
    ) -> Result<(), String> {
        let members = objects(bytes).ok_or_else(|| format!("{path} does not parse"))?;
        let mut matched = HashSet::new();
        let (mut fresh, mut changed) = (HashSet::new(), HashMap::new());
        for (at, name, data) in members {
            let key = key(&format!("{path}(at {at}:{name})")).ok_or("a member name has no key")?;
            let hash = content(data);
            if self.contents.insert(key.clone(), hash).is_some() {
                return Err(format!("{path} has two members named {name}"));
            }
            match keys.get(&key) {
                Some(&Some(o)) => {
                    matched.insert(o);
                    let old = &state.objects[o];
                    if old.content != hash {
                        changed.insert(at, old.name.clone());
                        self.inputs.push((old.name.clone(), data));
                        self.replaced.push(old.name.clone());
                    }
                }
                Some(None) => return Err(format!("{path} has two members named {name}")),
                None => {
                    fresh.insert(at);
                }
            }
        }
        // The members it had that the rebuild dropped.
        let stable = bald_input_name::stable_input_name(path);
        let within = |o: &usize| {
            key(&state.objects[*o].name)
                .is_some_and(|k| k.strip_prefix(stable.as_ref()).is_some_and(|rest| rest.starts_with('(')))
        };
        for o in (0..state.objects.len()).filter(within).filter(|o| !matched.contains(o)) {
            self.replaced.push(state.objects[o].name.clone());
        }
        let map = crate::inputs::symbol_map(bytes).ok_or_else(|| format!("{path} has no symbol map"))?;
        for (name, at) in map {
            if fresh.contains(&at) {
                self.fresh.push(name);
            } else if let Some(member) = changed.get(&at) {
                self.defines.entry(member.clone()).or_default().push(name);
            }
        }
        Ok(())
    }

    /// The re-placed members' definitions the patch left out that another
    /// input uses: what a later rebuild of them may define again.
    pub(crate) fn bind(&self, state: &mut State) {
        if self.defines.is_empty() {
            return;
        }
        let bound: Vec<(usize, Vec<String>)> = {
            let uses: HashSet<&str> = state.objects.iter().flat_map(|o| o.uses.iter().map(String::as_str)).collect();
            let of = |(o, object): (usize, &bald_wasm_replace_state::Object)| {
                let defines = self.defines.get(&object.name)?;
                let placed: HashSet<&str> = (object.functions.iter().map(|f| f.name.as_str()))
                    .chain(object.data.iter().map(|d| d.name.as_str()))
                    .collect();
                let left = defines.iter().filter(|n| !placed.contains(**n) && uses.contains(**n));
                Some((o, left.map(|n| (*n).to_owned()).collect()))
            };
            state.objects.iter().enumerate().filter_map(of).collect()
        };
        bound.into_iter().for_each(|(o, names)| state.objects[o].bound = names);
    }

    /// A member the link did not have must define nothing the link has or
    /// asks for: a full link might select it, and which member it selects
    /// the state does not say. Members the edit comes to need are pulled.
    pub(crate) fn check(
        &self,
        opts: &bald_wasm_options::Options,
        state: &State,
        replaced: &HashSet<&str>,
    ) -> Result<(), String> {
        if self.fresh.is_empty() {
            return Ok(());
        }
        let linked = linked(opts, state, replaced);
        match self.fresh.iter().find(|name| linked.contains(**name)) {
            Some(name) => Err(format!("a member the link did not have defines `{name}`")),
            None => Ok(()),
        }
    }
}

/// The names a member the link did not have must not define: those the
/// unchanged inputs define or use, and those the command line asks for.
fn linked<'s>(opts: &'s bald_wasm_options::Options, state: &'s State, replaced: &HashSet<&str>) -> HashSet<&'s str> {
    let asked = opts.exports.iter().chain(&opts.export_if_defined).chain(&opts.undefined);
    let mut names: HashSet<&str> = asked.map(String::as_str).chain(opts.module.entry.as_deref()).collect();
    for o in state.objects.iter().filter(|o| !replaced.contains(o.name.as_str())) {
        names.extend(o.functions.iter().filter(|f| !f.local).map(|f| f.name.as_str()));
        names.extend(o.data.iter().filter(|d| !d.local).map(|d| d.name.as_str()));
        names.extend(o.dead.iter().chain(&o.bound).chain(&o.uses).map(String::as_str));
    }
    names
}
