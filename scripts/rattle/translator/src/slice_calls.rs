//! Preserve local generic APIs while specializing their direct calls
//! with an unsized string, slice or callback argument. No new trait impl is needed. Rustc
//! compares the specialized bodies and the original callers independently.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod clients;
pub(crate) mod exports;
pub(crate) mod imports;
#[cfg(test)]
mod keys;
#[cfg(test)]
mod sinks;
mod source;
#[cfg(test)]
mod tests;

// These are separate public entry points. A client needs the provider's
// exact identity and a fresh MIR comparison in both compilation modes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Delegate {
    TextKey,
    ByteSink,
}
pub(crate) const DELEGATES: [Delegate; 2] = [Delegate::TextKey, Delegate::ByteSink];

impl Delegate {
    fn declarations(self) -> &'static str {
        match self {
            Self::TextKey => "key_delegates.json",
            Self::ByteSink => "byte_sinks.json",
        }
    }
    fn uses(self) -> &'static str {
        match self {
            Self::TextKey => "key_calls.json",
            Self::ByteSink => "byte_sink_calls.json",
        }
    }
    fn alias(self, hash: &str) -> Result<String> {
        ensure!(hash.len() == 32 && hash.bytes().all(|b| b.is_ascii_hexdigit()), "invalid delegate identity");
        let kind = match self {
            Self::TextKey => "key",
            Self::ByteSink => "sink",
        };
        Ok(format!("__rattle_{kind}_{hash}"))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Input {
    Slice(String),
    Text,
    Callback,
}

impl Input {
    fn parse(tag: &str) -> Result<Self> {
        Ok(match tag {
            "dyn Fn" => Self::Callback,
            "str" => Self::Text,
            "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => {
                Self::Slice(tag.into())
            }
            _ => bail!("unknown unsized argument {tag}"),
        })
    }

    fn tag(&self) -> &str {
        match self {
            Self::Slice(item) => item,
            Self::Callback => "dyn Fn",
            Self::Text => "str",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Instance {
    file: PathBuf,
    definition: usize,
    name: String,
    index: usize,
    input: Input,
    method: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Call {
    file: PathBuf,
    at: usize,
    owner: usize,
    target: Instance,
}
type Plan = BTreeMap<Call, String>;

#[derive(Default)]
struct Observed {
    local: Plan,
    cross_file: usize,
}

fn plan(src: &Path, rows: &str) -> Result<Observed> {
    let mut calls = Observed::default();
    for line in rows.lines().filter_map(|s| s.strip_prefix("slice_call\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [call, decl, owner, name, index, element, method, path] = fields.as_slice() else {
            bail!("invalid local call record")
        };
        let (file, pos) = at(src, call)?;
        let (definition_file, definition) = at(src, decl)?;
        let (owner_file, owner) = at(src, owner)?;
        if (file != definition_file && *element != "str") || owner_file != file {
            calls.cross_file += 1;
            continue;
        }
        ensure!(
            !path.contains([',', '|']) && !name.contains([',', '|']) && matches!(*method, "0" | "1"),
            "invalid specialization identity"
        );
        let target = Instance {
            file: definition_file,
            definition,
            name: name.to_string(),
            index: index.parse()?,
            input: Input::parse(element)?,
            method: *method == "1",
        };
        ensure!(
            calls.local.insert(Call { file, at: pos, owner, target }, path.to_string()).is_none(),
            "ambiguous local call"
        );
    }
    Ok(calls)
}

fn callers(calls: &Plan, sites: &BTreeMap<&Call, String>) -> String {
    let mut uses = BTreeMap::<_, Vec<&str>>::new();
    for (site, name) in sites {
        uses.entry(&calls[*site]).or_default().push(name);
    }
    uses.into_iter().map(|(path, ids)| format!("{path},{}", ids.join(","))).collect::<Vec<_>>().join("|")
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Option<Value>> {
    let first = plan(src, records)?;
    if first.local.is_empty() {
        return Ok(None);
    }
    let (extra, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = plan(src, &extra.context("specialization needs the library and test compilers")?)?;
    let (library, harness) = if p.test { (&other, &first) } else { (&first, &other) };
    let (lib, tests) = (&library.local, &harness.local);
    // A test-only use may be valid only in the additional test graph.
    // Keep test source intact. Do not extrapolate a release rule to it.
    if lib.is_empty() {
        return Ok(None);
    }
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    let mut texts = BTreeMap::new();
    for file in files {
        texts.insert(file.clone(), fs::read_to_string(&file)?);
    }
    let mut sources = BTreeMap::new();
    let mut names = BTreeMap::new();
    let mut copies = vec![];
    let mut edits = vec![];
    let mut sites = BTreeMap::new();
    for site in lib.keys() {
        let target = &site.target;
        let file = &target.file;
        let data = texts.get(file).context("missing specialization source")?;
        let key = target;
        let generated = if let Some(name) = names.get(&key) {
            name
        } else {
            let fresh = if target.input == Input::Text {
                format!("_k{}", copies.len())
            } else {
                format!("__sc{}", copies.len())
            };
            // Preserve source coordinates. A short name has no room for the
            // fresh identifier. Keep that use for the normal target check.
            if fresh.len() > target.name.len() || !target.name.is_ascii() {
                continue;
            }
            let Some(body) = source::specialize(data, target, &fresh, None)? else { continue };
            ensure!(!texts.values().any(|s| s.contains(&fresh)), "specialization name collision");
            sources.entry(file).or_insert_with(source::Changes::default).insert(body.offset, body.text.clone());
            copies.push(format!("{fresh},{},{},{}", target.name, target.index, target.input.tag()));
            edits.push(json!({"file":file.strip_prefix(src)?,"source":target.name,"source_byte":target.definition,
                "generated":fresh,"input":target.index,"element":match &target.input {Input::Slice(item)=>Some(item),Input::Callback|Input::Text=>None}, "argument":target.input.tag(),"body_sha256":digest_bytes(body.text.as_bytes())}));
            names.entry(key).or_insert(fresh)
        };
        ensure!(tests.contains_key(site), "call or instance changed under cfg(test)");
        let data = texts.get(&site.file).context("missing specialization caller")?;
        sources.entry(&site.file).or_insert_with(source::Changes::default).call(data, site, generated)?;
        sites.insert(site, generated.clone());
    }
    if sites.is_empty() {
        return Ok(None);
    }
    let original = [callers(lib, &sites), callers(tests, &sites)];
    let mut baseline = vec![];
    let mut tracked = vec![];
    for (i, owners) in original.iter().enumerate() {
        baseline.push(r.slice_calls(id, p, src, i == 1, "", owners)?);
        tracked.push(r.forward(id, p, src, i == 1)?);
    }
    for (file, edits) in sources {
        edits.write(file, &texts[file])?;
    }
    let pairs = copies.join("|");
    let mut after = vec![];
    for (i, owners) in original.iter().enumerate() {
        r.check_lints(id, p, src, i == 1)?;
        ensure!(
            r.slice_calls(id, p, src, i == 1, &pairs, owners)? == baseline[i],
            "caller MIR changed in test={}",
            i == 1
        );
        after.push(r.forward(id, p, src, i == 1)?);
    }
    let refs = crate::script::check_forward_locations(&p.src, src, &tracked[0], Some(&tracked[1]), &after)?;
    let callbacks = names.keys().any(|instance| instance.input == Input::Callback);
    let slices = names.keys().any(|instance| matches!(instance.input, Input::Slice(_)));
    let strings = names.keys().any(|instance| instance.input == Input::Text);
    let rule = if strings {
        if callbacks || slices { "concrete unsized calls" } else { "concrete string key calls" }
    } else {
        match (callbacks, slices) {
            (true, true) => "concrete slice and callback calls",
            (true, false) => "concrete shared callback calls",
            _ => "concrete mutable slice calls",
        }
    };
    let same = |s: &Call| s.file == s.target.file;
    let retained = |s: &&Call| !sites.contains_key(*s);
    let extra = |s: &&Call| !lib.contains_key(*s);
    Ok(Some(json!({"rule":rule,"classification":"experimental","copies":edits,
        "calls":sites.len(),"tracked_references":refs,"checked":["library","test"],
        "unmodified":{"same_file_library":lib.keys().filter(retained).filter(|s|same(s)).count(),
            "same_file_test_only":tests.keys().filter(extra).filter(|s|same(s)).count(),
            "cross_file_library":library.cross_file+lib.keys().filter(retained).filter(|s|!same(s)).count(),
            "cross_file_test":harness.cross_file+tests.keys().filter(|s|!sites.contains_key(*s)&&!same(s)).count()},
        "evidence":"Rustc checks each instantiated body and closure, then compares each caller after reversing the checked callee substitution and any identity coercion at that shared callback argument.",
        "limit":"Only direct local calls on a mutable integral slice, shared Fn trait object or shared string key in a field delegate. Downstream calls require separately checked provider and client records."})))
}
