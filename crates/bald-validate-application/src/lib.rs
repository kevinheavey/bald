//! Independently pinned test histories for a library and its executable clients.
//! The caller supplies the trusted event order. Each client links against
//! the latest publication, then its requirements are compared against every
//! checked publication, including those before it was built.
#![forbid(unsafe_code)]
pub mod build;
pub mod interface;

use bald_validate::{HostedHistory, validate_invocation};
use bald_validate_capture::{Replay, digest, verified_file};
use bald_validate_invocation::select_dynamic;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fs::File;
use std::io::Write;
use std::path::Path;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    /// Independently validate a new baseline, even after an interruption.
    Reset,
    /// A library with extension sections requires an accepted baseline.
    Moved,
    /// The complete capture manifest must match the last library's.
    Unchanged,
    /// Link against the latest accepted library bytes.
    Client,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Event {
    /// Single directory name relative to the history file.
    pub name: String,
    pub pin: String,
    pub kind: Kind,
}

#[derive(Debug, Serialize)]
pub struct Comparison {
    pub publication: String,
    pub client: String,
    pub required: usize,
    pub missing: usize,
    pub incompatible: Vec<interface::Issue>,
    pub optional_missing: usize,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    version: u32,
    events: Vec<Event>,
    #[serde(skip_serializing_if = "Option::is_none")]
    builds: Option<Vec<build::Build>>,
}

fn check(events: &[Event], grouped: bool) -> Result<(), String> {
    if events.first().is_none_or(|e| e.kind != Kind::Reset) || !events.iter().any(|e| e.kind == Kind::Client) {
        return Err("expected an initial reset and at least one client".into());
    }
    let mut seen = BTreeSet::new();
    let mut previous = None;
    for e in events {
        if e.name.is_empty()
            || !e.name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
            || !seen.insert(&e.name)
        {
            return Err("expected unique capture directory names".into());
        }
        if e.pin.len() != 64 || !e.pin.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("{}: invalid capture pin", e.name));
        }
        if !grouped && e.kind == Kind::Unchanged && previous != Some(&e.pin) {
            return Err(format!("{}: expected unchanged capture", e.name));
        }
        if e.kind != Kind::Client {
            previous = Some(&e.pin);
        }
    }
    Ok(())
}

/// Write the history once and return the digest to retain independently.
/// This binds event roles, order and individual pins. Replay checks the links.
pub fn seal(path: &Path, events: Vec<Event>) -> Result<String, String> {
    write(path, Plan { version: 1, events, builds: None })
}

pub fn seal_builds(path: &Path, events: Vec<Event>, builds: Vec<build::Build>) -> Result<String, String> {
    write(path, Plan { version: 2, events, builds: Some(builds) })
}

/// Like seal_builds, with explicit client removal records and newly published clients.
pub fn seal_changing_builds(path: &Path, events: Vec<Event>, builds: Vec<build::Build>) -> Result<String, String> {
    write(path, Plan { version: 3, events, builds: Some(builds) })
}

/// Interleaved histories of independent providers. Each captured client
/// must link against the last publication of every tracked DSO it uses.
pub fn seal_graph(path: &Path, events: Vec<Event>) -> Result<String, String> {
    write(path, Plan { version: 4, events, builds: None })
}

fn write(path: &Path, plan: Plan) -> Result<String, String> {
    check(&plan.events, plan.version == 4)?;
    if let Some(builds) = &plan.builds {
        build::index(&plan.events, builds, plan.version == 3)?;
    }
    let bytes = serde_json::to_vec_pretty(&plan).map_err(|e| e.to_string())?;
    File::create_new(path).and_then(|mut f| f.write_all(&bytes)).map_err(|e| e.to_string())?;
    Ok(digest(&bytes))
}

fn open(path: &Path, pin: &str) -> Result<Plan, String> {
    let bytes = verified_file(path, pin).map_err(|e| format!("history: {e}"))?;
    let plan: Plan = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    if !matches!((plan.version, &plan.builds), (1 | 4, None) | (2 | 3, Some(_))) {
        return Err("unsupported application history version".into());
    }
    check(&plan.events, plan.version == 4)?;
    Ok(plan)
}

impl Event {
    fn load(&self, root: &Path, outputs: &build::Outputs<'_>) -> Result<Replay, String> {
        let dir = root.join(&self.name);
        if !dir.symlink_metadata().is_ok_and(|meta| meta.is_dir()) {
            return Err(format!("{}: missing capture directory", self.name));
        }
        let replay = bald_validate_capture::replay(&dir, &self.pin).map_err(|e| format!("{}: {e}", self.name))?;
        if let Some(row) = outputs.get(self.name.as_str())
            && (row.output.as_os_str() != replay.invocation.output.as_os_str() || row.sha256 != digest(&replay.image))
        {
            return Err(format!("{}: capture disagrees with published output", self.name));
        }
        Ok(replay)
    }
}

struct Client<'a> {
    name: &'a str,
    linked_to: &'a str,
    requirements: interface::Requirements,
}

// Check each client against its own frozen dependencies first. The publication
// pass below must still prove the provider at the declared point in the sequence.
fn clients<'a>(root: &Path, events: &'a [Event], outputs: &build::Outputs<'_>) -> Result<Vec<Client<'a>>, String> {
    let mut clients = Vec::new();
    let mut published = None;
    for e in events {
        if e.kind != Kind::Client {
            published = Some(e);
            continue;
        }
        let app = e.load(root, outputs)?;
        if !app.invocation.uses_dsos() || app.invocation.shared {
            return Err(format!("{}: expected a dynamic executable", e.name));
        }
        validate_invocation(&app.invocation, &app.image).map_err(|err| format!("{}: {err}", e.name))?;
        let selected = select_dynamic(&app.invocation).map_err(|err| format!("{}: {err:?}", e.name))?;
        let publication = published.ok_or("client before provider")?;
        let linked_to = publication.name.as_str();
        if let Some(provider) = outputs.get(linked_to)
            && !selected
                .dsos
                .iter()
                .any(|input| input.path == provider.output && digest(&input.bytes) == provider.sha256)
        {
            return Err(format!("{}: wrong provider file for {linked_to}", e.name));
        }
        let library = publication.load(root, outputs)?;
        let inputs: Vec<&[u8]> = selected.dsos.iter().map(|input| input.bytes.as_ref()).collect();
        let index = inputs
            .iter()
            .position(|bytes| *bytes == library.image)
            .ok_or_else(|| format!("{}: did not link against {linked_to}", e.name))?;
        let requirements = interface::requirements(&app.image, &inputs, index)
            .map_err(|err| format!("{} with {linked_to}: {err}", e.name))?;
        clients.push(Client { name: &e.name, linked_to, requirements });
    }
    Ok(clients)
}

// Command, lookup order, provider identity and driver stay fixed across
// resets. Inputs and version script contents may change.
fn same_link(prior: &Replay, next: &Replay) -> bool {
    let a = &prior.invocation;
    let b = &next.invocation;
    prior.driver_sha256 == next.driver_sha256
        && prior.environment == next.environment
        && a.cwd == b.cwd
        && a.argv == b.argv
        && a.responses == b.responses
        && a.scripts == b.scripts
        && a.soname == b.soname
        && a.inputs.len() == b.inputs.len()
        && a.inputs.iter().zip(&b.inputs).all(|(old, new)| {
            old.path == new.path && old.missing == new.missing && old.state == new.state && old.group == new.group
        })
}

/// Fail the entire replay on the first error. No failed publication can
/// advance a history, and no comparisons escape until all links pass.
pub fn replay(path: &Path, pin: &str) -> Result<Vec<Comparison>, String> {
    replay_report(path, pin).map(|r| r.comparisons)
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub schema: &'static str,
    pub history_sha256: String,
    pub verified_links: usize,
    pub builds: Option<Vec<build::Totals>>,
    pub comparisons: Vec<Comparison>,
    pub excluded: [&'static str; 3],
}

pub fn replay_report(path: &Path, pin: &str) -> Result<Report, String> {
    let plan = open(path, pin)?;
    let root = path.parent().ok_or("expected a history file")?;
    let outputs = match &plan.builds {
        Some(builds) => build::index(&plan.events, builds, plan.version == 3)?,
        None => build::Outputs::new(),
    };
    let comparisons = if plan.version == 4 {
        let mut rows = Vec::new();
        for group in graph(root, &plan.events, &outputs)? {
            check(&group, false)?;
            rows.extend(compare(root, &group, &outputs)?);
        }
        rows
    } else {
        compare(root, &plan.events, &outputs)?
    };
    Ok(Report {
        schema: "bald.application.v1",
        history_sha256: pin.to_owned(),
        verified_links: plan.events.len(),
        builds: plan.builds.as_ref().map(|v| v.iter().map(build::Build::totals).collect()),
        comparisons,
        excluded: ["calling_conventions", "data_layouts", "runtime_interposition"],
    })
}

// Derive edges from the independently captured inputs. In particular,
// knowing a successful old client cannot justify silently omitting a DSO
// that appears in that link. Grouping does not establish a verdict.
fn graph(root: &Path, events: &[Event], outputs: &build::Outputs<'_>) -> Result<Vec<Vec<Event>>, String> {
    use std::collections::BTreeMap;
    let mut tracks = BTreeMap::<Vec<u8>, Vec<Event>>::new();
    let mut paths = BTreeMap::new();
    let mut edges = Vec::new();
    for event in events {
        let replay = event.load(root, outputs)?;
        let cmd = &replay.invocation;
        let selected = select_dynamic(cmd).map_err(|e| format!("{}: {e:?}", event.name))?;
        let mut deps = BTreeMap::new();
        for file in selected.dsos {
            let provider = bald_validate_provider::read(&file.bytes).map_err(|e| e.to_string())?;
            if deps.insert(provider.soname().to_vec(), &file.bytes).is_some_and(|old| old != &file.bytes) {
                return Err(format!("{}: ambiguous provider SONAME", event.name));
            }
        }
        let owner = if event.kind == Kind::Client {
            None
        } else {
            let name = cmd.soname.as_ref().ok_or("missing SONAME")?.as_bytes().to_vec();
            if paths.insert(cmd.output.clone(), name.clone()).is_some_and(|old| old != name) {
                return Err("provider path reused under a different SONAME".into());
            }
            tracks.entry(name.clone()).or_default();
            Some(name)
        };
        edges.push((event, owner, deps.into_keys().collect::<Vec<_>>()));
    }
    for (event, owner, deps) in edges {
        let mut matched = false;
        for dep in deps {
            if let Some(track) = tracks.get_mut(&dep) {
                if owner.is_some() {
                    return Err("tracked providers must be independent".into());
                }
                track.push(event.clone());
                matched = true;
            }
        }
        if let Some(name) = owner {
            tracks.get_mut(&name).unwrap().push(event.clone());
        } else if !matched {
            return Err(format!("{}: no tracked provider", event.name));
        }
    }
    Ok(tracks.into_values().collect())
}

fn compare(root: &Path, events: &[Event], outputs: &build::Outputs<'_>) -> Result<Vec<Comparison>, String> {
    let clients = clients(root, events, outputs)?;
    let mut baseline = None;
    let mut previous = None;
    let mut previous_hash = None;
    let mut report = Vec::new();
    for event in events.iter().filter(|e| e.kind != Kind::Client) {
        let name = &event.name;
        let mut next = event.load(root, outputs)?;
        if !next.invocation.shared
            || next.invocation.soname.is_none()
            || previous.as_ref().is_some_and(|old| !same_link(old, &next))
        {
            return Err(format!("{name}: expected the same shared library link"));
        }
        let hash = digest(&next.image);
        match event.kind {
            Kind::Reset => {
                baseline = Some(HostedHistory::start(&next).map_err(|err| format!("{name}: {err}"))?);
            }
            Kind::Unchanged | Kind::Moved => {
                if event.kind == Kind::Moved
                    && (previous_hash.as_ref() == Some(&hash)
                        || !bald_validate_elf::parse_pie(&next.image)
                            .map_err(|err| format!("{name}: {err}"))?
                            .sections
                            .iter()
                            .any(|s| s.name == b".bald.text" && s.size != 0))
                {
                    return Err(format!("{name}: expected moved code"));
                }
                let history = baseline.as_mut().ok_or("missing checked baseline")?;
                history.validate(&next).map_err(|err| format!("{name}: {err}"))?;
            }
            Kind::Client => unreachable!(),
        }
        for client in &clients {
            let (incompatible, optional_missing) = client
                .requirements
                .compare(&next.image)
                .map_err(|err| format!("{} with {name}: {err}", client.name))?;
            let missing = incompatible.len();
            if missing != 0 && client.linked_to == name {
                return Err(format!("{}: unmet requirements at link time", client.name));
            }
            report.push(Comparison {
                publication: name.clone(),
                client: client.name.to_owned(),
                required: client.requirements.required(),
                incompatible,
                optional_missing,
                missing,
            });
        }
        next.image = Vec::new();
        previous = Some(next);
        previous_hash = Some(hash);
    }
    Ok(report)
}
