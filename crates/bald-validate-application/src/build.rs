//! A complete set of observed outputs per build. The recorder supplies
//! published file digests independently of the link capture directories.
use super::{Event, Kind};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Published,
    Cached,
    /// Interrupted before publication. The old file must still exist and
    /// the next build must supply a fresh, checked publication.
    Interrupted,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Artifact {
    pub output: PathBuf,
    pub sha256: String,
    pub capture: String,
    pub status: Status,
    /// Publication used at link time. Absent only for the library itself.
    #[serde(deserialize_with = "Deserialize::deserialize")]
    pub provider: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Build {
    pub library: Artifact,
    pub clients: Vec<Artifact>,
}

pub(super) type Outputs<'a> = BTreeMap<&'a str, &'a Artifact>;

// Bind every fresh capture exactly once. Subsequent rows may refer only to
// the preceding generation of the same output, even for byte-identical files.
pub(super) fn index<'a>(events: &[Event], builds: &'a [Build]) -> Result<Outputs<'a>, String> {
    let mut events = events.iter();
    let mut outputs = Outputs::new();
    let mut prior = BTreeMap::<&Path, &Artifact>::new();
    for (generation, stage) in builds.iter().enumerate() {
        if stage.library.provider.is_some() || stage.clients.is_empty() {
            return Err(format!("build {generation}: expected a library and its clients"));
        }
        let mut current = BTreeMap::new();
        for (i, row) in std::iter::once(&stage.library).chain(&stage.clients).enumerate() {
            let output = row.output.as_path();
            let name = &row.capture;
            if !output.is_absolute()
                || row.sha256.len() != 64
                || !row.sha256.bytes().all(|b| b.is_ascii_hexdigit())
                || current.insert(output, row).is_some()
            {
                return Err(format!("build {generation}: invalid or duplicate output {output:?}"));
            }
            let old = prior.get(output);
            if generation > 0 && old.is_none_or(|old| old.provider.is_some() != (i != 0)) {
                return Err(format!("build {generation}: unexpected output or role {output:?}"));
            }
            match row.status {
                Status::Published => {
                    let event = events.next().ok_or_else(|| format!("{name}: missing publication"))?;
                    if event.name != *name
                        || (event.kind == Kind::Client) != (i != 0)
                        || row.provider.as_ref() != (i != 0).then_some(&stage.library.capture)
                    {
                        return Err(format!("{name}: wrong publication order, role or provider"));
                    }
                    outputs.insert(name, row);
                }
                Status::Cached | Status::Interrupted => {
                    let old = old.ok_or_else(|| format!("{name}: no prior publication"))?;
                    if old.output.as_os_str() != output.as_os_str()
                        || old.capture != *name
                        || old.sha256 != row.sha256
                        || old.provider != row.provider
                        || old.status == Status::Interrupted
                        || i == 0 && row.status == Status::Interrupted
                    {
                        return Err(format!("{name}: expected the previous complete publication or a fresh retry"));
                    }
                }
            }
        }
        if generation > 0 && prior.len() != current.len() {
            return Err(format!("build {generation}: missing output"));
        }
        prior = current;
    }
    if events.next().is_some() || prior.values().any(|a| a.status == Status::Interrupted) {
        return Err("unaccounted publication or interrupted build without recovery".into());
    }
    Ok(outputs)
}

/// Available only after every publication in the pinned history has passed.
#[derive(Debug, Default, PartialEq, Eq, Serialize)]
pub struct Totals {
    pub outputs: usize,
    pub verified_links: usize,
    pub cached: usize,
    pub interrupted: usize,
}

impl Build {
    pub(super) fn totals(&self) -> Totals {
        let mut counts = Totals::default();
        for row in std::iter::once(&self.library).chain(&self.clients) {
            counts.outputs += 1;
            match row.status {
                Status::Published => counts.verified_links += 1,
                Status::Interrupted => counts.interrupted += 1,
                Status::Cached => counts.cached += 1,
            }
        }
        counts
    }
}
