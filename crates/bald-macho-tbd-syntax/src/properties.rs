//! The full YAML parser, for stubs that `bald-macho-tbd-lines` gives up on.
use crate::schema::Section;
use anyhow::{Context, Result, bail, ensure};
use bald_llvm_yaml::{NodeId, NodeKind, Stream};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Debug)]
enum Node {
    /// An empty node, such as the value of `key:`. LLVM's YAMLIO reads it as
    /// an empty sequence, and not as a scalar.
    Null,
    Scalar(String),
    Sequence(Vec<Arc<Node>>),
    Mapping(Vec<Arc<Node>>),
}
impl Node {
    fn get(&self, key: &str) -> Option<&Node> {
        match self {
            Self::Mapping(nodes) => nodes.as_chunks::<2>().0.iter().find_map(|pair| {
                matches!(pair[0].as_ref(), Self::Scalar(name) if name == key).then_some(pair[1].as_ref())
            }),
            Self::Null | Self::Scalar(_) | Self::Sequence(_) => None,
        }
    }
    fn validate_keys(&self, version: u32, section: Result<Section, &str>) -> Result<()> {
        if let Self::Mapping(nodes) = self {
            for pair in nodes.as_chunks::<2>().0 {
                let key = pair[0].scalar()?;
                match section {
                    Ok(section) => super::schema::key(version, section, key)?,
                    Err(parent) => return Err(super::schema::unexpected(version, parent, key)),
                }
                if section == Ok(Section::Root)
                    && let Self::Sequence(entries) = pair[1].as_ref()
                {
                    for entry in entries {
                        entry.validate_keys(version, Section::of(key).ok_or(key))?;
                    }
                }
            }
        }
        Ok(())
    }
    fn scalar(&self) -> Result<&str> {
        match self {
            Self::Scalar(value) => Ok(value),
            Self::Null | Self::Sequence(_) | Self::Mapping(_) => bail!("text stub expected scalar"),
        }
    }
    fn sequence(&self) -> Result<&[Arc<Node>]> {
        match self {
            Self::Sequence(value) => Ok(value),
            Self::Null => Ok(&[]),
            Self::Scalar(_) | Self::Mapping(_) => bail!("text stub expected sequence"),
        }
    }
}

/// Containers deeper than this fail the stub.
const MAX_DEPTH: usize = 128;

/// Each non-empty document's root, with the version its tag implies. A walk
/// LLVM ends without a diagnostic leaves the next document no root, which
/// fails the stub as it fails LLVM's YAMLIO.
fn documents(text: &str) -> Result<Vec<(Arc<Node>, u32)>> {
    // More than the text's own scalars take, and 64 MiB for aliased ones.
    let mut room = 33 * text.len() + (64 << 20);
    let mut stream = Stream::new(text).with_max_depth_of::<MAX_DEPTH>();
    let mut documents = Vec::new();
    while stream.next_document() {
        let root = stream.root();
        let node = tree(&mut stream, root, &mut HashMap::new(), &mut room);
        if let Some(error) = stream.error() {
            bail!("invalid text stub YAML: {error}");
        }
        let node = node.context("invalid text stub YAML aliases or nesting")?;
        // LLVM's YAMLIO skips an empty document.
        if !matches!(node.as_ref(), Node::Null) {
            let tag = root.map_or("", |root| stream.tag(root));
            let version = if tag.is_empty() {
                1
            } else {
                tag.strip_prefix("!tapi-tbd-v").and_then(|n| n.parse().ok()).unwrap_or(4)
            };
            documents.push((node, version));
        }
    }
    if let Some(error) = stream.error() {
        bail!("invalid text stub YAML: {error}");
    }
    Ok(documents)
}

/// A node's tree; None after a YAML error or an alias to no complete node.
/// An anchor names its node once the node is complete, so an alias can never
/// form a cycle, nor be expanded repeatedly. Each scalar takes up `room` again
/// for every alias that reaches it: whoever reads the tree copies it each time.
fn tree<'a>(
    stream: &mut Stream<'a>,
    node: Option<NodeId>,
    anchors: &mut HashMap<&'a str, (Arc<Node>, usize)>,
    room: &mut usize,
) -> Option<Arc<Node>> {
    let node = node?;
    let before = *room;
    let tree = match stream.kind(node) {
        NodeKind::Null => Arc::new(Node::Null),
        NodeKind::Scalar => Arc::new(Node::Scalar(stream.scalar(node)?.into_owned())),
        NodeKind::BlockScalar => Arc::new(Node::Scalar(stream.block_scalar(node)?.to_owned())),
        NodeKind::Alias => {
            let (tree, size) = anchors.get(stream.raw(node)?)?.clone();
            *room = room.checked_sub(size)?;
            return Some(tree);
        }
        NodeKind::Sequence => {
            let mut entries = Vec::new();
            while let Some(entry) = stream.next(node) {
                entries.push(tree(stream, Some(entry), anchors, room)?);
            }
            Arc::new(Node::Sequence(entries))
        }
        NodeKind::Mapping => {
            let mut pairs = Vec::new();
            while let Some(entry) = stream.next(node) {
                let key = stream.key(entry);
                pairs.push(tree(stream, key, anchors, room)?);
                let value = stream.value(entry);
                pairs.push(tree(stream, value, anchors, room)?);
            }
            Arc::new(Node::Mapping(pairs))
        }
        NodeKind::KeyValue => return None,
    };
    if let Node::Scalar(text) = tree.as_ref() {
        *room = room.checked_sub(32 + text.len())?;
    }
    let anchor = stream.anchor(node);
    if !anchor.is_empty() {
        anchors.insert(anchor, (Arc::clone(&tree), before - *room));
    }
    Some(tree)
}

fn strings(node: Option<&Node>) -> Result<Vec<Value>> {
    node.map_or_else(
        || Ok(Vec::new()),
        |node| node.sequence()?.iter().map(|n| Ok(Value::String(n.scalar()?.to_owned()))).collect(),
    )
}
fn entries(node: Option<&Node>) -> Result<&[Arc<Node>]> {
    node.map_or(Ok(&[]), Node::sequence)
}
fn targets(node: &Node) -> Result<Vec<Value>> {
    strings(node.get("targets").or_else(|| node.get("archs")))
}
fn version(node: &Node, key: &str) -> Result<Option<Value>> {
    node.get(key)
        .map(|value| {
            let text = value.scalar()?;
            ensure!(super::parse_dotted(text).is_some(), "invalid {key}");
            Ok(json!([{ "version": text }]))
        })
        .transpose()
}

pub fn as_json_with_policy(
    text: &str,
    arch: Option<&str>,
    relaxed: impl Fn(usize, &str, &str) -> bool,
) -> Result<Value> {
    let documents = documents(text)?;
    ensure!(!documents.is_empty(), "text stub has no documents");
    let mut libraries = Vec::new();
    for (index, (node, format)) in documents.into_iter().enumerate() {
        ensure!(matches!(node.as_ref(), Node::Mapping(_)), "text stub expected document mapping");
        // As TAPI, which takes any number here, the tag alone says the format.
        if let Some(version) = node.get("tbd-version") {
            version.scalar()?.parse::<u32>().context("invalid tbd-version")?;
        }
        node.validate_keys(format, Ok(Section::Root))?;
        let selected = targets(&node)?;
        let install = node.get("install-name").context("text stub has no install-name")?.scalar()?;
        let live = arch.is_none_or(|arch| {
            (selected.is_empty()
                || selected.iter().any(|t| {
                    super::matches_target(arch, t.as_str().unwrap()) || relaxed(index, install, t.as_str().unwrap())
                }))
                && node.get("platform").is_none_or(|p| {
                    arch.split_once('-').is_none_or(|_| {
                        p.scalar().is_ok_and(|p| {
                            super::matches_legacy_platform(arch, p)
                                || relaxed(
                                    index,
                                    install,
                                    &format!("{}-{p}", arch.split_once('-').map_or(arch, |(cpu, _)| cpu)),
                                )
                        })
                    })
                })
        });
        let mut library = json!({"install_names": [{"name": node.get("install-name").context("text stub has no install-name")?.scalar()?}]});
        if !live {
            library["target_info"] = json!([{ "target": "__excluded__" }]);
        }
        for (from, to) in [("current-version", "current_versions"), ("compatibility-version", "compatibility_versions")]
        {
            if let Some(version) = version(&node, from)? {
                library[to] = version;
            }
        }
        library["flags"] = json!([{ "attributes": strings(node.get("flags"))? }]);
        let mut parents = Vec::new();
        match node.get("parent-umbrella") {
            Some(Node::Scalar(umbrella)) => parents.push(json!({ "umbrella": umbrella })),
            umbrellas => {
                for entry in entries(umbrellas)? {
                    let umbrella = entry.get("umbrella").context("a parent umbrella without a name")?.scalar()?;
                    let mut parent = json!({ "umbrella": umbrella });
                    if entry.get("targets").is_some() {
                        parent["targets"] = json!(targets(entry)?);
                    }
                    parents.push(parent);
                }
            }
        }
        library["parent_umbrellas"] = json!(parents);
        let mut symbols = Vec::new();
        let mut clients = Vec::new();
        let mut client_policy = false;
        let mut reexports = Vec::new();
        for key in ["exports", "reexports"] {
            for entry in entries(node.get(key))? {
                let mut data = json!({});
                for (from, to) in [
                    ("symbols", "global"),
                    ("thread-local-symbols", "thread_local"),
                    ("weak-symbols", "weak"),
                    ("weak-def-symbols", "weak"),
                    ("objc-classes", "objc_class"),
                    ("objc-ivars", "objc_ivar"),
                    ("objc-eh-types", "objc_eh_type"),
                ] {
                    let mut names = strings(entry.get(from))?;
                    if format <= 2 && from.starts_with("objc-") {
                        for name in &mut names {
                            *name = Value::String(
                                name.as_str().unwrap().strip_prefix('_').unwrap_or(name.as_str().unwrap()).to_owned(),
                            );
                        }
                    }
                    let list = data.as_object_mut().unwrap().entry(to).or_insert_with(|| json!([]));
                    list.as_array_mut().unwrap().extend(names);
                }
                let selected = targets(entry)?;
                symbols.push(json!({"targets": selected, "data": data}));
                for key in ["allowable-clients", "allowed-clients"] {
                    if client_record_live(entry)? {
                        client_policy |= entry.get(key).is_some();
                        clients.extend(strings(entry.get(key))?);
                    }
                }
                if let Some(names) = entry.get("re-exports") {
                    reexports.push(json!({"targets": targets(entry)?, "names": strings(Some(names))?}));
                }
            }
        }
        // Missing selectors apply everywhere; omit the empty `targets` array.
        for entry in &mut symbols {
            if entry["targets"].as_array().is_some_and(Vec::is_empty) {
                entry.as_object_mut().unwrap().remove("targets");
            }
        }
        for key in ["allowable-clients", "allowed-clients"] {
            if let Some(value) = node.get(key) {
                let records = value.sequence()?;
                client_policy |= records.is_empty();
                for entry in records {
                    if matches!(entry.as_ref(), Node::Scalar(_)) {
                        client_policy = true;
                        clients.push(json!(entry.scalar()?));
                    } else if client_record_live(entry)? {
                        client_policy = true;
                        clients.extend(strings(entry.get("clients"))?);
                    }
                }
            }
        }
        for entry in entries(node.get("reexported-libraries"))? {
            let mut record = json!({"names": strings(entry.get("libraries"))?});
            let selected = targets(entry)?;
            if !selected.is_empty() {
                record["targets"] = json!(selected);
            }
            reexports.push(record);
        }
        for entry in &mut reexports {
            if entry["targets"].as_array().is_some_and(Vec::is_empty) {
                entry.as_object_mut().unwrap().remove("targets");
            }
        }
        library["exported_symbols"] = json!(symbols);
        library["allowable_clients"] =
            if clients.is_empty() && !client_policy { json!([]) } else { json!([{ "clients": clients }]) };
        library["reexported_libraries"] = json!(reexports);
        libraries.push(library);
    }
    let main = libraries.remove(0);
    Ok(json!({"tapi_tbd_version": 5, "main_library": main, "libraries": libraries}))
}

// Client selectors are library-wide, but an explicit empty target list is inactive.
fn client_record_live(entry: &Node) -> Result<bool> {
    entry.get("targets").or_else(|| entry.get("archs")).map_or(Ok(true), |targets| Ok(!targets.sequence()?.is_empty()))
}
