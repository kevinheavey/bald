//! Specialize resolved direct variadic calls inside Rust source, before
//! publication. Never inspect an argument's text to choose a declaration.
use super::*;
use crate::{import_cleanup::Inventory, resolve::CallCheck, storage::at};

pub(super) struct Client {
    pub aliases: Aliases,
    pub reborrows: bool,
    conversions: [Vec<String>; 2],
}

impl Client {
    pub(super) fn new(catalog: &Catalog, request: &super::Inventory) -> Self {
        Self {
            aliases: catalog.aliases(&request.entries),
            reborrows: declarations::reborrows(&request.entries),
            conversions: request.conversions.clone(),
        }
    }
    pub(super) fn needed(&self) -> bool {
        self.reborrows || !self.aliases.is_empty() || self.conversions.iter().any(|v| !v.is_empty())
    }
}

pub(super) struct Consumers {
    pub _metadata_dir: tempfile::TempDir,
    pub metadata: Metadata,
    pub clients: BTreeMap<String, Client>,
}

struct Rename {
    name: String,
    tail: String,
    alias: String,
    active: [bool; 2],
}
type Edits = BTreeMap<PathBuf, BTreeMap<(usize, usize), Rename>>;
fn sites(src: &Path, aliases: &Aliases, rows: impl IntoIterator<Item = (usize, String)>) -> Result<Edits> {
    let mut edits = Edits::new();
    let mut used = BTreeSet::new();
    let mut unique = BTreeMap::new();
    for (build, row) in rows {
        let parts = row.split('\t').collect::<Vec<_>>();
        let ["site", lo, hi, name, tail] = parts.as_slice() else { bail!("invalid C call evidence") };
        let key = (name.to_string(), tail.to_string());
        let alias = aliases.get(&key);
        if (*lo == "expanded" || *hi == "expanded") && alias.is_none() {
            continue;
        }
        let (file, start) = at(src, lo).context("specialized C call requires a direct source path")?;
        let (other, end) = at(src, hi)?;
        ensure!(file == other && start < end, "unexpected C call range");
        if let Some(previous) = unique.insert((file.clone(), start, end), key.clone()) {
            ensure!(previous == key, "C call arguments changed across configurations");
        }
        if let Some(alias) = alias {
            used.insert(alias);
            let rename = edits.entry(file).or_default().entry((start, end)).or_insert_with(|| Rename {
                name: name.to_string(),
                tail: tail.to_string(),
                alias: alias.clone(),
                active: [false; 2],
            });
            ensure!(!rename.active[build], "duplicate variadic callee in one configuration");
            rename.active[build] = true;
        }
    }
    ensure!(used == aliases.values().collect(), "missing specialized C call");
    Ok(edits)
}

type Ranges = Vec<(PathBuf, usize, usize)>;
fn rewrite(check: &CallCheck<'_, '_>, lib: &Path, edits: Edits) -> Result<Vec<Value>> {
    if edits.is_empty() {
        return Ok(Vec::new());
    }
    let src = check.source;
    let provider = ident(check.provider);
    let mut inputs = [Ranges::new(), Ranges::new()];
    let mut outputs = [Ranges::new(), Ranges::new()];
    let mut files = BTreeMap::new();
    let mut result = vec![];
    for (file, locations) in edits {
        let text = fs::read_to_string(&file)?;
        let path = file.strip_prefix(src)?;
        let mut updated = String::new();
        let mut cursor = 0;
        for (loc, Rename { name, tail, alias, active }) in locations {
            ensure!(loc.0 >= cursor, "overlapping variadic calls");
            let callee = text.get(loc.0..loc.1).context("missing variadic callee")?;
            let expr = syn::parse_str::<syn::ExprPath>(callee)?;
            ensure!(
                expr.qself.is_none()
                    && expr.attrs.is_empty()
                    && expr.path.segments.iter().all(|s| s.arguments.is_none()),
                "expected direct C callee"
            );
            let token = expr.path.segments.last().context("empty variadic path")?.ident.span().byte_range();
            ensure!(token.end == callee.len(), "unexpected variadic path range");
            let lo = loc.0 + token.start;
            let word = &callee[token.start..];
            let replacement = if lo == loc.0 {
                format!("::{provider}::{alias}")
            } else {
                ensure!(word == name, "unexpected qualified variadic callee");
                alias.clone()
            };
            updated.push_str(&text[cursor..loc.0]);
            let start = updated.len();
            updated.push_str(&text[loc.0..lo]);
            updated.push_str(&replacement);
            for (i, present) in active.into_iter().enumerate() {
                if present {
                    inputs[i].push((path.to_owned(), loc.0, loc.1));
                    outputs[i].push((path.to_owned(), start, updated.len()));
                }
            }
            cursor = loc.1;
            let promoted = tail.split(',').filter(|s| !s.is_empty()).collect::<Vec<_>>();
            result.push(json!({"file":path,"byte":lo,"symbol":name,"promoted":promoted,"import":alias,"before":word,"after":replacement}));
        }
        updated.push_str(&text[cursor..]);
        files.insert(file, updated);
    }
    let before =
        [check.expansion(lib, false, "callee", &inputs[0])?, check.expansion(lib, true, "callee", &inputs[1])?];
    for (file, text) in files {
        fs::write(file, text)?;
    }
    for i in 0..2 {
        ensure!(
            before[i] == check.expansion(lib, i == 1, "callee", &outputs[i])?,
            "callee change affected expanded syntax elsewhere"
        );
    }
    Ok(result)
}

#[cfg(test)]
pub(super) fn specialize(check: &CallCheck<'_, '_>, lib: &Metadata, client: &Client) -> Result<Value> {
    specialize_projected(check, check.resolver, lib, client)
}

pub(super) fn specialize_projected(
    check: &CallCheck<'_, '_>,
    model: &Resolver<'_>,
    lib: &Metadata,
    client: &Client,
) -> Result<Value> {
    let fixed = lib.fixed.as_deref().context("missing fixed C imports")?;
    let before = crate::emit::hash(check.source)?;
    let aliases = &client.aliases;
    let (states, conversions) = check.arguments(&lib.rust, &client.conversions)?;
    let sites = sites(
        check.source,
        aliases,
        states.iter().enumerate().flat_map(|(i, s)| s.sites.iter().cloned().map(move |row| (i, row))),
    )?;
    let files = sites.keys().cloned().collect::<BTreeSet<_>>();
    let imports = || Inventory::capture_with(files.clone(), |test| check.unused(&lib.rust, test));
    let prior = imports()?;
    let edits = rewrite(check, &lib.rust, sites)?;
    let removed = prior.clean_against(check.source, imports()?)?;
    for previous in &states {
        let projected = CallCheck { resolver: model, ..*check };
        check.check_projection(previous, &lib.rust, (&projected, fixed), aliases)?;
    }
    let mut report = json!({"rule":CALL_RULE,"classification":"foreign","provider":check.provider,
        "checked":["library","test"],"sites":edits,"input_sha256":before,"output_sha256":crate::emit::hash(check.source)?,
        "removed_imports":removed,
        "limit":"Only direct callees and newly unused private imports change. The C argument convention and any flag or format requirements still need review."});
    if !conversions.is_empty() {
        report["argument_conversions"] = json!(conversions);
        report["limit"] = json!(
            "Checked representation conversions, direct callees and newly unused private imports. The command, arguments and foreign contract still need review."
        );
    }
    for (key, class) in
        [("static_reborrows", "static"), ("local_reborrows", "local"), ("constant_reborrows", "constant")]
    {
        let [library, tests] =
            states.each_ref().map(|s| s.reborrows.iter().filter(|e| e["source"] == class).collect::<Vec<_>>());
        if !library.is_empty() || !tests.is_empty() {
            report[key] = json!({"library":library,"tests":tests,
              "verification":"Complete fixed-signature MIR agrees with a private variadic control with explicit reborrows of the same type and mutability."});
        }
    }
    Ok(report)
}

impl Projection {
    #[cfg(test)]
    pub(crate) fn specialize(
        &self,
        check: &CallCheck<'_, '_>,
        forwarded: Option<&crate::forward::Applied>,
    ) -> Result<Option<Value>> {
        self.specialize_client(check, forwarded, None)
    }

    pub(crate) fn specialize_client(
        &self,
        check: &CallCheck<'_, '_>,
        forwarded: Option<&crate::forward::Applied>,
        published: Option<(&Path, &BTreeMap<String, String>)>,
    ) -> Result<Option<Value>> {
        let Some(model) = &self.specializations else { return Ok(None) };
        let Some(client) = model.clients.get(check.name) else { return Ok(None) };
        ensure!(self.allowed.contains(check.name), "specialization requires a checked consumer");
        let dir = check.source.parent().context("missing caller stage")?;
        ensure!(
            dir.join("dispatch.json").try_exists()? == forwarded.is_some(),
            "missing or stale dispatch evidence for C calls"
        );
        if let Some(earlier) = forwarded {
            ensure!(earlier.report["native"].is_null(), "variadic specialization overlaps native method forwarding");
        }
        let pair = if let Some(path) = self.shared.get(check.name) {
            let (root, labels) = published.context("shared C interface needs its generated dependencies")?;
            Some(path.published(check, &model.metadata, root, labels)?)
        } else {
            None
        };
        let reference = CallCheck { resolver: pair.as_ref().map_or(check.resolver, |c| &c.rust), ..*check };
        let fixed_check = CallCheck { resolver: pair.as_ref().map_or(check.resolver, |c| &c.fixed), ..*check };
        let mut change = specialize_projected(&reference, fixed_check.resolver, &model.metadata, client)?;
        if let Some(pair) = &pair {
            change[self.shared[check.name].key()] = pair.report.clone();
        }
        if let Some(earlier) = forwarded {
            let fixed = model.metadata.fixed.as_deref().context("missing fixed C imports")?;
            fixed_check.recheck_dispatch(fixed, earlier)?;
            change["dispatch"] = json!({"concrete":earlier.report["concrete"],"tracked_references":earlier.report["tracked_references"]});
        }
        change["provider_label"] = json!(self.label);
        change["consumer"] = json!(check.name);
        change["package_id"] = json!(check.package.package_id);
        Ok(Some(change))
    }
}
