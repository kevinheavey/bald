//! Specialize public delegates in their defining crate. A caller cannot
//! reach private fields or a provider's private pointer helpers.
use super::*;

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Definition {
    target: Instance,
    call: usize,
}
fn inventory(kind: Delegate, src: &Path, records: &str) -> Result<BTreeMap<Definition, String>> {
    let mut out = BTreeMap::new();
    let prefix = match kind {
        Delegate::TextKey => "key_export\t",
        Delegate::ByteSink => "sink_export\t",
    };
    for row in records.lines().filter_map(|l| l.strip_prefix(prefix)) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [site, active, name, hash] = fields.as_slice() else { bail!("invalid public delegate") };
        let (file, definition) = at(src, site)?;
        let (body, call) = at(src, active)?;
        ensure!(body == file && !name.contains([',', '|']), "invalid delegate site");
        let (index, input, method) = match kind {
            Delegate::TextKey => (1, Input::Text, true),
            Delegate::ByteSink => (0, Input::Slice("u8".into()), false),
        };
        let target = Instance { file, definition, name: name.to_string(), index, input, method };
        ensure!(out.insert(Definition { target, call }, hash.to_string()).is_none(), "duplicate delegate identity");
    }
    Ok(out)
}

pub(crate) fn apply(
    kind: Delegate,
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    records: &str,
) -> Result<Option<Value>> {
    let first = inventory(kind, src, records)?;
    if first.is_empty() {
        return Ok(None);
    }
    let (second, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let Some(second) = second else { return Ok(None) };
    let other = inventory(kind, src, &second)?;
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    let mut texts = BTreeMap::new();
    for file in files {
        texts.insert(file.clone(), fs::read_to_string(&file)?);
    }
    let mut changes = BTreeMap::new();
    let mut copies = Vec::new();
    let mut specs = [Vec::new(), Vec::new()];
    // Rust uses distinct crate disambiguators for the test executable
    // and the library. Match by the same declaration and field call,
    // then require *each* compiler to confirm its own original identity.
    let (lib, harness) = if p.test { (&other, &first) } else { (&first, &other) };
    for (def, hash) in lib {
        // Do not generalize across cfg modes that choose a different field,
        // different operation, or different return path.
        let Some(test_hash) = harness.get(def) else { continue };
        let name = kind.alias(hash)?;
        let target = &def.target;
        let file = &target.file;
        let Some(text) = texts.get(file) else { continue };
        let Some(body) = source::specialize(text, target, &name, Some(def.call))? else { continue };
        ensure!(!texts.values().any(|s| s.contains(&name)), "delegate name collision");
        for (spec, key) in specs.iter_mut().zip([hash, test_hash]) {
            let mode = if target.method { "export" } else { "sink" };
            spec.push(format!("{mode},{name},{key},{}", target.name));
        }
        copies.push(json!({"file":file.strip_prefix(src)?,"source":target.name,"source_byte":target.definition,
            "identity":hash,"test_identity":test_hash,"generated":name,"body_sha256":digest_bytes(body.text.as_bytes())}));
        changes.entry(file).or_insert_with(source::Changes::default).insert(body.offset, body.text);
    }
    if copies.is_empty() {
        return Ok(None);
    }
    let before = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    for (file, edits) in changes {
        edits.write(file, &texts[file])?;
    }
    let mut after = vec![];
    for (test, spec) in [false, true].into_iter().zip(specs) {
        r.check_lints(id, p, src, test)?;
        r.slice_calls(id, p, src, test, &spec.join("|"), "")?;
        after.push(r.forward(id, p, src, test)?);
    }
    let refs = crate::script::check_forward_locations(&p.src, src, &before[0], Some(&before[1]), &after)?;
    let package = src.parent().context("missing delegate provider package")?;
    crate::save_json(
        &package.join(kind.declarations()),
        &json!({"unit":id,"package_id":p.package_id,"features":p.features,"methods":copies}),
    )?;
    if kind == Delegate::ByteSink {
        return Ok(Some(json!({"classification":"experimental","rule":"public byte sink delegates","copies":copies,
            "checked":["library","test"],"tracked_references":refs,
            "evidence":"Rustc checks the [u8] substitution, full signature, destination trait call, closure captures and complete MIR for each copy.",
            "limit":"Adds hidden public functions for mutable byte outputs. A downstream caller needs its own check. Native callees remain external."})));
    }
    Ok(Some(json!({"classification":"experimental","rule":"public string key delegates","copies":copies,
        "checked":["library","test"],"tracked_references":refs,
        "evidence":"Rustc instantiates each generic method at str and compares the selected field operation, complete signature and MIR to its public copy.",
        "limit":"Adds hidden public methods for direct shared text key delegates. Each downstream call needs an independent Rust check."})))
}
