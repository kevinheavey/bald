//! Share one nominal representation of core's vector types across crates.
//! The Rust facade re-exports the original types. The Rattle implementation
//! wraps equal-width SIMD values and implements a checked subset of the
//! x86_64 integer vector operations. The Rattle backend requires AVX2.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::Path,
};
use syn::{UseTree, visit::Visit};

mod intrinsics;
mod legacy;
use intrinsics::Intrinsics;

#[cfg(test)]
mod tests;

pub const NAME: &str = "rt_simd";
const MANIFEST: &str = "vector-dependency.json";

#[derive(Debug, Eq, PartialEq, Serialize)]
struct Vector {
    lane: String,
    count: usize,
    size: usize,
    align: usize,
}
type Types = BTreeMap<String, Vector>;
#[derive(Eq, PartialEq)]
struct Import {
    scope: String,
    items: BTreeSet<String>,
}
type Imports = crate::test_scope::modules::Sites<Import>;

#[derive(Default)]
struct Operations {
    counts: BTreeMap<String, usize>,
    controls: BTreeMap<String, Vec<(String, String)>>,
    parameters: Vec<Value>,
    legacy: crate::test_scope::modules::Sites<legacy::Call>,
}

impl Operations {
    fn check(&self, available: &Intrinsics) -> Result<BTreeMap<&str, Vec<u8>>> {
        let mut bytes = BTreeMap::new();
        for (name, &n) in &self.counts {
            if name == "_mm_prefetch" {
                // A proof can succeed even with a bare return here. The
                // machine check also rejects a per-hint foreign call.
                bail!(
                    "unsupported x86_64 operation _mm_prefetch: no inline cache hint in stock Rattle. The unproved assembly reference omits it. See audit/prefetch.py"
                );
            }
            ensure!(available.signatures.contains_key(name), "unsupported x86_64 operation {name}");
            if let Some(&limit) = available.limits.get(name) {
                let inputs = self.controls.get(name).context("missing SIMD controls")?;
                ensure!(n == inputs.len(), "unresolved SIMD controls for {name}");
                let mut values = Vec::with_capacity(n);
                for (input, location) in inputs {
                    for number in input.split(',') {
                        let value = number.parse::<u8>().with_context(|| {
                            format!("{name} requires an explicit const argument resolved to 0..=255 at {location}")
                        })?;
                        ensure!(value <= limit, "invalid {name} control {value} at {location}, expected 0..={limit}");
                        values.push(value);
                    }
                }
                bytes.insert(name.as_str(), values);
            }
        }
        ensure!(bytes.len() == self.controls.len(), "unexpected SIMD controls");
        Ok(bytes)
    }
}

fn read(src: &Path, rows: &str) -> Result<(Types, Imports, Operations)> {
    let mut types = Types::new();
    let mut imports = Imports::new();
    let mut uses = Operations::default();
    let mut complete = false;
    for line in rows.lines().filter(|s| s.starts_with("vector_")) {
        ensure!(!complete, "extra vector records");
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["vector_type", name, lane, n, size, align, definition] => {
                ensure!(
                    syn::parse_str::<syn::Ident>(name).is_ok()
                        && ["core", "std"].iter().any(|k| **definition == format!("{k}::arch::x86_64::{name}")),
                    "unrecognized vector definition {definition}"
                );
                let bytes = match *lane {
                    "i8" | "u8" => 1,
                    "i16" | "u16" => 2,
                    "i32" | "u32" | "f32" => 4,
                    "i64" | "u64" | "f64" => 8,
                    // An unsupported lane is never replaced with different arithmetic.
                    _ => continue,
                };
                let value =
                    Vector { lane: lane.to_string(), count: n.parse()?, size: size.parse()?, align: align.parse()? };
                ensure!(
                    value.count.is_power_of_two()
                        && value.count <= 64
                        && value.size == bytes * value.count
                        && value.size == value.align
                        && matches!(value.size, 16 | 32 | 64),
                    "unexpected vector layout for {name}"
                );
                ensure!(types.insert(name.to_string(), value).is_none(), "ambiguous vector name");
            }
            ["vector_import", loc, scope @ ("direct" | "via" | "glob"), name] => {
                let (path, start) = crate::storage::at(src, loc)?;
                let entry = imports
                    .entry(path)
                    .or_default()
                    .entry(start)
                    .or_insert_with(|| Import { scope: scope.to_string(), items: BTreeSet::new() });
                ensure!(entry.scope == *scope, "mixed vector import paths");
                entry.items.insert(name.to_string());
            }
            ["vector_export"] => bail!("cannot replace public architecture exports"),
            ["vector_use", name, n] => {
                let n = n.parse()?;
                ensure!(n > 0 && uses.counts.insert(name.to_string(), n).is_none(), "invalid operation count");
            }
            ["vector_control", name, value, location] => {
                uses.controls.entry(name.to_string()).or_default().push((value.to_string(), location.to_string()));
            }
            ["vector_parameter", name, values, site, method, parameter] => {
                let (file, byte) = crate::storage::at(src, site)?;
                let known = values.split(',').map(str::parse::<u8>).collect::<Result<BTreeSet<_>, _>>()?;
                ensure!(!known.is_empty(), "empty SIMD parameter domain");
                uses.controls.entry(name.to_string()).or_default().push((values.to_string(), site.to_string()));
                uses.parameters.push(json!({"file":file.strip_prefix(src)?,"byte":byte,"function":name,
                    "trait_method":method, "parameter":parameter, "values":known}));
            }
            ["vector_legacy", name, start, end, nargs, token] => {
                legacy::record(&mut uses.legacy, src, name, start, end, nargs, token)?;
            }
            ["vector_foreign", path] => bail!("foreign vector signature requires ABI review at {path}"),
            ["vector_types_complete"] => complete = true,
            _ => bail!("invalid vector inventory"),
        }
    }
    ensure!(complete && !imports.is_empty() && !types.is_empty(), "incomplete vector inventory");
    let has = |scope: &str| imports.values().flat_map(|i| i.values()).any(|i| i.scope == scope);
    ensure!(!has("via") || has("glob"), "indirect vector import without a private glob");
    Ok((types, imports, uses))
}

fn declaration(types: &Types, operations: &Intrinsics, rust: bool) -> String {
    let mut source = String::from("#![allow(non_camel_case_types)]\n");
    if !rust {
        source.push_str("mod access;\n");
    }
    source.push_str("pub mod x86_64 {\n");
    for (name, ty) in types {
        let Vector { lane, count, size, align } = ty;
        if rust {
            source.push_str(&format!("    pub use ::core::arch::x86_64::{name};\n"));
        } else {
            source.push_str(&format!(
                "    #[repr(transparent)]
    #[derive(Clone, Copy)]
    pub struct {name}(core::simd::Simd<{lane}, {count}>);\n"
            ));
            // The integer register formatter is a tuple of signed i64
            // lanes. Debug on the underlying Simd would print an array.
            if lane == "i64" {
                let fields = (0..*count).map(|i| format!(".field(&lanes[{i}])")).collect::<String>();
                source.push_str(&format!(
                    "    impl std::fmt::Debug for {name} {{
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{
            let lanes = self.0.to_array();
            f.debug_tuple(\"{name}\"){fields}.finish()
        }}
    }}\n"
                ));
            }
        }
        source.push_str(&format!(
            "    const _: () = {{
        assert!(core::mem::size_of::<{name}>() == {size});
        assert!(core::mem::align_of::<{name}>() == {align});
    }};\n"
        ));
    }
    if rust {
        operations.facade(&mut source);
    } else {
        operations.native(&mut source);
    }
    source.push_str("}\n");
    source
}

#[derive(Default)]
struct Uses<'a>(BTreeMap<usize, &'a syn::ItemUse>);

impl<'a> Visit<'a> for Uses<'a> {
    fn visit_item_use(&mut self, item: &'a syn::ItemUse) {
        let first = match item.vis {
            syn::Visibility::Public(v) => v.span.byte_range().start,
            _ => item.use_token.span.byte_range().start,
        };
        self.0.insert(first, item);
    }
}

fn names(tree: &UseTree, found: &mut BTreeSet<String>) -> Result<()> {
    match tree {
        UseTree::Name(n) => {
            found.insert(n.ident.to_string());
        }
        UseTree::Rename(n) => {
            found.insert(n.ident.to_string());
        }
        UseTree::Group(g) => {
            for t in &g.items {
                names(t, found)?
            }
        }
        _ => bail!("expected individually named vector types"),
    }
    Ok(())
}

fn prefix(
    item: &syn::ItemUse,
    expected: &BTreeSet<String>,
    types: &Types,
    operations: &Intrinsics,
) -> Result<Range<usize>> {
    let UseTree::Path(krate) = &item.tree else { bail!("need an explicit architecture path") };
    let UseTree::Path(arch) = &*krate.tree else { bail!("need an explicit architecture module") };
    ensure!((krate.ident == "core" || krate.ident == "std") && arch.ident == "arch", "indirect vector import");
    let mut resolved = BTreeSet::new();
    match &*arch.tree {
        UseTree::Path(target) if target.ident == "x86_64" && matches!(*target.tree, UseTree::Glob(_)) => {
            resolved.insert("x86_64".to_owned());
        }
        UseTree::Path(target) if target.ident == "x86_64" => {
            names(&target.tree, &mut resolved)?;
            ensure!(
                resolved.iter().all(|s| types.contains_key(s) || operations.signatures.contains_key(s)),
                "unsupported vector type or mixed intrinsic import"
            );
        }
        tree => {
            names(tree, &mut resolved)?;
            ensure!(resolved.iter().map(String::as_str).eq(["x86_64"]), "mixed architecture module import");
        }
    }
    ensure!(resolved == *expected, "unresolved vector bindings");
    Ok(krate.ident.span().byte_range().start..arch.ident.span().byte_range().end)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, Value)> {
    ensure!(p.edition != "2015", "vector imports require an extern prelude");
    let inventory = |test| read(src, &r.discover_mode(id, p, src, test)?);
    let (types, imports, mut uses) = inventory(false)?;
    let (test_types, test_imports, mut test_uses) = inventory(true)?;
    ensure!(types == test_types, "vector types differ under cfg(test)");
    let operations = Intrinsics::new(&types)?;
    let legacy =
        legacy::prepare(src, id, p, r, std::mem::take(&mut uses.legacy), std::mem::take(&mut test_uses.legacy))?;
    let controls = uses.check(&operations)?;
    let test_controls = test_uses.check(&operations)?;
    let mut renumbered = [0; 2];
    let mut converted = vec![];
    let (imports, test_imports) = if legacy.edits.is_empty() {
        (imports, test_imports)
    } else {
        // Keep this comparison separate from the import pass. Resolving
        // again also obtains fresh byte positions for later imports.
        let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
        converted = legacy.rewrite(src, &operations)?;
        let mut verify = |test: bool, original: &Operations, values: &BTreeMap<&str, Vec<u8>>| -> Result<Imports> {
            let i = usize::from(test);
            renumbered[i] = legacy::compare(&before[i], &r.qualified_mir(id, p, src, test)?)?;
            let (current, imports, updated) = inventory(test)?;
            ensure!(
                current == types
                    && original.counts == updated.counts
                    && updated.legacy.is_empty()
                    && &updated.check(&operations)? == values,
                "changed SIMD controls or operations under test={test}"
            );
            Ok(imports)
        };
        (verify(false, &uses, &controls)?, verify(true, &test_uses, &test_controls)?)
    };
    let merged = crate::test_scope::modules::merge(src, id, p, r, imports, test_imports, "vector imports")?;
    let reference = declaration(&types, &operations, true);
    let inputs = merged.inputs.as_ref().or(legacy.inputs.as_ref());
    let changes = r.check_facade_inputs(id, p, src, (NAME, &reference), inputs, || {
        let mut changes = vec![];
        for (path, sites) in merged.sites {
            let mut code = fs::read_to_string(&path)?;
            let syntax = syn::parse_file(&code)?;
            let mut uses = Uses::default();
            uses.visit_file(&syntax);
            for (offset, Import { items, scope }) in sites.into_iter().rev() {
                let item = uses.0.get(&offset).context("vector imports must be private and direct")?;
                if scope == "via" {
                    ensure!(matches!(item.vis, syn::Visibility::Inherited), "unexpected exported vector relay");
                    changes.push(
                        json!({"file":path.strip_prefix(src)?,"byte":offset,"items":items,"via_local_module":true}),
                    );
                    continue;
                }
                ensure!(
                    if scope == "glob" {
                        matches!(item.vis, syn::Visibility::Public(_))
                            && items.iter().map(String::as_str).eq(["x86_64"])
                    } else {
                        matches!(item.vis, syn::Visibility::Inherited)
                    },
                    "vector imports must be private and direct"
                );
                let range = prefix(item, &items, &types, &operations)?;
                let original = code.get(range.clone()).context("invalid import span")?;
                ensure!(matches!(original, "core::arch" | "std::arch"), "non-canonical architecture prefix");
                code.replace_range(range.clone(), &format!("{NAME:width$}", width = range.len()));
                let mut change = json!({"file":path.strip_prefix(src)?,"byte":offset,"items":items});
                if scope == "glob" {
                    change["private_module_glob"] = json!(true);
                }
                changes.push(change);
            }
            fs::write(path, code)?;
        }
        Ok(changes)
    })?;
    let label = operations.publish(root, &declaration(&types, &operations, false))?;
    let wide_mask =
        uses.counts.contains_key("_mm256_movemask_epi8") || test_uses.counts.contains_key("_mm256_movemask_epi8");
    let limit = if wide_mask {
        "Review _mm256_movemask_epi8 at the call site. Stock Rattle kept 256-bit masks in loops but split the standalone comparison into two halves. AVX2 required."
    } else {
        "Rattle on x86-64 requires AVX2. No foreign vector ABI or whole-program equivalence claim."
    };
    let mut edit = json!({"rule":"nominal vector types","classification":"experimental","fixed_width":converted.is_empty(),
        "library":label,"vectors":types,"imports":changes,"rust_facade_sha256":digest_bytes(reference.as_bytes()),
        "operations":{"library":uses.counts,"test":test_uses.counts,"available":operations.signatures,
            "imm8":operations.limits.iter().filter_map(|(k,v)| (*v==255).then_some(k)).collect::<Vec<_>>(),
            "control_maximum":operations.limits,"controls":{"library":controls,"test":test_controls}},
        "debug":types.iter().filter(|(_,v)|v.lane=="i64").map(|(name,_)|name).collect::<Vec<_>>(),
        "codegen":{"requires":"avx2","review_wide_masks":wide_mask},
        "verification":"Rust signatures and qualified MIR in both modes. Check native operations and clients separately.",
        "limit":limit});
    if !merged.separate.is_empty() {
        edit["configuration_specific_files"] = json!(merged.separate);
    }
    if !converted.is_empty() {
        edit["legacy_controls"] = json!({"sites":converted,"configuration_specific_files":legacy.separate,
            "renumbered_literals":{"library":renumbered[0],"test":renumbered[1]},
            "verification":"Re-resolved operation and control inventories. Compared library and test MIR before changing imports. Only unused literal ordinals within the same body may permute."});
    }
    if !uses.parameters.is_empty() || !test_uses.parameters.is_empty() {
        edit["operations"]["parameters"] = json!({"library":uses.parameters,"test":test_uses.parameters});
    }
    crate::save_json(&src.parent().unwrap().join(MANIFEST), &edit)?;
    Ok((label, edit))
}

pub fn dependency(root: &Path, package: &Path) -> Result<Option<String>> {
    crate::support::dependency(root, package, MANIFEST, NAME)
}
