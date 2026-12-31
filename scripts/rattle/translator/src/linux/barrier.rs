//! Recognize empty inout(reg) compiler barriers. Keep the data dependency
//! and the optimizer barrier with the stock hint intrinsic. No CPU fence,
//! syscall, memory operand, or actual instruction is covered by this rule.
use super::{
    BTreeMap, Context, Items, Package, Path, PathBuf, Resolver, Result, Spanned, Value, Visit, at, ensure, fs, json,
};
use std::collections::BTreeSet;
use syn::{Ident, LitStr, Token, parse::ParseStream};

#[cfg(test)]
mod tests;

#[derive(Debug, Eq, PartialEq, Clone)]
struct Use {
    end: usize,
    binding: usize,
    name: String,
    bits: u32,
    ty: String,
    owner: String,
}

#[derive(Debug, Default, Eq, PartialEq)]
struct File {
    import: Option<usize>,
    assembly: BTreeSet<usize>,
    calls: BTreeMap<usize, Use>,
}

type Inventory = BTreeMap<PathBuf, File>;

// DefPathHash includes the build's stable crate ID. Compare those hashes
// within each build. Compare paths, bindings and types across builds.
fn read(src: &Path, rows: &str, after: bool) -> Result<(Inventory, Vec<String>)> {
    let mut files = Inventory::new();
    let mut owners = BTreeMap::new();
    for row in rows.lines().filter(|s| s.starts_with("barrier\t") || s.starts_with("linux_")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["linux_import", site, "false"] if !after => {
                let (file, byte) = at(src, site)?;
                ensure!(files.entry(file).or_default().import.replace(byte).is_none(), "ambiguous assembly imports");
            }
            ["linux_asm", site, "unsupported", "0"] if !after => {
                let (file, byte) = at(src, site)?;
                ensure!(files.entry(file).or_default().assembly.insert(byte), "duplicate assembly expansion");
            }
            ["barrier", kind, site, last, local, name, bits, ty, owner, hash]
                if *kind == if after { "opaque" } else { "asm" } =>
            {
                let (file, byte) = at(src, site)?;
                let (other, end) = at(src, last)?;
                let (origin, binding) = at(src, local)?;
                ensure!(
                    file == other && file == origin && binding < byte && byte < end,
                    "unresolved compiler barrier position"
                );
                let call = Use {
                    end,
                    binding,
                    name: name.to_string(),
                    bits: bits.parse()?,
                    ty: ty.to_string(),
                    owner: owner.to_string(),
                };
                owners.insert((file.clone(), byte), hash.to_string());
                ensure!(
                    files.entry(file).or_default().calls.insert(byte, call).is_none(),
                    "duplicate compiler barrier"
                );
            }
            _ => anyhow::bail!("mixed or ambiguous compiler barriers"),
        }
    }
    ensure!(!files.is_empty() && files.values().all(|f|!f.calls.is_empty() &&
        (after || (f.import.is_some() && f.assembly.iter().eq(f.calls.keys())))),"unaccounted assembly in compiler barrier package");
    Ok((files, owners.into_values().collect()))
}

impl Use {
    fn check(&self, mac: &syn::Macro) -> Result<()> {
        ensure!(
            mac.path.is_ident("asm")
                && matches!(mac.delimiter, syn::MacroDelimiter::Paren(_))
                && mac.span().byte_range().end == self.end,
            "expected a direct assembly barrier"
        );
        let (text, op, class, name) = mac.parse_body_with(|s: ParseStream<'_>| {
            let text = s.parse::<LitStr>()?;
            s.parse::<Token![,]>()?;
            let op = s.parse::<Ident>()?;
            let reg;
            syn::parenthesized!(reg in s);
            let class = reg.parse::<Ident>()?;
            if !reg.is_empty() {
                return Err(reg.error("invalid register class"));
            }
            let name = s.parse::<Ident>()?;
            s.parse::<Option<Token![,]>>()?;
            Ok((text.value(), op, class, name))
        })?;
        ensure!(
            matches!((text.as_str(), self.bits), ("/*{0}*/", 64) | ("/*{0:e}*/", 32))
                && op == "inout"
                && class == "reg"
                && name == self.name,
            "unexpected optimizer barrier operand"
        );
        Ok(())
    }
}

fn rewrite(src: &Path, plan: Inventory) -> Result<(Inventory, Vec<Value>)> {
    let mut expected = Inventory::new();
    let mut edits = Vec::new();
    for (path, file) in plan {
        let original = fs::read_to_string(&path)?;
        let syntax = syn::parse_file(&original)?;
        let mut items = Items::default();
        items.visit_file(&syntax);
        let import = file.import.context("missing barrier import")?;
        let item = items.imports.get(&import).context("no matching barrier import")?;
        let range = item.span().byte_range();
        ensure!(
            matches!(item.vis, syn::Visibility::Inherited)
                && matches!(original.get(import..range.end), Some("use core::arch::asm;" | "use std::arch::asm;"))
                && item.attrs.iter().all(|a| a.path().is_ident("cfg")),
            "unsupported barrier import"
        );
        let mut output = original.clone();
        let blank = original[range.clone()]
            .bytes()
            .map(|b| if b == b'\n' || b == b'\r' { b as char } else { ' ' })
            .collect::<String>();
        output.replace_range(range.clone(), &blank);
        let mut deltas = BTreeMap::new();
        let mut changes = vec![];
        for (byte, mut call) in file.calls {
            call.check(items.macros.get(&byte).context("missing assembly expression")?)?;
            ensure!(byte >= range.end || call.end <= range.start, "overlapping barrier import");
            let source = original.get(byte..call.end).context("invalid optimizer barrier")?;
            ensure!(!source.contains(['\n', '\r']), "multiline compiler barrier");
            let name = &call.name;
            // Preserve statement attributes on the block. Applying cfg
            // directly to an assignment needs nightly expression attributes.
            let replacement = format!("{{ {name} = ::core::hint::black_box({name}) }}");
            let shift = |at: usize| {
                at.checked_add_signed(deltas.range(..=at).map(|(_, d)| *d).sum()).context("invalid barrier shift")
            };
            let start = shift(byte)?;
            let end = shift(call.end)?;
            ensure!(output.get(start..end) == Some(source), "overlapping compiler barrier edits");
            output.replace_range(start..end, &replacement);
            changes.push(json!({"byte":byte,"binding":call.binding,"operand":name,"type":call.ty,
                "bits":call.bits,"owner":call.owner,"before":source,"after":replacement}));
            call.binding = shift(call.binding)?;
            deltas.insert(call.end, replacement.len() as isize - source.len() as isize);
            call.end = start + replacement.len() - 2;
            expected.entry(path.clone()).or_default().calls.insert(start + 2, call);
        }
        syn::parse_file(&output)?;
        fs::write(&path, output)?;
        edits.push(json!({"file":path.strip_prefix(src)?,"import":import,"calls":changes}));
    }
    Ok((expected, edits))
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Value>> {
    if !rows.lines().any(|s| s.starts_with("barrier\tasm\t")) {
        return Ok(None);
    }
    let (plan, selected) = read(src, rows, false)?;
    let (other, alternate) = read(src, &r.discover_mode(id, p, src, !p.test)?, false)?;
    ensure!(other == plan, "different assembly barriers under cfg(test)");
    let owners = if p.test { [alternate, selected] } else { [selected, alternate] };
    let original = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let (expected, edits) = rewrite(src, plan)?;
    let mut after = vec![];
    for (test, before) in [false, true].into_iter().zip(owners) {
        r.check_lints(id, p, src, test)?;
        let (observed, hashes) = read(src, &r.discover_mode(id, p, src, test)?, true)?;
        ensure!(observed == expected && hashes == before, "changed compiler barrier binding, type or position");
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &original[0], Some(&original[1]), &after)?;
    Ok(Some(json!({"rule":"identity register barrier","classification":"experimental","sites":edits,
        "tracked_references":tracked,
        "verification":"rustc resolved the same local, owner and word type for each empty inout register template and each assignment from core::hint::black_box in library and test builds.",
        "limit":"An optimizer barrier on the selected backend. No instruction, hardware fence or register choice is emulated."})))
}
