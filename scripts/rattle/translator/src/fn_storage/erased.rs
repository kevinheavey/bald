//! Recover the lifetime on an intermediate C pointer. Keep both the
//! callback body and the final cast to a C void pointer exactly as written.
use super::*;
use crate::mir_labels::local;
use syn::{Expr, GenericArgument, PathArguments, Type};

#[derive(Debug, PartialEq, Eq, Clone, Serialize)]
struct Site {
    owner: String,
    callback: String,
    declared: String,
    pointer: String,
    destination: String,
    bound: bool,
}
type Sites = BTreeMap<PathBuf, BTreeMap<(usize, usize), Site>>;
pub(crate) fn candidate(facts: &str) -> bool {
    facts.lines().any(|s| s.starts_with("erased_callback\t") && s.split('\t').nth(3) == Some("implicit"))
}
fn collect(src: &Path, facts: &str) -> Result<Sites> {
    let mut sites = Sites::new();
    for row in facts.lines().filter(|s| s.starts_with("erased_callback\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["erased_callback", lo, hi, mode @ ("bound" | "implicit"), owner, callback, declared, pointer, destination] =
            fields.as_slice()
        else {
            bail!("invalid callback lifetime evidence")
        };
        let (file, i) = at(src, lo)?;
        let (end, j) = at(src, hi)?;
        let site = Site {
            owner: owner.to_string(),
            callback: callback.to_string(),
            declared: declared.to_string(),
            pointer: pointer.to_string(),
            destination: destination.to_string(),
            bound: *mode == "bound",
        };
        ensure!(
            i < j && file == end && sites.entry(file).or_default().insert((i, j), site).is_none(),
            "ambiguous callback lifetime"
        );
    }
    Ok(sites)
}

fn arguments(path: &syn::Path) -> Option<&syn::AngleBracketedGenericArguments> {
    let PathArguments::AngleBracketed(args) = &path.segments.last()?.arguments else { return None };
    Some(args)
}

fn positions(ty: &Type) -> Option<(usize, usize)> {
    let Type::BareFn(f) = ty else { return None };
    let abi = f.abi.as_ref()?;
    if f.lifetimes.is_some() || f.inputs.len() != 1 || !f.inputs[0].attrs.is_empty() {
        return None;
    }
    let Type::Ptr(ptr) = &f.inputs[0].ty else { return None };
    let Type::Path(boxed) = &*ptr.elem else { return None };
    let args = arguments(&boxed.path)?;
    let GenericArgument::Type(Type::TraitObject(obj)) = args.args.first()? else { return None };
    if args.args.len() != 1
        || obj.dyn_token.is_none()
        || obj.bounds.len() != 1
        || !matches!(obj.bounds[0], syn::TypeParamBound::Trait(_))
    {
        return None;
    }
    Some((abi.extern_token.span.byte_range().start, obj.span().byte_range().end))
}

pub(super) fn rewrite(input: &str) -> Result<String> {
    let call = syn::parse_str::<syn::ExprCall>(input)?;
    let Expr::Path(op) = &*call.func else { bail!("expected a direct transmute") };
    let args = arguments(&op.path).context("expected explicit transmute arguments")?;
    ensure!(args.args.len() == 2 && call.args.len() == 1, "expected a direct callback cast");
    let GenericArgument::Type(ty) = &args.args[0] else { bail!("expected a callback type") };
    let Expr::Cast(cast) = &call.args[0] else { bail!("expected an explicit callback cast") };
    ensure!(matches!(*cast.expr, Expr::Path(_)), "expected named callback");
    let mut output = input.to_owned();
    let mut limit = input.len();
    for pointer in [&*cast.ty, ty] {
        let (start, end) =
            positions(pointer).context("expected C function with a raw pointer to a boxed trait object")?;
        ensure!(start < end && end < limit && input.get(start..end).is_some(), "overlapping callback lifetime edits");
        output.insert_str(end, " + '__bald_callback");
        output.insert_str(start, "for<'__bald_callback> ");
        limit = start;
    }
    Ok(output)
}

fn edit(src: &Path, sites: &Sites) -> Result<(Sites, Vec<Value>)> {
    let mut inventory = vec![];
    let mut expected = Sites::new();
    for (file, rows) in sites {
        let input = fs::read_to_string(file)?;
        let mut output = String::new();
        let mut offset = 0;
        for (&(i, j), site) in rows {
            output.push_str(input.get(offset..i).context("overlapping transmute calls")?);
            let raw = input.get(i..j).context("invalid callback source")?;
            let start = output.len();
            let mut next = site.clone();
            if site.bound {
                output.push_str(raw);
            } else {
                output.push_str(&rewrite(raw)?);
                inventory.push(json!({"file":file.strip_prefix(src)?,"byte":i,"before":site,"after":site.declared}));
                next.bound = true;
                next.pointer.clone_from(&site.declared);
            }
            expected.entry(file.clone()).or_default().insert((start, output.len()), next);
            offset = j;
        }
        output.push_str(&input[offset..]);
        if output != input {
            fs::write(file, output)?;
        }
    }
    Ok((expected, inventory))
}
// The level-one MIR dump for the resolver omits storage markers.
// A Copy temporary holds just the reified pointer. Require one use,
// the immediately following bit cast. Rust may switch copy to move.
fn normalize(mir: &str, sites: &[&Site], bound: bool) -> Result<String> {
    let mut rows = mir.split_inclusive('\n').map(str::to_string).collect::<Vec<_>>();
    for site in sites {
        let head = format!("fn {}(", site.owner);
        let start = rows
            .iter()
            .position(|l| l.starts_with(&head))
            .with_context(|| format!("missing callback owner {}", site.owner))?;
        let end =
            start + rows[start..].iter().position(|l| l.trim_end() == "}").context("unterminated callback owner")?;
        let body = &mut rows[start..end];
        let right = |ty: &str| format!(" = {} as {ty} (PointerCoercion(ReifyFnPointer(Safe), AsCast));", site.callback);
        let pointer = if bound { &site.declared } else { &site.pointer };
        let suffix = right(pointer);
        let (at, temp) = body
            .iter()
            .enumerate()
            .find_map(|(i, l)| Some((i, l.trim().strip_suffix(&suffix)?.to_owned())))
            .with_context(|| format!("missing callback reification in {} for {}", site.owner, pointer))?;
        ensure!(local(&temp), "expected callback temporary");
        let uses = body
            .iter()
            .enumerate()
            .filter_map(|(i, line)| {
                line.split(|c: char| c != '_' && !c.is_alphanumeric()).any(|name| name == temp).then_some(i)
            })
            .collect::<Vec<_>>();
        let [decl, reify, convert] = uses.as_slice() else {
            bail!("unexpected uses of callback temporary in {}", site.owner)
        };
        ensure!(
            *reify == at && *convert == at + 1 && body[*decl].trim() == format!("let mut {temp}: {pointer};"),
            "invalid callback temporary"
        );
        let (out, rhs) = body[*convert].trim().split_once(" = ").context("missing erased callback conversion")?;
        let cast = format!("{temp} as {} (Transmute);", site.destination);
        ensure!(
            local(out) && out != temp && rhs.strip_prefix("copy ").or_else(|| rhs.strip_prefix("move ")) == Some(&cast),
            "callback must be erased immediately"
        );
        body[*convert] = format!("        {out} = move {cast}\n");
        body[*decl] = format!("    let mut {temp}: {};\n", site.declared);
        body[at] = format!("        [checked] {temp}{}\n", right(&site.declared));
    }
    Ok(rows.concat())
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let sites = collect(src, facts)?;
    ensure!(
        sites == collect(src, &r.discover_mode(id, p, src, !p.test)?)?,
        "callback casts differ between configurations"
    );
    let before = [r.statement_mir(id, p, src, false, false)?, r.statement_mir(id, p, src, true, false)?];
    let forward = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let (expected, inventory) = edit(src, &sites)?;
    let old = sites.values().flat_map(|rows| rows.values()).filter(|s| !s.bound).collect::<Vec<_>>();
    ensure!(!old.is_empty(), "no implicit callback lifetime");
    let mut after = vec![];
    let mut labels = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let found = collect(src, &r.discover_mode(id, p, src, test)?)?;
        ensure!(found == expected, "callback type or destination changed");
        let current = r.statement_mir(id, p, src, test, false)?;
        labels.push(crate::mir_labels::compare(
            &normalize(&before[test as usize], &old, false)?,
            &normalize(&current, &old, true)?,
        )?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &forward[0], Some(&forward[1]), &after)?;
    Ok(json!({"rule":"C callback object lifetimes","classification":"experimental","sites":inventory,
        "checked":["library","test"],"allocation_labels":labels,"tracked_references":tracked,
        "limit":"The original unsafe caller must pass a live, correctly typed boxed closure through the void pointer."}))
}
