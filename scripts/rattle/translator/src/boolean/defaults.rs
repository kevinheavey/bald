//! Move a resolved unsigned default to each impl that actually inherits it.
//! Keep explicit overrides and avoid emitting any runtime branch.
use super::*;
use syn::{Expr, ImplItem, Item, Lit, TraitItem, spanned::Spanned};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Choice {
    member: String,
    flag: String,
    width: String,
    yes: String,
    no: String,
}

fn trait_item(items: &[Item], pos: usize) -> Result<(&syn::ItemTrait, &syn::TraitItemConst)> {
    for item in items.iter().filter(|x| x.span().byte_range().contains(&pos)) {
        match item {
            Item::Mod(m) if let Some((_, children)) = &m.content => return trait_item(children, pos),
            Item::Trait(t) if t.generics.params.is_empty() => {
                for member in &t.items {
                    if let TraitItem::Const(c) = member
                        && c.ident.span().byte_range().start == pos
                    {
                        return Ok((t, c));
                    }
                }
            }
            _ => {}
        }
    }
    bail!("expected a direct constant on a nongeneric trait")
}

fn arm<'a>(source: &'a str, block: &syn::Block) -> Result<&'a str> {
    let [syn::Stmt::Expr(Expr::Path(p), None)] = block.stmts.as_slice() else { bail!("unsupported integer arm") };
    ensure!(
        p.qself.is_none() && p.attrs.is_empty() && p.path.segments.iter().all(|s| s.arguments.is_none()),
        "expected an ordinary integer constant"
    );
    Ok(&source[p.span().byte_range()])
}

pub(super) fn declarations(src: &Path, facts: &str, rules: &mut Registry, edits: &mut Edits) -> Result<()> {
    let mut assertions = BTreeMap::<(PathBuf, usize), String>::new();
    for row in facts.lines().filter_map(|r| r.strip_prefix("boolean_default\t")) {
        let parts = row.split('\t').collect::<Vec<_>>();
        let [site, tr, member, flag, width, yes, no] = parts.as_slice() else { bail!("invalid conditional default") };
        let (file, pos) = at(src, site)?;
        let source = fs::read_to_string(&file)?;
        let ast = syn::parse_file(&source)?;
        let (decl, c) = trait_item(&ast.items, pos)?;
        let Some((eq, Expr::If(test))) = &c.default else { bail!("expected a direct conditional default") };
        ensure!(
            c.ident == *member
                && provider::docs(&decl.attrs)
                && provider::docs(&c.attrs)
                && test.attrs.is_empty()
                && matches!(*width, "u8" | "u16" | "u32" | "u64" | "u128" | "usize")
                && matches!(test.cond.as_ref(), Expr::Path(p) if p.qself.is_none() && p.attrs.is_empty()
                && p.path.segments.len()==2 && p.path.segments[0].ident=="Self" && p.path.segments[1].ident==*flag),
            "expected an unsigned constant controlled by a flag of Self"
        );
        let kind = rules.entry((*tr).into()).or_insert_with(|| Rule::Defaults(Vec::new()));
        let Rule::Defaults(choices) = kind else { bail!("conditional default overlaps a split boolean owner") };
        ensure!(!choices.iter().any(|c| c.member == *member), "ambiguous inherited constant {tr}::{member}");
        let number = |s: &str| -> Result<String> { Ok(s.parse::<u128>()?.to_string()) };
        let Some((_, otherwise)) = &test.else_branch else { bail!("missing false arm") };
        let Expr::Block(otherwise) = otherwise.as_ref() else { bail!("expected two constant arms") };
        let end = decl.brace_token.span.close().byte_range().end;
        // Keep the original private constants live and ask both compilers
        // to check the recorded values where their names originally resolve.
        let check = assertions.entry((file.clone(), end)).or_default();
        for (block, value) in [(&test.then_branch, yes), (&otherwise.block, no)] {
            let path = arm(&source, block)?;
            check.push_str(&format!("\nconst _: () = ::core::assert!({path} == {}{width});", number(value)?));
        }
        choices.push(Choice {
            member: (*member).into(),
            flag: (*flag).into(),
            width: (*width).into(),
            yes: number(yes)?,
            no: number(no)?,
        });
        choices.sort_by(|a, b| a.member.cmp(&b.member));
        edits.add(
            src,
            &file,
            eq.span.byte_range().start..test.span().byte_range().end,
            String::new(),
            "move conditional default",
        )?;
    }
    for ((file, end), checks) in assertions {
        edits.add(src, &file, end..end, checks, "check both conditional values")?;
    }
    Ok(())
}

pub(super) fn explicit(src: &Path, file: &Path, pos: usize, choices: &[Choice], edits: &mut Edits) -> Result<()> {
    let ast = syn::parse_file(&fs::read_to_string(file)?)?;
    let (instance, _) = provider::items(&ast, pos)?;
    let mut body = String::new();
    let lookup = |name: &str| {
        instance.items.iter().find_map(|item| match item {
            ImplItem::Const(c) if c.ident == name && provider::docs(&c.attrs) => Some(c),
            _ => None,
        })
    };
    for choice in choices {
        if lookup(&choice.member).is_some() {
            continue;
        }
        let flag = lookup(&choice.flag).with_context(|| format!("missing direct flag {}", choice.flag))?;
        let Expr::Lit(lit) = &flag.expr else { bail!("nonliteral conditional flag {}", choice.flag) };
        let Lit::Bool(value) = &lit.lit else { bail!("nonboolean conditional flag") };
        ensure!(lit.attrs.is_empty(), "attributed conditional flag");
        let value = if value.value { &choice.yes } else { &choice.no };
        body.push_str(&format!(
            "\n    const {}: ::core::primitive::{} = {}{};\n",
            choice.member, choice.width, value, choice.width
        ));
    }
    if !body.is_empty() {
        let end = instance.brace_token.span.close().byte_range().start;
        edits.add(src, file, end..end, body, "inherited conditional constant")?;
    }
    Ok(())
}
