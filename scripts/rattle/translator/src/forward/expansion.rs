//! Materialize only the invocation of a local one-arm macro that passed
//! str as its sole type. Keep all other specializations in the original
//! macro. Rustc must confirm the complete expanded programs are identical.
use super::*;
use proc_macro2::{Group, TokenStream, TokenTree as Token};

fn tokens(s: &str) -> Result<TokenStream> {
    s.parse().map_err(|_| anyhow::anyhow!("invalid expanded token stream"))
}

fn substitute(body: TokenStream, name: &str) -> Result<TokenStream> {
    let mut out = TokenStream::new();
    let mut it = body.into_iter();
    while let Some(t) = it.next() {
        match t {
            Token::Punct(d) if d.as_char() == '$' => match it.next() {
                Some(Token::Ident(i)) if i == name => out.extend(tokens("str")?),
                Some(Token::Group(_)) if matches!(it.next(), Some(Token::Punct(p)) if p.as_char()=='*') => (),
                _ => bail!("unsupported repetition in text macro"),
            },
            Token::Group(g) => out.extend([Token::Group(Group::new(g.delimiter(), substitute(g.stream(), name)?))]),
            _ => out.extend([t]),
        }
    }
    Ok(out)
}

fn specialize(mac: &syn::ItemMacro, call: &syn::Macro) -> Result<String> {
    let input = call.tokens.clone().into_iter().collect::<Vec<_>>();
    ensure!(
        matches!(input.as_slice(),[Token::Ident(i),..] if i=="str")
            && (input.len() == 1 || matches!(input.as_slice(),[_,Token::Punct(p)] if p.as_char()==',')),
        "expected one str input"
    );
    let mut rule = mac.mac.tokens.clone().into_iter().collect::<Vec<_>>();
    if matches!(rule.last(), Some(Token::Punct(p)) if p.as_char()==';') {
        rule.pop();
    }
    let [Token::Group(pattern), Token::Punct(eq), Token::Punct(gt), Token::Group(rhs)] = rule.as_slice() else {
        bail!("expected one rule in text macro")
    };
    ensure!(eq.as_char() == '=' && gt.as_char() == '>', "expected macro arrow");
    let p = pattern.stream().into_iter().collect::<Vec<_>>();
    let [Token::Punct(d), Token::Ident(var), Token::Punct(colon), Token::Ident(ty), ..] = p.as_slice() else {
        bail!("expected a type parameter in macro")
    };
    ensure!(d.as_char() == '$' && colon.as_char() == ':' && ty == "ty", "expected a type parameter in macro");
    Ok(substitute(rhs.stream(), &var.to_string())?.to_string())
}

#[derive(Default)]
struct Macros<'a> {
    defs: BTreeMap<String, Vec<&'a syn::ItemMacro>>,
    calls: BTreeMap<usize, (&'a syn::Macro, Range<usize>)>,
}
impl<'a> Visit<'a> for Macros<'a> {
    fn visit_item_macro(&mut self, x: &'a syn::ItemMacro) {
        if x.mac.path.is_ident("macro_rules") {
            if let Some(name) = &x.ident {
                self.defs.entry(name.to_string()).or_default().push(x);
            }
        } else {
            let mut range = x.mac.span().byte_range();
            if let Some(end) = x.semi_token {
                range.end = end.span().byte_range().end;
            }
            self.calls.insert(range.start, (&x.mac, range));
        }
    }
    fn visit_macro(&mut self, x: &'a syn::Macro) {
        let range = x.span().byte_range();
        self.calls.insert(range.start, (x, range));
    }
}

pub(super) fn expose(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<usize> {
    let mut todo = BTreeMap::<PathBuf, BTreeSet<usize>>::new();
    for at in facts.lines().filter_map(|l| l.strip_prefix("forward_text\texpanded\t")) {
        let (file, offset) = site(src, at)?;
        todo.entry(file).or_default().insert(offset);
    }
    if todo.is_empty() {
        return Ok(0);
    }
    let expanded = || -> Result<_> {
        let read = |test| -> Result<_> { Ok(tokens(&r.expansion(id, p, src, test, false)?)?.to_string()) };
        Ok((read(false)?, facts.contains("\n--tests--\n").then(|| read(true)).transpose()?))
    };
    let before = expanded()?;
    let mut count = 0;
    for (path, sites) in todo {
        let mut s = fs::read_to_string(&path)?;
        let f = syn::parse_file(&s)?;
        let mut m = Macros::default();
        m.visit_file(&f);
        for at in sites.into_iter().rev() {
            let (call, range) = m.calls.get(&at).context("no local call at text expansion")?;
            let name = call.path.get_ident().context("non-local text macro")?.to_string();
            let [def] = m.defs.get(&name).context("no local text macro")?.as_slice() else {
                bail!("ambiguous text macro")
            };
            s.replace_range(range.clone(), &specialize(def, call)?);
            count += 1;
        }
        fs::write(path, s)?;
    }
    ensure!(before == expanded()?, "specializing mutable text changed macro expansion");
    Ok(count)
}
