use crate::{Group, Layout, Order, Output, Start, pattern::Pattern, tokens};
use std::iter::Peekable;

type Words<'a> = Peekable<std::vec::IntoIter<&'a str>>;

fn expect(words: &mut Words<'_>, token: &str) -> Result<(), String> {
    if words.next() != Some(token) {
        return Err(format!("expected {token:?} in layout script"));
    }
    Ok(())
}

fn number(words: &mut Words<'_>) -> Result<u64, String> {
    let value = words.next().ok_or("missing address")?;
    match value.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => value.parse(),
    }
    .map_err(|_| format!("invalid address {value:?}"))
}

fn start(words: &mut Words<'_>) -> Result<Start, String> {
    if words.next_if_eq(&"ALIGN").is_none() {
        return Ok(Start::Address(number(words)?));
    }
    expect(words, "(")?;
    let alignment = number(words)?;
    if !alignment.is_power_of_two() {
        return Err("invalid script alignment".into());
    }
    expect(words, ")")?;
    Ok(Start::Align(alignment))
}

fn group(words: &mut Words<'_>) -> Result<Group, String> {
    let keep = words.next_if_eq(&"KEEP").is_some();
    if keep {
        expect(words, "(")?;
    }
    let file = words.next().ok_or("missing input selector")?;
    if file.contains('/') {
        return Err("expected object basename selector".into());
    }
    let file = (file != "*").then(|| Pattern::parse(file)).transpose()?;
    expect(words, "(")?;
    let mut order = Vec::new();
    loop {
        let key = match words.peek().copied() {
            Some("SORT" | "SORT_BY_NAME") => Order::Name,
            Some("SORT_BY_ALIGNMENT") => Order::Alignment,
            _ => break,
        };
        if order.contains(&key) {
            return Err("duplicate sort key".into());
        }
        order.push(key);
        words.next();
        expect(words, "(")?;
    }
    let mut patterns = Vec::new();
    while words.next_if_eq(&")").is_none() {
        patterns.push(Pattern::parse(words.next().ok_or("missing section selector")?)?);
    }
    if patterns.is_empty() || !order.is_empty() && patterns.len() != 1 {
        return Err("expected section patterns or one sorted pattern".into());
    }
    for _ in &order {
        expect(words, ")")?;
    }
    if keep {
        expect(words, ")")?;
    }
    Ok(Group { file, keep, order, patterns })
}

impl Layout {
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut words = tokens(text, true)?.into_iter().peekable();
        let entry = words.next_if_eq(&"ENTRY").is_some();
        if entry {
            for token in ["(", "_start", ")"] {
                expect(&mut words, token)?;
            }
            words.next_if_eq(&";");
        }
        expect(&mut words, "SECTIONS")?;
        expect(&mut words, "{")?;
        let mut outputs = Vec::<Output>::new();
        while words.next_if_eq(&"}").is_none() {
            let mut at = None;
            if words.next_if_eq(&".").is_some() {
                expect(&mut words, "=")?;
                at = Some(start(&mut words)?);
                expect(&mut words, ";")?;
            }
            let name = words.next().ok_or("missing output name")?;
            if !name.starts_with('.')
                || name.len() < 2
                || name.contains(['*', '[', '?', ']'])
                || outputs.iter().any(|o| o.name == name.as_bytes())
            {
                return Err(format!("unsupported or repeated output {name}"));
            }
            if at.is_none() && words.peek() != Some(&":") {
                at = Some(start(&mut words)?);
            }
            expect(&mut words, ":")?;
            expect(&mut words, "{")?;
            let mut groups = Vec::new();
            while words.next_if_eq(&"}").is_none() {
                groups.push(group(&mut words)?);
                words.next_if_eq(&";");
            }
            words.next_if_eq(&";");
            if groups.is_empty() {
                return Err("empty output rule".into());
            }
            outputs.push(Output { name: name.as_bytes().to_vec(), at, groups });
        }
        if outputs.is_empty() || words.next().is_some() {
            return Err("missing or trailing script rules".into());
        }
        Ok(Layout { outputs, entry })
    }
}
