//! Dependencies and explicit constraints in implicit ELF scripts.
use crate::placement::{Constraint, constraint};

pub enum Directive<'a> {
    List { group: bool, items: Vec<(&'a str, bool)> },
    Include(&'a str),
    Search(&'a str),
    Constraint(Constraint),
    Extern(&'a str),
}

pub(super) fn tokens(mut text: &str, layout: bool) -> Result<Vec<&str>, String> {
    let separators = if layout { "();,{}:=" } else { "();," };
    let mut words = Vec::new();
    loop {
        text = text.trim_ascii_start();
        if text.is_empty() {
            return Ok(words);
        }
        if let Some(comment) = text.strip_prefix("/*") {
            text = comment.split_once("*/").ok_or("unterminated script comment")?.1;
        } else if text.starts_with('#') {
            text = text.split_once('\n').map_or("", |(_, rest)| rest);
        } else if let Some(rest) = text.strip_prefix('"') {
            let end = rest.find('"').ok_or("unterminated quoted script name")? + 2;
            words.push(&text[..end]);
            text = &text[end..];
            if text.starts_with(|c: char| !c.is_ascii_whitespace() && !"();,".contains(c)) {
                return Err("expected separator after quoted script name".into());
            }
        } else if text.starts_with(|c: char| separators.contains(c)) {
            words.push(&text[..1]);
            text = &text[1..];
        } else {
            let end = text.find(|c: char| c.is_ascii_whitespace() || separators.contains(c)).unwrap_or(text.len());
            let word = &text[..end];
            if !word.bytes().all(|b| b.is_ascii_alphanumeric() || b"./_:+-$=".contains(&b) || layout && b == b'*') {
                return Err(format!("script token {word:?}"));
            }
            words.push(word);
            text = &text[end..];
        }
    }
}

fn path(token: Option<&str>) -> Result<&str, String> {
    let word = token.ok_or("expected a script path")?;
    let word = word.strip_prefix('"').and_then(|rest| rest.strip_suffix('"')).unwrap_or(word);
    if matches!(word, "" | "(" | ")" | ";" | ",") || word.contains('\\') || word.chars().any(char::is_control) {
        return Err(format!("invalid script path {word:?}"));
    }
    Ok(word)
}

pub fn parse(text: &str) -> Result<Vec<Directive<'_>>, String> {
    let words = tokens(text, false)?;
    let mut tokens = words.into_iter().peekable();
    let mut directives = Vec::new();
    let mut format = false;
    while let Some(op) = tokens.next() {
        if op == "ASSERT" || tokens.peek() == Some(&"=") {
            directives.push(Directive::Constraint(constraint(op, &mut tokens)?));
            continue;
        }
        if op == "INCLUDE" {
            let name = path(tokens.next())?;
            if name.contains(['$', '=']) {
                return Err("ambiguous INCLUDE path marker".into());
            }
            directives.push(Directive::Include(name));
            tokens.next_if_eq(&";");
            continue;
        }
        if tokens.next() != Some("(") {
            return Err(format!("expected '(' after script directive {op}"));
        }
        match op {
            "EXTERN" => {
                let name = tokens.next().ok_or("missing EXTERN name")?;
                if tokens.next() != Some(")") {
                    return Err("expected single EXTERN symbol".into());
                }
                directives.push(Directive::Extern(name));
                tokens.next_if_eq(&";");
                continue;
            }
            "OUTPUT_FORMAT" if directives.is_empty() && !format => {
                if tokens.next() != Some("elf64-x86-64") || tokens.next() != Some(")") {
                    return Err("expected x86-64 script output format".into());
                }
                format = true;
            }
            "SEARCH_DIR" => {
                let dir = path(tokens.next())?;
                if tokens.next() != Some(")") || dir.contains(['$', '=']) {
                    return Err("invalid or rooted script search directory".into());
                }
                directives.push(Directive::Search(dir));
            }
            "INPUT" | "GROUP" => {
                let mut items = Vec::new();
                let mut needed = false;
                loop {
                    match tokens.next() {
                        Some(")") if needed => needed = false,
                        Some(")") if !items.is_empty() => break,
                        Some("AS_NEEDED") if !needed && tokens.next() == Some("(") && tokens.peek() != Some(&")") => {
                            needed = true;
                        }
                        Some("AS_NEEDED" | ")" | "(" | ";") | None => {
                            return Err(format!("invalid {op} list"));
                        }
                        Some(word) => {
                            let name = path(Some(word))?;
                            if word.starts_with('"') && name.starts_with('-') {
                                return Err("quoted script option".into());
                            }
                            items.push((name, needed));
                        }
                    }
                }
                directives.push(Directive::List { group: op == "GROUP", items });
            }
            _ => return Err(format!("script directive {op}")),
        }
        tokens.next_if_eq(&";");
    }
    if directives.is_empty() {
        return Err("script contains no dependencies".into());
    }
    Ok(directives)
}

pub fn is_script(bytes: &[u8]) -> bool {
    if bytes.starts_with(b"BC\xc0\xde")
        || bytes.starts_with(b"\x7fELF")
        || bytes.starts_with(b"!<arch>\n")
        || bytes.starts_with(b"!<thin>\n")
    {
        return false;
    }
    let text = bytes.trim_ascii_start();
    text.iter().any(|c| matches!(c, b'(' | b'{' | b'='))
        || [b"/*".as_slice(), b"#", b"INPUT", b"GROUP", b"OUTPUT_FORMAT", b"INCLUDE"]
            .iter()
            .any(|prefix| text.starts_with(prefix))
}
