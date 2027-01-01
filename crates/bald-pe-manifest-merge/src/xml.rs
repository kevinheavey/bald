//! A strict reader for the small XML subset application manifests use:
//! elements, attributes, character data, comments and the XML declaration.
//! Anything else (DTDs, CDATA, processing instructions, prefixed attributes,
//! mixed content, undeclared prefixes) is refused with `None`, and the
//! caller merges with the SDK tool instead.

use bald_failure::Failure;

/// An element with its namespace resolved; whitespace-only text and
/// comments are dropped, as `mt.exe` drops them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Element {
    pub namespace: String,
    pub name: String,
    pub attributes: Vec<(String, String)>,
    pub children: Vec<Element>,
    /// Character data, for an element without element children.
    pub text: Option<String>,
}

/// Prefixes in scope: (prefix, URI), innermost last; "" is the default.
type Scope = Vec<(String, String)>;

struct Reader<'a> {
    text: &'a str,
    at: usize,
    /// Open elements, bounded as libxml2 bounds them, so a deeply nested
    /// manifest is refused instead of overflowing the stack.
    depth: usize,
}

const MAX_DEPTH: usize = 256;

/// The root element of `bytes`, a UTF-8 document with or without a BOM.
pub fn parse(bytes: &[u8]) -> Option<Element> {
    let text = std::str::from_utf8(bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(bytes)).ok()?;
    let mut reader = Reader { text, at: 0, depth: 0 };
    if reader.rest().starts_with("<?xml") {
        let end = reader.rest().find("?>")?;
        let declaration = &reader.rest()[..end];
        // Only UTF-8 documents are read here.
        if let Some(at) = declaration.find("encoding") {
            let value = declaration[at + "encoding".len()..].trim_start().strip_prefix('=')?.trim_start();
            // XML quotes with either ASCII mark, so the value starts a byte on.
            let quote = value.chars().next().filter(|&quote| quote == '"' || quote == '\'')?;
            let value = value[1..].split(quote).next()?;
            if !value.eq_ignore_ascii_case("utf-8") {
                return None;
            }
        }
        reader.at += end + 2;
    }
    reader.misc().ok()?;
    let mut scope = Scope::new();
    let root = reader.element(&mut scope)?;
    reader.misc().ok()?;
    reader.rest().is_empty().then_some(root)
}

impl<'a> Reader<'a> {
    fn rest(&self) -> &str {
        &self.text[self.at..]
    }

    /// Step over `token`, which must come next.
    fn expect(&mut self, token: &str) -> Result<(), Failure> {
        self.rest().starts_with(token).then(|| self.at += token.len()).ok_or(Failure::Malformed)
    }

    fn skip_whitespace(&mut self) {
        let rest = self.rest();
        self.at += rest.len() - rest.trim_start_matches([' ', '\t', '\r', '\n']).len();
    }

    /// Whitespace and comments around the root.
    fn misc(&mut self) -> Result<(), Failure> {
        loop {
            self.skip_whitespace();
            if self.rest().starts_with("<!--") {
                self.comment()?;
            } else {
                return Ok(());
            }
        }
    }

    fn comment(&mut self) -> Result<(), Failure> {
        let end = self.rest()[4..].find("-->").ok_or(Failure::Malformed)?;
        self.at += 4 + end + 3;
        Ok(())
    }

    fn name(&mut self) -> Option<&'a str> {
        let rest = &self.text[self.at..];
        let length = rest.find(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | ':' | '.' | '-')))?;
        let name = &rest[..length];
        if name.is_empty() || name.starts_with(|c: char| c.is_ascii_digit() || c == '-' || c == '.') {
            return None;
        }
        self.at += length;
        Some(name)
    }

    fn element(&mut self, scope: &mut Scope) -> Option<Element> {
        self.expect("<").ok()?;
        let qualified = self.name()?.to_owned();
        let mut raw = Vec::new();
        let empty = loop {
            let before = self.at;
            self.skip_whitespace();
            if self.expect("/>").is_ok() {
                break true;
            }
            if self.expect(">").is_ok() {
                break false;
            }
            // Attributes are separated from the name and each other.
            if self.at == before {
                return None;
            }
            let name = self.name()?.to_owned();
            self.skip_whitespace();
            self.expect("=").ok()?;
            self.skip_whitespace();
            let quote = self.rest().chars().next().filter(|&c| c == '"' || c == '\'')?;
            let end = self.rest()[1..].find(quote)?;
            let value = decode(&self.rest()[1..1 + end], true)?;
            self.at += end + 2;
            if raw.iter().any(|(existing, _): &(String, String)| *existing == name) {
                return None;
            }
            raw.push((name, value));
        };
        let depth = scope.len();
        let mut attributes = Vec::new();
        for (name, value) in raw {
            if name == "xmlns" {
                scope.push((String::new(), value));
            } else if let Some(prefix) = name.strip_prefix("xmlns:") {
                scope.push((prefix.to_owned(), value));
            } else if name.contains(':') {
                return None;
            } else {
                attributes.push((name, value));
            }
        }
        let (prefix, name) = qualified.split_once(':').unwrap_or(("", &qualified));
        let namespace = match scope.iter().rev().find(|(declared, _)| declared == prefix) {
            Some((_, uri)) => uri.clone(),
            None if prefix.is_empty() => String::new(),
            None => return None,
        };
        let mut element = Element { namespace, name: name.to_owned(), attributes, children: Vec::new(), text: None };
        if !empty {
            let mut text = String::new();
            loop {
                let rest = self.rest();
                if rest.starts_with("<!--") {
                    self.comment().ok()?;
                } else if rest.starts_with("</") {
                    self.expect("</").ok()?;
                    if self.name()? != qualified {
                        return None;
                    }
                    self.skip_whitespace();
                    self.expect(">").ok()?;
                    break;
                } else if rest.starts_with("<!") || rest.starts_with("<?") {
                    return None;
                } else if rest.starts_with('<') {
                    if self.depth == MAX_DEPTH {
                        return None;
                    }
                    self.depth += 1;
                    element.children.push(self.element(scope)?);
                    self.depth -= 1;
                } else {
                    let end = rest.find('<')?;
                    text.push_str(&decode(&rest[..end], false)?);
                    self.at += end;
                }
            }
            if !text.trim_matches([' ', '\t', '\r', '\n']).is_empty() {
                if !element.children.is_empty() {
                    return None;
                }
                element.text = Some(text);
            }
        }
        scope.truncate(depth);
        Some(element)
    }
}

/// Character and entity references replaced; a raw `<` (or, in an
/// attribute, `&` alone) is not well-formed.
fn decode(raw: &str, attribute: bool) -> Option<String> {
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    while let Some(at) = rest.find(['&', '<']) {
        out.push_str(&rest[..at]);
        if rest[at..].starts_with('<') {
            return None;
        }
        let end = rest[at..].find(';')?;
        let entity = &rest[at + 1..at + end];
        out.push(match entity {
            "amp" => '&',
            "lt" => '<',
            "gt" => '>',
            "quot" => '"',
            "apos" => '\'',
            _ => {
                let code = match entity.strip_prefix("#x") {
                    Some(hex) => u32::from_str_radix(hex, 16).ok()?,
                    None => entity.strip_prefix('#')?.parse().ok()?,
                };
                char::from_u32(code)?
            }
        });
        rest = &rest[at + end + 1..];
    }
    out.push_str(rest);
    // Attribute values normalize whitespace characters to spaces.
    Some(if attribute { out.replace(['\t', '\r', '\n'], " ") } else { out })
}
