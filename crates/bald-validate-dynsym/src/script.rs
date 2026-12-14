//! Exact-name version nodes, with optional final `local: *;`.
//! No inheritance, anonymous nodes, C++ patterns or glob matching.
use bald_validate_elf::ReadError;
use bald_validate_elf::ReadError::Unsupported;
use object::elf;
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Script<'a> {
    pub(crate) nodes: Vec<&'a [u8]>,
    indices: BTreeMap<&'a [u8], u16>,
    global: BTreeMap<&'a [u8], u16>,
    local_rest: bool,
}

struct Tokens<'a>(&'a [u8]);

impl<'a> Tokens<'a> {
    fn next(&mut self) -> Option<&'a [u8]> {
        self.0 = self.0.trim_ascii_start();
        let first = *self.0.first()?;
        let n = if b"{}:;*".contains(&first) {
            1
        } else {
            self.0.iter().take_while(|&&b| !b.is_ascii_whitespace() && !b"{}:;*".contains(&b)).count()
        };
        let (token, rest) = self.0.split_at(n);
        self.0 = rest;
        Some(token)
    }

    fn eat(&mut self, token: &[u8]) -> bool {
        let saved = self.0;
        if self.next() == Some(token) {
            return true;
        }
        self.0 = saved;
        false
    }

    fn at_global_end(&self) -> bool {
        let mut tokens = Tokens(self.0);
        tokens.eat(b"}") || tokens.eat(b"local") && tokens.eat(b":")
    }

    fn require(&mut self, token: &[u8]) -> Result<(), ReadError> {
        if self.eat(token) { Ok(()) } else { Err(Unsupported("version script syntax".into())) }
    }
}

fn identifier(name: &[u8]) -> Result<(), ReadError> {
    if name.is_empty() || !name.iter().all(|b| b.is_ascii_alphanumeric() || b"_.$".contains(b)) {
        return Err(Unsupported("version script identifier".into()));
    }
    Ok(())
}

impl<'a> Script<'a> {
    pub fn parse(source: Option<&'a [u8]>) -> Result<Self, ReadError> {
        let mut script = Self::default();
        let Some(source) = source else { return Ok(script) };
        let mut tokens = Tokens(source);
        while let Some(node) = tokens.next() {
            identifier(node)?;
            if script.local_rest || script.indices.contains_key(node) || script.nodes.len() >= 0x7ffe {
                return Err(Unsupported("duplicate or misplaced version node".into()));
            }
            script.nodes.push(node);
            let version = script.nodes.len() as u16 + 1;
            script.indices.insert(node, version);
            tokens.require(b"{")?;
            if tokens.eat(b"global") {
                tokens.require(b":")?;
                if tokens.at_global_end() {
                    return Err(Unsupported("empty global version clause".into()));
                }
                while !tokens.at_global_end() {
                    let name = tokens.next().ok_or_else(|| Unsupported("truncated version script".into()))?;
                    identifier(name)?;
                    if script.global.insert(name, version).is_some() {
                        return Err(Unsupported("multiple versions for one exact script name".into()));
                    }
                    tokens.require(b";")?;
                }
            }
            if tokens.eat(b"local") {
                tokens.require(b":")?;
                tokens.require(b"*")?;
                tokens.require(b";")?;
                script.local_rest = true;
            }
            tokens.require(b"}")?;
            tokens.require(b";")?;
        }
        if script.nodes.is_empty() {
            return Err(Unsupported("empty version script".into()));
        }
        Ok(script)
    }

    pub fn nodes(&self) -> &[&'a [u8]] {
        &self.nodes
    }

    pub fn localizes_rest(&self) -> bool {
        self.local_rest
    }

    pub fn assign<'b>(&self, name: &'b [u8]) -> Result<Option<(&'b [u8], u16)>, ReadError> {
        let Some(index) = name.iter().position(|&b| b == b'@') else {
            return Ok(match self.global.get(name) {
                Some(&version) => Some((name, version)),
                None if self.local_rest => None,
                None => Some((name, elf::VER_NDX_GLOBAL)),
            });
        };
        let base = &name[..index];
        let suffix = &name[index + 1..];
        let (version, flags) = match suffix.strip_prefix(b"@") {
            Some(default) => (default, 0),
            None => (suffix, elf::VERSYM_HIDDEN),
        };
        if base.is_empty() || self.global.contains_key(base) {
            return Err(Unsupported("ambiguous .symver assignment".into()));
        }
        let &node = self.indices.get(version).ok_or("undefined .symver version")?;
        Ok(Some((base, node | flags)))
    }
}
