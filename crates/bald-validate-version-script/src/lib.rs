//! Named GNU nodes with at most one previously declared parent.
//! Local rules accept exact names, zlib's `_*` and one `*` fallback.
#![forbid(unsafe_code)]
use bald_validate_dispatch as dispatch;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{ReadError, dynamic};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub struct Script<'a> {
    nodes: Vec<&'a [u8]>,
    indices: BTreeMap<&'a [u8], u16>,
    global: BTreeMap<&'a [u8], BTreeSet<u16>>,
    parents: Vec<Option<&'a [u8]>>,
    local: BTreeSet<&'a [u8]>,
    local_underscore: bool,
    local_rest: bool,
}

struct Tokens<'a>(&'a [u8]);

impl<'a> Tokens<'a> {
    fn next(&mut self) -> Option<&'a [u8]> {
        self.0 = self.0.trim_ascii_start();
        let first = *self.0.first()?;
        let n = if b"{}:;".contains(&first) {
            1
        } else {
            self.0.iter().take_while(|&&b| !b.is_ascii_whitespace() && !b"{}:;".contains(&b)).count()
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
            if script.indices.contains_key(node) || script.nodes.len() >= 0x7ffe {
                return Err(Unsupported("duplicate or excessive version node".into()));
            }
            script.nodes.push(node);
            let version = script.nodes.len() as u16 + 1;
            script.indices.insert(node, version);
            tokens.require(b"{")?;
            let explicit = tokens.eat(b"global");
            let implicit = !explicit && !tokens.at_global_end();
            if explicit {
                tokens.require(b":")?;
                if tokens.at_global_end() {
                    return Err(Unsupported("empty global version clause".into()));
                }
            }
            while !tokens.at_global_end() {
                let name = tokens.next().ok_or_else(|| Unsupported("truncated version script".into()))?;
                identifier(name)?;
                if script.local.contains(name) || !script.global.entry(name).or_default().insert(version) {
                    return Err(Unsupported("duplicate exact script name".into()));
                }
                tokens.require(b";")?;
            }
            if tokens.eat(b"local") {
                if implicit {
                    return Err(Unsupported("mixed implicit global and local scopes".into()));
                }
                tokens.require(b":")?;
                loop {
                    let name = tokens.next().ok_or_else(|| Unsupported("truncated local clause".into()))?;
                    match name {
                        b"*" if !script.local_rest => script.local_rest = true,
                        b"_*" if !script.local_underscore => script.local_underscore = true,
                        _ => {
                            identifier(name)?;
                            if script.global.contains_key(name) || !script.local.insert(name) {
                                return Err(Unsupported("ambiguous local version rule".into()));
                            }
                        }
                    }
                    tokens.require(b";")?;
                    if tokens.at_global_end() {
                        break;
                    }
                }
            }
            tokens.require(b"}")?;
            let parent = if tokens.eat(b";") {
                None
            } else {
                let name = tokens.next().ok_or_else(|| Unsupported("missing version parent".into()))?;
                if name == node || !script.indices.contains_key(name) {
                    return Err(Unsupported("expected a previously declared version parent".into()));
                }
                tokens.require(b";")?;
                Some(name)
            };
            script.parents.push(parent);
        }
        if script.nodes.is_empty() {
            return Err(Unsupported("empty version script".into()));
        }
        Ok(script)
    }

    /// LLD accepts parent syntax but publishes only the node's own auxiliary name.
    /// The parent references still have to name earlier nodes in the script.
    pub fn for_output(source: Option<&'a [u8]>, version_symbols: bool) -> Result<Self, ReadError> {
        let mut script = Self::parse(source)?;
        if !version_symbols {
            script.parents.fill(None);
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
                Some(versions) if versions.len() == 1 => Some((name, *versions.first().unwrap())),
                Some(_) => return Err(Unsupported("multiple versions for one plain script name".into())),
                None if self.local_rest
                    || self.local.contains(name)
                    || self.local_underscore && name.starts_with(b"_") =>
                {
                    None
                }
                None => Some((name, elf::VER_NDX_GLOBAL)),
            });
        };
        let base = &name[..index];
        let suffix = &name[index + 1..];
        let (version, flags) = match suffix.strip_prefix(b"@") {
            Some(default) => (default, 0),
            None => (suffix, elf::VERSYM_HIDDEN),
        };
        let &node = self.indices.get(version).ok_or("undefined .symver version")?;
        // GNU maps can repeat a public name in several nodes (liblzma).
        // Only explicit .symver aliases disambiguate those declarations.
        if base.is_empty()
            || self.global.get(base).is_some_and(|nodes| !nodes.contains(&node))
            || self.local.contains(base)
            || self.local_underscore && base.starts_with(b"_")
        {
            return Err(Unsupported("ambiguous .symver assignment".into()));
        }
        Ok(Some((base, node | flags)))
    }
}

impl Script<'_> {
    /// Check the loader view against the captured script. Return only names
    /// backed by the verified output string table.
    pub fn verify_nodes<'a>(&self, view: &mut dynamic::Tables<'a>, soname: &[u8]) -> Result<Vec<&'a [u8]>, ReadError> {
        dispatch::versions::verify_nodes(view, soname, &self.nodes, &self.parents)
    }
}
