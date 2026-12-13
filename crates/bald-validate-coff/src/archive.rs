//! Ordered direct COFF objects and indexed, lazily searched libraries.
//! Infer which members are needed before opening an image or its PDB.
use anyhow::{Context, Result, ensure};
use object::read::coff::{CoffFile, ImageSymbol};
use object::{LittleEndian as LE, pe};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;

#[derive(Eq, PartialEq)]
pub struct Source {
    ordinal: usize,
    pub path: String,
    pub member: Option<String>,
}

pub struct Objects {
    pub bytes: Vec<Vec<u8>>,
    pub sources: Vec<Source>,
    pub skipped: usize,
}

struct Symbols {
    defines: Vec<String>,
    needs: Vec<String>,
}

fn symbols(data: &[u8], weak: bool) -> Result<Symbols> {
    let file: CoffFile = CoffFile::parse(data)?;
    let h = file.coff_header();
    ensure!(
        h.machine.get(LE) == pe::IMAGE_FILE_MACHINE_AMD64 && h.size_of_optional_header.get(LE) == 0,
        "expected regular AMD64 COFF member"
    );
    let table = file.coff_symbol_table();
    let mut defines = Vec::new();
    let mut needs = Vec::new();
    for (index, s) in table.iter() {
        if s.storage_class() == pe::IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            ensure!(weak, "weak archive reference");
            defines.push(bald_validate_coff_policy::weak(&file, index)?.0.to_owned());
            continue;
        }
        if s.storage_class() != pe::IMAGE_SYM_CLASS_EXTERNAL {
            continue;
        }
        let key = str::from_utf8(s.name(table.strings())?)?.to_owned();
        let n = s.section_number();
        ensure!(!key.is_empty() && n <= i32::from(h.number_of_sections.get(LE)), "bad archive symbol");
        if n > 0 {
            defines.push(key);
        } else {
            ensure!(n == 0 && s.value() == 0, "common or absolute archive symbol");
            needs.push(key);
        }
    }
    Ok(Symbols { defines, needs })
}

struct Candidate {
    source: Source,
    data: Vec<u8>,
    symbols: Symbols,
}

// A FIFO preserves COFF demand order, including references from a later
// member back to an earlier library. A candidate can enter the result once.
pub fn select(direct: Vec<String>, libraries: &[String], roots: &[&str], defaults: bool) -> Result<Objects> {
    ensure!(!direct.is_empty(), "missing direct objects");
    let mut result = Objects { bytes: Vec::new(), sources: Vec::new(), skipped: 0 };
    let mut defined = BTreeSet::new();
    let mut queue = VecDeque::new();
    for path in direct {
        let bytes = fs::read(&path).with_context(|| format!("reading {path}"))?;
        if !libraries.is_empty() {
            let info = symbols(&bytes, false)?;
            defined.extend(info.defines);
            queue.extend(info.needs);
        }
        result.bytes.push(bytes);
        result.sources.push(Source { ordinal: result.sources.len(), path, member: None });
    }
    let mut candidates = Vec::new();
    let mut providers = BTreeMap::new();
    for path in libraries {
        let raw = fs::read(path).with_context(|| format!("reading {path}"))?;
        let archive = Archive::parse(&raw).with_context(|| format!("static library {path}"))?;
        let mut expected = BTreeMap::new();
        for (index, (name, data)) in archive.members.iter().enumerate() {
            let info = symbols(data, defaults).with_context(|| format!("{path}({name})"))?;
            for key in &info.defines {
                expected.entry(key.clone()).or_insert(index);
                providers.entry(key.clone()).or_insert(candidates.len());
            }
            let source = Source { ordinal: index, path: path.clone(), member: Some((*name).to_owned()) };
            candidates.push(Some(Candidate { source, data: data.to_vec(), symbols: info }));
        }
        archive.indexes(expected).with_context(|| format!("checking indexes in {path}"))?;
    }
    // The driver infers the entry point only after resolving the
    // original objects' demands. Explicit entry symbols are early roots.
    let mut entries = roots.iter().map(|s| s.to_string());
    if !defaults {
        queue.extend(&mut entries);
    }
    while let Some(key) = queue.pop_front().or_else(|| entries.next()) {
        if defined.contains(&key) {
            continue;
        }
        let Some(&index) = providers.get(&key) else { continue };
        let item = candidates[index].take().context("duplicate extraction")?;
        defined.extend(item.symbols.defines);
        queue.extend(item.symbols.needs);
        result.sources.push(item.source);
        result.bytes.push(item.data);
    }
    result.skipped = candidates.iter().flatten().count();
    Ok(result)
}

pub(crate) fn take<'a>(bytes: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (field, rest) = bytes.split_at_checked(n).context("truncated archive")?;
    *bytes = rest;
    Ok(field)
}

pub(crate) fn le(bytes: &mut &[u8]) -> Result<usize> {
    Ok(u32::from_le_bytes(take(bytes, 4)?.try_into()?) as usize)
}

fn be(bytes: &mut &[u8]) -> Result<usize> {
    Ok(u32::from_be_bytes(take(bytes, 4)?.try_into()?) as usize)
}

pub(crate) fn string<'a>(bytes: &mut &'a [u8]) -> Result<&'a str> {
    let n = bytes.iter().position(|&v| v == 0).context("unterminated archive name")?;
    Ok(str::from_utf8(&take(bytes, n + 1)?[..n])?)
}

pub(crate) struct Archive<'a> {
    first: &'a [u8],
    second: Option<&'a [u8]>,
    offsets: Vec<usize>,
    pub members: Vec<(&'a str, &'a [u8])>,
}

fn member<'a>(bytes: &mut &'a [u8]) -> Result<(&'a str, &'a [u8])> {
    let h = take(bytes, 60)?;
    ensure!(&h[58..] == b"`\n", "invalid archive header");
    let name = str::from_utf8(&h[..16])?.trim_end();
    let size = str::from_utf8(&h[48..58])?.trim_end().parse::<usize>()?;
    let data = take(bytes, size)?;
    take(bytes, size % 2)?;
    Ok((name, data))
}

impl<'a> Archive<'a> {
    pub fn parse(raw: &'a [u8]) -> Result<Self> {
        let mut rest = raw;
        ensure!(take(&mut rest, 8)? == b"!<arch>\n", "expected indexed archive");
        let (head, first) = member(&mut rest)?;
        ensure!(head == "/", "missing first linker member");
        let second = if rest.starts_with(b"/ ") { Some(member(&mut rest)?.1) } else { None };
        let names = if rest.starts_with(b"// ") { member(&mut rest)?.1 } else { &[][..] };
        let mut offsets = Vec::new();
        let mut members = Vec::new();
        while !rest.is_empty() {
            offsets.push(raw.len() - rest.len());
            let (label, data) = member(&mut rest)?;
            let name = if let Some(n) = label.strip_prefix('/') {
                let i = n.parse::<usize>()?;
                ensure!(i == 0 || matches!(names.get(i - 1), Some(0 | b'\n')), "long name must start at a boundary");
                let pool = names.get(i..).context("long name offset")?;
                let end = pool.iter().position(|&b| matches!(b, 0 | b'\n')).context("unterminated long name")?;
                str::from_utf8(&pool[..end])?.trim_end_matches('/')
            } else {
                label.strip_suffix('/').context("archive member label")?
            };
            ensure!(!name.is_empty(), "empty member name");
            members.push((name, data));
        }
        Ok(Self { first, second, offsets, members })
    }

    pub fn indexes(&self, expected: BTreeMap<String, usize>) -> Result<()> {
        let mut first = self.first;
        let offsets = &self.offsets;
        ensure!(be(&mut first)? == expected.len(), "first linker member count");
        let mut pointers = take(&mut first, expected.len() * 4)?;
        let mut seen = BTreeSet::new();
        for _ in 0..expected.len() {
            let name = string(&mut first)?;
            let index = *expected.get(name).context("unknown symbol in first linker member")?;
            ensure!(seen.insert(name) && be(&mut pointers)? == offsets[index], "first linker member binding {name}");
        }
        ensure!(
            first.is_empty() || (self.first.len().is_multiple_of(2) && first == [0]),
            "extra first linker member bytes"
        );
        let Some(mut second) = self.second else { return Ok(()) };
        ensure!(le(&mut second)? == offsets.len(), "second linker member count");
        for &offset in offsets {
            ensure!(le(&mut second)? == offset, "second linker member offset");
        }
        ensure!(le(&mut second)? == expected.len(), "second linker symbol count");
        let mut indices = take(&mut second, expected.len() * 2)?;
        for (name, index) in expected {
            let i = u16::from_le_bytes(take(&mut indices, 2)?.try_into()?);
            ensure!(usize::from(i) == index + 1 && string(&mut second)? == name, "second linker member binding {name}");
        }
        ensure!(
            second.is_empty() || (self.second.is_some_and(|b| b.len().is_multiple_of(2)) && second == [0]),
            "extra linker member bytes"
        );
        Ok(())
    }
}

/// Replay a previous direct object against the *same* ordered libraries.
/// A patch can keep inert members of that exact earlier selection. Validate
/// the current live graph independently before accepting any such extras.
pub fn retained(cold: &Objects, old: (&str, &str), libraries: &[String], roots: &[&str]) -> Result<Objects> {
    let mut paths = cold.sources.iter().take_while(|s| s.member.is_none()).map(|s| s.path.clone()).collect::<Vec<_>>();
    let [idx] = paths.iter().enumerate().filter_map(|(i, p)| (p == old.0).then_some(i)).collect::<Vec<_>>()[..] else {
        anyhow::bail!("expected exactly one replaced object")
    };
    paths[idx] = old.1.to_owned();
    let mut warm = select(paths, libraries, roots, false)?;
    let previous = crate::Inputs::parse(&warm.bytes)?;
    ensure!(roots.iter().all(|key| previous.definitions.contains_key(key)), "invalid previous roots");
    let previous_imports = previous.imports().into_iter().map(str::to_owned).collect::<BTreeSet<_>>();
    warm.bytes[idx].clone_from(&cold.bytes[idx]);
    warm.sources[idx].path.clone_from(&cold.sources[idx].path);
    ensure!(warm.bytes.len() > cold.bytes.len(), "no prior member to retain");
    for (i, src) in cold.sources.iter().enumerate() {
        ensure!(
            warm.sources.iter().zip(&warm.bytes).any(|(other, bytes)| src == other && *bytes == cold.bytes[i]),
            "previous selection omits a live object"
        );
    }
    let live = crate::Inputs::parse(&cold.bytes)?;
    let expanded = crate::Inputs::parse(&warm.bytes)?;
    // Directives, CRT initializers and weak externals are already outside
    // Inputs' profile. A retained member must add no TLS or DLL imports.
    ensure!(
        !expanded.definitions.contains_key("_tls_used") && expanded.parts.iter().all(|p| p.kind() != ".tls"),
        "TLS in retained layout"
    );
    ensure!(
        live.imports() == expanded.imports() && previous_imports.iter().map(String::as_str).eq(live.imports()),
        "retention changed imports"
    );
    for key in roots {
        ensure!(live.definitions.contains_key(key), "missing live root {key}");
    }
    for (key, &(a, offset)) in &live.definitions {
        let &(b, other) = expanded.definitions.get(key).context("missing live symbol")?;
        ensure!(offset == other, "changed symbol offset");
        if cold.sources[a.0] == warm.sources[b.0] && a.1 == b.1 {
            continue;
        }
        // Identical read-only string COMDATs may have a different first
        // owner. A changed code, pointer or writable definition may not.
        let x = live.parts.iter().find(|p| p.id == a).context("live section")?;
        let y = expanded.parts.iter().find(|p| p.id == b).context("retained section")?;
        ensure!(
            x.comdat
                && y.comdat
                && x.name == ".rdata"
                && y.name == x.name
                && x.fields.is_empty()
                && y.fields.is_empty()
                && x.data == y.data
                && x.alignment == y.alignment,
            "retained definition replaced {key}"
        );
    }
    Ok(warm)
}

#[cfg(test)]
mod tests {
    use super::Archive;
    use std::collections::BTreeMap;

    fn append(raw: &mut Vec<u8>, label: &str, data: &[u8]) {
        raw.extend(format!("{label:<16}{:32}{:<10}`\n", "", data.len()).as_bytes());
        raw.extend(data);
        if data.len() % 2 == 1 {
            raw.push(b'\n');
        }
    }

    fn fixture(label: &str) -> Vec<u8> {
        let mut raw = b"!<arch>\n".to_vec();
        append(&mut raw, "/", b"\0\0\0\x01\0\0\0\0key\0");
        let second = raw.len() + 60;
        append(&mut raw, "/", b"\x01\0\0\0\0\0\0\0\x01\0\0\0\x01\0key\0");
        append(&mut raw, "//", b"some-long-member-name.obj\0");
        let offset = raw.len() as u32;
        raw[72..76].copy_from_slice(&offset.to_be_bytes());
        raw[second + 4..second + 8].copy_from_slice(&offset.to_le_bytes());
        append(&mut raw, label, b"abc");
        raw
    }

    #[test]
    fn indexes_point_at_member_headers() {
        let mut bytes = fixture("/0");
        let archive = Archive::parse(&bytes).unwrap();
        assert_eq!(archive.members, [("some-long-member-name.obj", b"abc".as_slice())]);
        let expected = BTreeMap::from([("key".to_owned(), 0)]);
        archive.indexes(expected.clone()).unwrap();
        bytes[75] += 1;
        assert!(Archive::parse(&bytes).unwrap().indexes(expected).is_err());
        assert!(Archive::parse(&fixture("/1")).is_err());
    }

    #[test]
    fn incomplete_archive_is_not_a_selection() {
        let bytes = fixture("/0");
        for end in 0..bytes.len() {
            if let Ok(archive) = Archive::parse(&bytes[..end]) {
                assert!(archive.members.is_empty());
                assert!(archive.indexes(BTreeMap::new()).is_err());
            }
        }
    }
}
