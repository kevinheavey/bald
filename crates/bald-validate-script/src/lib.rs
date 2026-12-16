//! Independent ELF linker-script parsing and contribution checks.
#![forbid(unsafe_code)]

pub fn tokens(mut text: &str, layout: bool) -> Result<Vec<&str>, String> {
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
            if !word
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"./_:+-$=".contains(&b) || layout && b"*?[]!^".contains(&b))
            {
                return Err(format!("script token {word:?}"));
            }
            words.push(word);
            text = &text[end..];
        }
    }
}

mod parser;
mod pattern;

use bald_validate_elf::{Elf, ReadError, ReadError::Unsupported, Section};
use bald_validate_placement::{Location, Locations, ordinary::code_alignment_padding};
use pattern::Pattern;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

type Id = (usize, usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Start {
    Address(u64),
    Align(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Order {
    Name,
    Alignment,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Group {
    file: Option<Pattern>,
    patterns: Vec<Pattern>,
    order: Vec<Order>,
    keep: bool,
}

impl Group {
    fn matches(&self, file: &[u8], name: &[u8]) -> bool {
        self.file.as_ref().is_none_or(|p| p.matches(file)) && self.patterns.iter().any(|p| p.matches(name))
    }

    fn compare(&self, left: &Section<'_>, right: &Section<'_>) -> Ordering {
        self.order
            .iter()
            .map(|key| match key {
                Order::Name => left.name.cmp(right.name),
                Order::Alignment => right.align.cmp(&left.align),
            })
            .find(|&o| o != Ordering::Equal)
            .unwrap_or(Ordering::Equal)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Output {
    name: Vec<u8>,
    at: Option<Start>,
    groups: Vec<Group>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Layout {
    outputs: Vec<Output>,
    entry: bool,
}

struct Bucket<'a> {
    name: &'a [u8],
    at: Option<Start>,
    members: Vec<Id>,
}

fn class(s: &Section<'_>, lld: bool) -> Result<u8, ReadError> {
    match (s.kind, s.flags & !0x200) {
        (1, 6) => Ok(u8::from(lld)),
        (1, 2) => Ok(u8::from(!lld)),
        (1, 3) => Ok(2),
        (8, 3) => Ok(3),
        _ => Err(Unsupported(format!("nonordinary scripted input {:?}", String::from_utf8_lossy(s.name)))),
    }
}

fn align(value: u64, alignment: u64) -> Result<u64, ReadError> {
    value.checked_next_multiple_of(alignment.max(1)).ok_or_else(|| "script alignment overflow".into())
}

impl Layout {
    pub fn is_empty(&self) -> bool {
        self.outputs.is_empty()
    }

    pub fn has_entry(&self) -> bool {
        self.entry
    }

    pub fn named_files(&self) -> bool {
        self.outputs.iter().any(|o| o.groups.iter().any(|g| g.file.is_some()))
    }

    pub fn roots(&self, objects: &[Elf<'_>], names: &[&[u8]]) -> Vec<Id> {
        let mut keep = Vec::new();
        for (file, obj) in objects.iter().enumerate() {
            for (idx, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0) {
                if self.outputs.iter().flat_map(|o| &o.groups).any(|g| g.keep && g.matches(names[file], s.name)) {
                    keep.push((file, idx));
                }
            }
        }
        keep
    }

    /// A selector is an ordered union. Patterns in the same parentheses
    /// select in input order. Separate selectors claim still-unassigned
    /// contributions, optionally sorting just that group.
    pub fn locate(
        &self,
        objects: &[Elf<'_>],
        names: &[&[u8]],
        dead: &BTreeSet<Id>,
        image: &Elf<'_>,
        lld: bool,
    ) -> Result<Locations, ReadError> {
        let section = |(file, i): Id| &objects[file].sections[i];
        let mut inputs = Vec::new();
        for (file, obj) in objects.iter().enumerate() {
            for (idx, s) in obj.sections.iter().enumerate() {
                if s.flags & 2 != 0 && s.size != 0 && !dead.contains(&(file, idx)) {
                    class(s, lld)?;
                    inputs.push((file, idx));
                }
            }
        }
        let mut buckets = Vec::new();
        let mut pending = None;
        for rule in &self.outputs {
            let mut members = Vec::new();
            for group in &rule.groups {
                let start = members.len();
                inputs.retain(|&id| {
                    if group.matches(names[id.0], section(id).name) {
                        members.push(id);
                        false
                    } else {
                        true
                    }
                });
                if !group.order.is_empty() {
                    members[start..].sort_by(|&a, &b| group.compare(section(a), section(b)));
                }
            }
            if let Some(at) = rule.at {
                pending = Some(at);
            }
            if !members.is_empty() || inputs.iter().any(|&id| section(id).name == rule.name) {
                buckets.push(Bucket { name: &rule.name, at: pending.take(), members });
            }
        }
        let mut orphans = Vec::<Bucket<'_>>::new();
        let mut indices = BTreeMap::new();
        for id in inputs {
            let name = section(id).name;
            if let Some(dest) = buckets.iter_mut().find(|b| b.name == name) {
                dest.members.push(id);
            } else {
                let index = *indices.entry(name).or_insert_with(|| {
                    orphans.push(Bucket { name, at: None, members: Vec::new() });
                    orphans.len() - 1
                });
                orphans[index].members.push(id);
            }
        }
        buckets.retain(|b| !b.members.is_empty());
        // GNU inserts after the conventional output of that class. LLD
        // prefers the last output with matching attributes. Preserve the
        // order of first occurrence among other orphans in that class.
        let mut last = BTreeMap::new();
        for orphan in orphans {
            let rank = class(section(orphan.members[0]), lld)?;
            let base = match (rank, lld) {
                (0, false) | (1, true) => b".text".as_slice(),
                (2, _) => b".data",
                (3, _) => b".bss",
                _ => b".rodata",
            };
            let mut same_class = None;
            let mut lower_class = None;
            for (i, bucket) in buckets.iter().enumerate() {
                let other = class(section(bucket.members[0]), lld)?;
                if other == rank {
                    same_class = Some(i + 1);
                } else if other < rank {
                    lower_class = Some(i + 1);
                }
                if last.get(&rank) == Some(&bucket.name) || !lld && bucket.name == base && !last.contains_key(&rank) {
                    break;
                }
            }
            let index = same_class.or(lower_class).unwrap_or(0);
            let mut orphan = orphan;
            if index == 0 {
                orphan.at = buckets.first_mut().and_then(|b| b.at.take()).or(pending.take());
            }
            last.insert(rank, orphan.name);
            buckets.insert(index, orphan);
        }

        let mut outputs = image.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0 && s.size != 0);
        let mut cursor = 0;
        let mut locations = Locations::new();
        for bucket in buckets {
            let (output, dest) = outputs.next().ok_or("missing scripted output")?;
            let first = section(bucket.members[0]);
            let alignment = bucket.members.iter().map(|&id| section(id).align.max(1)).max().unwrap();
            cursor = match bucket.at {
                Some(Start::Address(base)) if base < cursor => {
                    return Err(Unsupported("backward script address".into()));
                }
                Some(Start::Address(base)) => base,
                Some(Start::Align(a)) => align(cursor, a)?,
                None => cursor,
            };
            cursor = align(cursor, alignment)?;
            if dest.name != bucket.name
                || dest.addr != cursor
                || dest.kind != first.kind
                || dest.flags != first.flags & !0x200
                || dest.align != alignment
                || dest.entsize != 0
                || dest.link != 0
                || dest.info != 0
            {
                return Err(format!(
                    "wrong script order, address or metadata for {}",
                    String::from_utf8_lossy(bucket.name)
                )
                .into());
            }
            for id in bucket.members {
                let s = section(id);
                if class(s, lld)? != class(first, lld)? {
                    return Err(Unsupported("script combines incompatible section permissions or types".into()));
                }
                let address = align(cursor, s.align)?;
                if dest.kind != 8 {
                    let from = (cursor - dest.addr) as usize;
                    let to = (address - dest.addr) as usize;
                    let gap = dest.data.get(from..to).ok_or("missing script alignment padding")?;
                    if !(if dest.flags & 4 != 0 { code_alignment_padding(gap) } else { gap.iter().all(|&b| b == 0) }) {
                        return Err("wrong script alignment padding".into());
                    }
                }
                locations.insert(id, Location { output, address });
                cursor = address.checked_add(s.size).ok_or("script extent overflow")?;
            }
            if cursor - dest.addr != dest.size {
                return Err("wrong scripted output size".into());
            }
        }
        if outputs.next().is_some() {
            return Err("unexplained scripted output".into());
        }
        Ok(locations)
    }
}
