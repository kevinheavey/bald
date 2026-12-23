//! Check that a PDB describes a PE file and attributes each part of it to the
//! right input. See README.md.
mod image;
mod msf;

use anyhow::{Context, Result, bail, ensure};
use image::Image;
use msf::{Streams, word};
use std::collections::BTreeMap;
use std::fs;

/// A section of an input object.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Part {
    address: Option<usize>,
    size: usize,
    crc: usize,
}

/// The parts of each object by its name: `path`, or `path(member)` in a library.
fn places(text: &str) -> Result<BTreeMap<&str, Vec<Part>>> {
    let mut all: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for line in text.lines() {
        let mut fields = line.splitn(5, '\t');
        let mut next = || fields.next().context("short line in the list of places");
        let address = next()?;
        let part = Part {
            address: if address == "-" { None } else { Some(address.parse()?) },
            size: next()?.parse()?,
            crc: next()?.parse()?,
        };
        next()?;
        all.entry(next()?).or_default().push(part);
    }
    Ok(all)
}

// Windows canonicalization can add the verbatim prefix, while CodeView
// generally stores drive paths. Never open a path obtained from the image.
fn path_matches(record: &[u8], supplied: &str) -> Result<bool> {
    let expected = fs::canonicalize(supplied).with_context(|| format!("cannot find {supplied}"))?;
    #[cfg(windows)]
    {
        fn normalized(s: &str) -> String {
            s.strip_prefix(r"\\?\").unwrap_or(s).replace('/', "\\").to_ascii_lowercase()
        }
        Ok(normalized(str::from_utf8(record)?) == normalized(expected.to_str().context("non-Unicode path")?))
    }
    #[cfg(not(windows))]
    Ok(record == expected.as_os_str().as_encoded_bytes())
}

fn name<'a>(data: &'a [u8], offset: &mut usize) -> Result<&'a [u8]> {
    let s = data.get(*offset..).context("module name")?;
    let len = s.iter().position(|&b| b == 0).context("unterminated module name")?;
    *offset += len + 1;
    Ok(&s[..len])
}

/// For each module, the parts of its object. The linker's own modules have none.
fn modules(data: &[u8], mut objects: BTreeMap<&str, Vec<Part>>, retained: bool) -> Result<Vec<Option<Vec<Part>>>> {
    let mut offset = 0;
    let mut all = Vec::new();
    while offset < data.len() {
        offset += 64;
        let module = name(data, &mut offset)?;
        let file = name(data, &mut offset)?;
        offset = offset.next_multiple_of(4);
        let mut found = None;
        for object in objects.keys() {
            let (path, member) = match object.strip_suffix(')').and_then(|o| o.rsplit_once('(')) {
                Some((path, member)) => (path, member.as_bytes()),
                None => (*object, file),
            };
            if module == member && path_matches(file, path)? {
                found = Some(*object);
                break;
            }
        }
        all.push(found.and_then(|object| objects.remove(object)));
        // LLD's own module is `* Linker *`, and Bald's for a patch is `<incremental>`.
        let own = module.starts_with(b"* ")
            || module.starts_with(b"Import:")
            || module.ends_with(b"<incremental>")
            || module.to_ascii_lowercase().ends_with(b".dll");
        ensure!(found.is_some() || own || retained, "PDB module {} is not an input", String::from_utf8_lossy(module));
    }
    ensure!(offset == data.len(), "PDB module extent");
    if let Some(object) = objects.keys().next() {
        bail!("no PDB module for {object}");
    }
    Ok(all)
}

fn substream<'a>(dbi: &'a [u8], offset: &mut usize, field: usize) -> Result<&'a [u8]> {
    let start = *offset;
    *offset += word::<4>(dbi, field)?;
    dbi.get(start..*offset).context("DBI substream bounds")
}

fn contributions(records: &[u8], image: &Image<'_>, modules: &[Option<Vec<Part>>]) -> Result<usize> {
    // By address: the size, the checksum and whether an input owns it.
    let mut found = BTreeMap::new();
    let mut end = 0;
    for r in records.as_chunks::<28>().0 {
        let section = word::<2>(r, 0)?.checked_sub(1).and_then(|i| image.sections.get(i)).context("DBI segment")?;
        let (offset, size, crc) = (word::<4>(r, 4)?, word::<4>(r, 8)?, word::<4>(r, 20)?);
        let owner = modules.get(word::<2>(r, 16)?).context("DBI contribution module")?;
        ensure!(offset + size <= section.size, "DBI contribution range");
        if size == 0 {
            continue;
        }
        let address = section.start + offset;
        ensure!(address >= end, "overlapping DBI contributions");
        end = address + size;
        if let Some(parts) = owner {
            let same = |p: &&Part| p.size == size && p.crc == crc;
            let here = parts.iter().filter(|p| p.address == Some(address)).collect::<Vec<_>>();
            // Nothing says where a part is that the program does not use.
            let fits = if here.is_empty() {
                parts.iter().any(|p| p.address.is_none() && same(&p))
            } else {
                here.iter().any(same)
            };
            ensure!(fits, "PDB contribution owner, range or CRC at {address:#x}");
        }
        found.insert(address, (size, crc, owner.is_some()));
    }
    let mut count = 0;
    for part in modules.iter().flatten().flatten() {
        let Some(address) = part.address else { continue };
        let covered = found.range(..=address).next_back().is_some_and(|(&start, &(size, crc, input))| {
            // Equal parts can share a place. The linker owns pools of strings, and gives them no checksum.
            if input {
                (start, size, crc) == (address, part.size, part.crc)
            } else {
                crc == 0 && address + part.size <= start + size
            }
        });
        ensure!(covered, "missing PDB contribution at {address:#x}");
        count += 1;
    }
    Ok(count)
}

fn check(image: &str, pdb: &str, list: &str, retained: bool) -> Result<(usize, usize)> {
    let raw = fs::read(image)?;
    let image = Image::parse(&raw)?;
    ensure!(path_matches(image.path, pdb)?, "CodeView PDB path");
    let data = fs::read(pdb)?;
    let streams = Streams::parse(&data)?;
    let info = streams.get(1)?;
    let age = image.age;
    ensure!(age > 0 && age == word::<4>(&info, 8)? && info.get(12..28) == Some(image.guid), "PDB GUID or age");
    let dbi = streams.get(3)?;
    ensure!(
        word::<4>(&dbi, 0)? == 0xffffffff
            && word::<4>(&dbi, 4)? == 19990903
            && word::<2>(&dbi, 58)? == image.machine
            && word::<4>(&dbi, 8)? == age,
        "DBI header or age"
    );
    let text = fs::read_to_string(list)?;
    let mut at = 64;
    let modules = modules(substream(&dbi, &mut at, 24)?, places(&text)?, retained)?;
    let sc = substream(&dbi, &mut at, 28)?;
    ensure!(word::<4>(sc, 0)? == 0xf12eba2d && (sc.len() - 4).is_multiple_of(28), "DBI contribution records");
    let count = contributions(&sc[4..], &image, &modules)?;
    let map = substream(&dbi, &mut at, 32)?;
    let n = image.sections.len() + 1;
    ensure!(map.len() == 4 + 20 * n && word::<2>(map, 0)? == n && word::<2>(map, 2)? == n, "DBI section count");
    for (i, item) in map[4..].as_chunks::<20>().0.iter().enumerate() {
        let size = image.sections.get(i).map_or(u32::MAX as usize, |s| s.size);
        ensure!(
            word::<2>(item, 6)? == i + 1 && word::<4>(item, 12)? == 0 && word::<4>(item, 16)? == size,
            "DBI section map"
        );
    }
    for field in [36, 40, 52] {
        substream(&dbi, &mut at, field)?;
    }
    let debug = substream(&dbi, &mut at, 48)?;
    ensure!(at == dbi.len() && streams.get(word::<2>(debug, 10)?)? == image.headers, "PDB section headers");
    Ok((modules.len(), count))
}

fn main() -> Result<()> {
    let mut args: Vec<_> = std::env::args().skip(1).collect();
    let retained = args.first().is_some_and(|a| a == "--retained");
    args.drain(..usize::from(retained));
    let [image, pdb, list] = args.as_slice() else { bail!("usage: bald-validate-pdb [--retained] IMAGE PDB PLACES") };
    let (modules, parts) = check(image, pdb, list, retained)?;
    println!("{pdb}: {modules} modules and {parts} sections agree with {image}");
    Ok(())
}
