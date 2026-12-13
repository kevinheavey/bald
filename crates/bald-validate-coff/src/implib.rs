//! Narrow Microsoft import library profile. Check both archive indexes
//! against actual member offsets and the requested named code imports.
use anyhow::{Context, Result, ensure};
use object::read::coff::{CoffFile, ImageSymbol};
use object::{LittleEndian as LE, Object, ObjectSection, pe};
use std::collections::{BTreeMap, BTreeSet};

fn take<'a>(bytes: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (field, rest) = bytes.split_at_checked(n).context("truncated import library")?;
    *bytes = rest;
    Ok(field)
}

fn le(bytes: &mut &[u8]) -> Result<usize> {
    Ok(u32::from_le_bytes(take(bytes, 4)?.try_into()?) as usize)
}

fn be(bytes: &mut &[u8]) -> Result<usize> {
    Ok(u32::from_be_bytes(take(bytes, 4)?.try_into()?) as usize)
}

fn member<'a>(bytes: &mut &'a [u8], name: &str) -> Result<&'a [u8]> {
    let h = take(bytes, 60)?;
    ensure!(str::from_utf8(&h[..16])?.trim_end() == name && &h[58..] == b"`\n", "expected archive member {name}");
    let size = str::from_utf8(&h[48..58])?.trim_end().parse::<usize>()?;
    let data = take(bytes, size)?;
    take(bytes, size % 2)?;
    Ok(data)
}

fn string<'a>(bytes: &mut &'a [u8]) -> Result<&'a str> {
    let n = bytes.iter().position(|&v| v == 0).context("unterminated archive name")?;
    Ok(str::from_utf8(&take(bytes, n + 1)?[..n])?)
}

fn descriptor(bytes: &[u8], symbol: &str, dll: Option<&str>) -> Result<()> {
    let file: CoffFile = CoffFile::parse(bytes)?;
    ensure!(file.coff_header().machine.get(LE) == pe::IMAGE_FILE_MACHINE_AMD64, "import descriptor machine");
    let table = file.coff_symbol_table();
    let mut defs =
        table.iter().filter(|(_, s)| s.section_number() > 0 && s.storage_class() == pe::IMAGE_SYM_CLASS_EXTERNAL);
    let (_, s) = defs.next().context("missing descriptor definition")?;
    ensure!(s.name(table.strings())? == symbol.as_bytes() && defs.next().is_none(), "descriptor definition {symbol}");
    if let Some(name) = dll {
        let section = file.section_by_name(".idata$6").context("missing descriptor DLL name")?;
        ensure!(section.data()? == format!("{name}\0").as_bytes(), "descriptor DLL name");
    }
    Ok(())
}

pub fn check(raw: &[u8], dll: &str, names: &BTreeSet<String>) -> Result<()> {
    let mut rest = raw;
    ensure!(take(&mut rest, 8)? == b"!<arch>\n", "expected import archive");
    let mut first = member(&mut rest, "/")?;
    let mut second = member(&mut rest, "/")?;
    let stem = dll.strip_suffix(".dll").context("expected .dll provider")?;
    let label = format!("{dll}/");
    let mut offsets = Vec::new();
    let mut expected = BTreeMap::new();
    for (i, key) in [
        format!("__IMPORT_DESCRIPTOR_{stem}"),
        "__NULL_IMPORT_DESCRIPTOR".into(),
        format!("\x7f{stem}_NULL_THUNK_DATA"),
    ]
    .into_iter()
    .enumerate()
    {
        offsets.push(raw.len() - rest.len());
        descriptor(member(&mut rest, &label)?, &key, (i == 0).then_some(dll))?;
        expected.insert(key, i);
    }
    for _ in names {
        let index = offsets.len();
        offsets.push(raw.len() - rest.len());
        let mut data = member(&mut rest, &label)?;
        let header = take(&mut data, 20)?;
        ensure!(
            header[..8] == [0, 0, 255, 255, 0, 0, 0x64, 0x86] && header[16..] == [0, 0, 4, 0],
            "expected AMD64 named code import with zero hint"
        );
        ensure!(le(&mut &header[12..])? == data.len(), "short import extent");
        let name = string(&mut data)?;
        ensure!(
            names.contains(name) && string(&mut data)? == dll && data.is_empty(),
            "unexpected import library binding {name}"
        );
        for symbol in [name.to_owned(), format!("__imp_{name}")] {
            ensure!(expected.insert(symbol, index).is_none(), "duplicate import library symbol");
        }
    }
    ensure!(rest.is_empty(), "extra import library members");
    ensure!(be(&mut first)? == expected.len(), "first linker member count");
    let mut pointers = take(&mut first, expected.len() * 4)?;
    let mut seen = BTreeSet::new();
    for _ in 0..expected.len() {
        let name = string(&mut first)?;
        let index = *expected.get(name).context("unknown symbol in first linker member")?;
        ensure!(seen.insert(name) && be(&mut pointers)? == offsets[index], "first linker member binding {name}");
    }
    ensure!(le(&mut second)? == offsets.len(), "second linker member count");
    for offset in offsets {
        ensure!(le(&mut second)? == offset, "second linker member offset");
    }
    ensure!(le(&mut second)? == expected.len(), "second linker symbol count");
    let mut indices = take(&mut second, expected.len() * 2)?;
    for (name, index) in expected {
        let i = u16::from_le_bytes(take(&mut indices, 2)?.try_into()?);
        ensure!(usize::from(i) == index + 1 && string(&mut second)? == name, "second linker member binding {name}");
    }
    ensure!(first.is_empty() && second.is_empty(), "extra linker member bytes");
    Ok(())
}
