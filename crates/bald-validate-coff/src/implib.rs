//! Narrow Microsoft import library profile. Check supplied archive indexes
//! against actual member offsets and the requested named code imports.
use anyhow::{Context, Result, ensure};
use object::read::coff::{CoffFile, ImageSymbol};
use object::{LittleEndian as LE, Object, ObjectSection, pe};
use std::collections::BTreeMap;

use crate::archive::{Archive, le, string, take};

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

/// Check every short member, including unused entries. Return archive
/// order, which can differ from the sorted import address table.
pub fn bindings(raw: &[u8], dll: &str) -> Result<Vec<String>> {
    let archive = Archive::parse(raw)?;
    let stem = dll.strip_suffix(".dll").context("expected .dll provider")?;
    let mut expected = BTreeMap::new();
    let mut symbols = Vec::new();
    ensure!(archive.members.len() > 3, "empty import library");
    for (index, &(label, mut data)) in archive.members.iter().enumerate() {
        ensure!(label == dll, "expected archive member {dll}");
        if index < 3 {
            let key = match index {
                0 => format!("__IMPORT_DESCRIPTOR_{stem}"),
                1 => "__NULL_IMPORT_DESCRIPTOR".into(),
                _ => format!("\x7f{stem}_NULL_THUNK_DATA"),
            };
            descriptor(data, &key, (index == 0).then_some(dll))?;
            expected.insert(key, index);
            continue;
        }
        let header = take(&mut data, 20)?;
        ensure!(
            header[..8] == [0, 0, 255, 255, 0, 0, 0x64, 0x86] && header[16..] == [0, 0, 4, 0],
            "expected AMD64 named code import with zero hint"
        );
        ensure!(le(&mut &header[12..])? == data.len(), "short import extent");
        let name = string(&mut data)?;
        ensure!(
            !name.is_empty() && string(&mut data)? == dll && data.is_empty(),
            "unexpected import library binding {name}"
        );
        for symbol in [name.to_owned(), format!("__imp_{name}")] {
            ensure!(expected.insert(symbol, index).is_none(), "duplicate import library symbol");
        }
        symbols.push(name.to_owned());
    }
    archive.indexes(expected)?;
    Ok(symbols)
}
