//! Reconcile the loader's dynamic array with the section and table views.
//! A one-auxiliary-entry version definition describes one parentless node.
use crate::script::Script;
use crate::{Binding, HashStyle, Request, generated, half, hash, word};
use bald_validate_dispatch as dispatch;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Section, dynamic};
use object::elf;

pub(super) struct Tables<'a> {
    pub needed: Vec<&'a [u8]>,
    pub runpath: Option<&'a [u8]>,
    pub symbols: &'a [u8],
    pub strings: &'a [u8],
    pub sysv: Option<&'a [u8]>,
    pub gnu: Option<&'a [u8]>,
    pub soname: &'a [u8],
    pub versions: Option<&'a [u8]>,
    pub nodes: Vec<&'a [u8]>,
    pub slots: Vec<dispatch::Slots>,
    pub tls: Option<bald_validate_tls::shared::Slots>,
}

pub(super) fn string(data: &[u8], offset: u32) -> Result<&[u8], ReadError> {
    let tail = data.get(offset as usize..).ok_or("offset outside .dynstr")?;
    let end = tail.iter().position(|&b| b == 0).ok_or("unterminated dynamic name")?;
    Ok(&tail[..end])
}

fn verify_nodes<'a>(tables: &mut Tables<'a>, expected: &[&[u8]], definitions: Section<'a>) -> Result<(), ReadError> {
    let records = definitions.data.as_chunks::<28>().0;
    if records.len() != expected.len() + 1 {
        return Err("wrong number of version definitions".into());
    }
    let names = std::iter::once(tables.soname).chain(expected.iter().copied());
    for (i, (record, expected)) in records.iter().zip(names).enumerate() {
        let name = string(tables.strings, word(&record[20..]))?;
        let flags = if i == 0 { elf::VER_FLG_BASE } else { 0 };
        let next = if i + 1 == records.len() { 0 } else { 28 };
        if name != expected
            || half(record) != elf::VER_DEF_CURRENT
            || half(&record[2..]) != flags
            || usize::from(half(&record[4..])) != i + 1
            || half(&record[6..]) != 1
            || word(&record[8..]) != hash::sysv(name)
            || word(&record[12..]) != 20
            || word(&record[16..]) != next
            || word(&record[24..]) != 0
        {
            return Err(format!("wrong version definition {}", i + 1).into());
        }
        if i != 0 {
            tables.nodes.push(name);
        }
    }
    Ok(())
}

pub(super) fn read<'a>(
    image: &Elf<'a>,
    request: Request<'_>,
    script: &Script<'_>,
    binding: Binding,
    got_input: bool,
    imports: &crate::dependencies::Expected<'_>,
) -> Result<Tables<'a>, ReadError> {
    if image.entry != 0 {
        return Err(Unsupported("shared library with entry point".into()));
    }
    let mut view = dynamic::read(image, generated)?;
    let offset = view.tags.take(elf::DT_SONAME).ok_or("missing DT_SONAME")?;
    let soname = string(view.strings.data, u32::try_from(offset).map_err(|_| "invalid DT_SONAME offset")?)?;
    if soname.is_empty() || soname != request.soname {
        return Err("wrong shared library SONAME".into());
    }
    let mut tables = Tables {
        needed: Vec::new(),
        runpath: None,
        symbols: view.symbols.data,
        strings: view.strings.data,
        soname,
        nodes: Vec::new(),
        slots: Vec::new(),
        tls: None,
        versions: None,
        sysv: view.sysv.map(|s| s.data),
        gnu: view.gnu.map(|s| s.data),
    };
    imports.check(&mut view, &mut tables)?;
    if tables.sysv.is_some() != (request.hashes != HashStyle::Gnu)
        || tables.gnu.is_some() != (request.hashes != HashStyle::Sysv)
    {
        return Err("wrong shared library hash style".into());
    }
    if !script.nodes.is_empty() {
        let versions = view.section(b".gnu.version").ok_or("missing .gnu.version")?;
        let definitions = view.section(b".gnu.version_d").ok_or("missing .gnu.version_d")?;
        view.tags.require(elf::DT_VERSYM, versions.addr)?;
        view.tags.require(elf::DT_VERDEF, definitions.addr)?;
        view.tags.require(elf::DT_VERDEFNUM, (script.nodes.len() + 1) as u64)?;
        if definitions.info != script.nodes.len() + 1
            || versions.size / 2 != view.symbols.size / 24
            || versions.data.get(..2) != Some(&[0; 2])
            || !definitions.size.is_multiple_of(28)
        {
            return Err("invalid symbol version tables".into());
        }
        tables.versions = Some(versions.data);
        verify_nodes(&mut tables, &script.nodes, definitions)?;
    } else if view.section(b".gnu.version").is_some() || view.section(b".gnu.version_d").is_some() {
        return Err("unexpected symbol version tables".into());
    }
    let globals = view.section(b".rela.dyn").is_some_and(|s| {
        !s.data.is_empty() && s.data.as_chunks::<24>().0.iter().all(|r| word(&r[8..]) == elf::R_X86_64_GLOB_DAT)
    });
    if !globals && (view.section(b".got").is_some() || view.section(b".rela.dyn").is_some()) {
        if !imports.symbols.is_empty() {
            return Err(Unsupported("mixed dynamic TLS and shared imports".into()));
        }
        if binding != Binding::Preemptible {
            return Err(Unsupported("symbolic dynamic TLS".into()));
        }
        let helper = if view.section(b".rela.plt").is_some() && view.section(b".rela.dyn").is_some() {
            Some(dispatch::helper(&view)?)
        } else {
            None
        };
        tables.tls = Some(bald_validate_tls::shared::read(image, &mut view, helper)?);
        view.tags.finish()?;
        return Ok(tables);
    }
    if binding == Binding::Symbolic {
        view.tags.require(elf::DT_FLAGS, u64::from(elf::DF_SYMBOLIC))?;
        if view.tags.take(elf::DT_SYMBOLIC).is_some_and(|value| value != 0) {
            return Err("wrong DT_SYMBOLIC value".into());
        }
    } else if view.tags.take(elf::DT_SYMBOLIC).is_some() || view.tags.take(elf::DT_FLAGS).is_some() {
        return Err("unexpected shared object binding flags".into());
    }
    if globals
        || view.section(b".plt").is_some()
        || view.section(b".got.plt").is_some()
        || view.section(b".rela.plt").is_some()
    {
        if view.section(b".rela.plt").is_none() && !got_input {
            return Err("unused shared object PLT".into());
        }
        tables.slots = dispatch::check(image, &mut view, false, None, false, (0, 0), 0)?;
    }
    view.tags.finish()?;
    Ok(tables)
}
