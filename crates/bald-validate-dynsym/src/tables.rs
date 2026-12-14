//! Reconcile the loader's dynamic array with the section and table views.
//! Follow the script to predict record boundaries and auxiliary names.
use crate::script::Script;
use crate::{Binding, HashStyle, Request, generated, half, hash, word};
use bald_validate_dispatch as dispatch;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, dynamic};
use object::elf;

pub(super) struct Tables<'a> {
    pub needed: Vec<&'a [u8]>,
    pub runpath: Option<&'a [u8]>,
    pub symbols: &'a [u8],
    pub strings: &'a [u8],
    pub sysv: Option<&'a [u8]>,
    pub gnu: Option<&'a [u8]>,
    pub soname: &'a [u8],
    pub versions: dispatch::versions::Versions<'a>,
    pub nodes: Vec<&'a [u8]>,
    pub slots: Vec<dispatch::Slots>,
    pub tls: Option<bald_validate_tls::shared::Slots>,
}

impl Script<'_> {
    /// Check the loader view against the captured script. Return only names
    /// backed by the verified output string table.
    pub fn verify_nodes<'a>(&self, view: &mut dynamic::Tables<'a>, soname: &[u8]) -> Result<Vec<&'a [u8]>, ReadError> {
        if self.nodes.is_empty() {
            if view.section(b".gnu.version_d").is_some() {
                return Err("unexpected symbol version tables".into());
            }
            return Ok(Vec::new());
        }
        let mut nodes = Vec::new();
        let definitions = view.section(b".gnu.version_d").ok_or("missing .gnu.version_d")?;
        view.tags.require(elf::DT_VERDEF, definitions.addr)?;
        view.tags.require(elf::DT_VERDEFNUM, (self.nodes.len() + 1) as u64)?;
        if definitions.info != self.nodes.len() + 1 {
            return Err("invalid symbol version tables".into());
        }
        let mut rest = definitions.data;
        let names = std::iter::once((soname, None)).chain(self.nodes.iter().copied().zip(self.parents.iter().copied()));
        for (i, (expected, parent)) in names.enumerate() {
            let size = if parent.is_some() { 36 } else { 28 };
            let record = rest.get(..size).ok_or("truncated version definition")?;
            rest = &rest[size..];
            let name = dynamic::string(view.strings.data, word(&record[20..]))?;
            let flags = if i == 0 { elf::VER_FLG_BASE } else { 0 };
            let next = if i == self.nodes.len() { 0 } else { size as u32 };
            if let Some(parent) = parent
                && (dynamic::string(view.strings.data, word(&record[28..]))? != parent || word(&record[32..]) != 0)
            {
                return Err(format!("wrong parent of version definition {}", i + 1).into());
            }
            if name != expected
                || half(record) != elf::VER_DEF_CURRENT
                || half(&record[2..]) != flags
                || usize::from(half(&record[4..])) != i + 1
                || half(&record[6..]) != 1 + u16::from(parent.is_some())
                || word(&record[8..]) != hash::sysv(name)
                || word(&record[12..]) != 20
                || word(&record[16..]) != next
                || word(&record[24..]) != (size - 28) as u32
            {
                return Err(format!("wrong version definition {}", i + 1).into());
            }
            if i != 0 {
                nodes.push(name);
            }
        }
        if !rest.is_empty() {
            return Err("extra version definition bytes".into());
        }
        Ok(nodes)
    }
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
    let soname = dynamic::string(view.strings.data, offset)?;
    if soname.is_empty() || soname != request.soname {
        return Err("wrong shared library SONAME".into());
    }
    let mut tables = Tables {
        needed: Vec::new(),
        runpath: None,
        symbols: view.symbols.data,
        strings: view.strings.data,
        soname,
        nodes: script.verify_nodes(&mut view, soname)?,
        slots: Vec::new(),
        tls: None,
        versions: imports.versions(&mut view, script.nodes.len())?,
        sysv: view.sysv.map(|s| s.data),
        gnu: view.gnu.map(|s| s.data),
    };
    imports.check(&mut view, &mut tables)?;
    if tables.sysv.is_some() != (request.hashes != HashStyle::Gnu)
        || tables.gnu.is_some() != (request.hashes != HashStyle::Sysv)
    {
        return Err("wrong shared library hash style".into());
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
        bald_validate_pie::writes::check(image, &view, false)?;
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
        let layout = bald_validate_tls::shared::hosted::Prefix::ordinary(&view);
        tables.slots = dispatch::check(image, &mut view, false, None, false, dispatch::Counts::default(), &layout)?;
    }
    bald_validate_pie::writes::check(image, &view, false)?;
    view.tags.finish()?;
    Ok(tables)
}
