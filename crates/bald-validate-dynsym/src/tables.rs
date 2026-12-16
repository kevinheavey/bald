//! Reconcile the loader's dynamic array with the section and table views.
//! Follow the script to predict record boundaries and auxiliary names.
use crate::script::Script;
use crate::{Binding, HashStyle, Request, generated, word};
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
    pub local: std::collections::BTreeMap<u64, u64>,
    pub sizes: &'a [[u8; 24]],
    pub slots: Vec<dispatch::Slots>,
    pub tls: Option<bald_validate_tls::shared::Slots>,
}

pub(super) fn read<'a>(
    image: &Elf<'a>,
    request: Request<'_>,
    script: &Script<'_>,
    binding: Binding,
    got_input: bool,
    mut rebases: bald_validate_pie::Rebases,
    imports: &crate::dependencies::Expected<'_>,
) -> Result<Tables<'a>, ReadError> {
    if image.entry != 0 {
        return Err(Unsupported("shared library with entry point".into()));
    }
    let mut view = dynamic::read(image, generated)?;
    bald_validate_pie::dynamic::check_startup(image, &mut view.tags)?;
    let layout = bald_validate_tls::shared::hosted::Prefix::ordinary(&view);
    let local = if got_input { dispatch::local_slots(image, &layout, false, None, None)? } else { Default::default() };
    for (&place, &word) in &local {
        rebases.insert_got(place, word)?;
    }
    let (relatives, _) = rebases.check_client(&mut view)?;
    let offset = view.tags.take(elf::DT_SONAME).ok_or("missing DT_SONAME")?;
    let soname = dynamic::string(view.strings.data, offset)?;
    if soname.is_empty() || soname != request.soname {
        return Err("wrong shared library SONAME".into());
    }
    let rows = view.section(b".rela.dyn").map_or(&[][..], |s| s.data.as_chunks::<24>().0);
    let trailing = rows.iter().rev().take_while(|r| matches!(word(&r[8..]), 32 | 33)).count();
    let mut tables = Tables {
        sizes: &rows[rows.len() - trailing..],
        needed: Vec::new(),
        runpath: None,
        symbols: view.symbols.data,
        strings: view.strings.data,
        soname,
        nodes: script.verify_nodes(&mut view, soname)?,
        slots: Vec::new(),
        local,
        tls: None,
        versions: imports.versions(&mut view, script.nodes().len())?,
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
    if trailing == 0
        && relatives == 0
        && !globals
        && (view.section(b".got").is_some() || view.section(b".rela.dyn").is_some())
    {
        if view.section(b".plt.sec").is_some() {
            return Err(Unsupported("split PLT in shared TLS profile".into()));
        }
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
        tables.tls = Some(bald_validate_tls::shared::read(image, &mut view, helper, !request.version_symbols)?);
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
    if trailing > 0
        || globals
        || relatives != 0
        || view.section(b".plt").is_some()
        || view.section(b".plt.sec").is_some()
        || view.section(b".got.plt").is_some()
        || view.section(b".rela.plt").is_some()
    {
        if view.section(b".rela.plt").is_none() && !got_input && relatives == 0 && trailing == 0 {
            return Err("unused shared object PLT".into());
        }
        let counts = dispatch::Counts { relatives, trailing, local_count: tables.local.len(), ..Default::default() };
        tables.slots = dispatch::check(image, &mut view, false, None, false, counts, &layout)?;
    }
    bald_validate_pie::writes::check(image, &view, false)?;
    view.tags.finish()?;
    Ok(tables)
}
