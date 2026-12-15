//! rustc exports two objects through an anonymous version script. One is
//! allocated, the other is opaque compiler metadata read from the file.
use bald_validate_bindings::Bindings;
use bald_validate_client::Request;
use bald_validate_elf::{
    Elf,
    ReadError::{self, Unsupported},
    Section,
};
use bald_validate_exports::Exports;
use bald_validate_invocation::{Driver, Invocation};

type Id = (usize, usize);

pub struct Plugin<'a> {
    pub id: Id,
    pub names: [&'a [u8]; 2],
    bytes: &'a [u8],
}

fn script(bytes: &[u8]) -> Result<[&[u8]; 2], ReadError> {
    let bad = || Unsupported("expected anonymous rustc proc-macro export script".into());
    let words = str::from_utf8(bytes).map_err(|_| bad())?.split_ascii_whitespace().collect::<Vec<_>>();
    let ["{", "global:", decl, meta, "local:", "*;", "};"] = words[..] else { return Err(bad()) };
    let decl = decl.strip_suffix(';').ok_or_else(bad)?;
    let meta = meta.strip_suffix(';').ok_or_else(bad)?;
    let hash = decl.strip_prefix("__rustc_proc_macro_decls_").and_then(|s| s.strip_suffix("__")).ok_or_else(bad)?;
    let (name, suffix) = meta.strip_prefix("rust_metadata_").and_then(|s| s.rsplit_once('_')).ok_or_else(bad)?;
    if !(1..=16).contains(&hash.len())
        || !hash.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        || hash != suffix
        || name.is_empty()
        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(bad());
    }
    Ok([decl.as_bytes(), meta.as_bytes()])
}

fn metadata(s: &Section<'_>) -> bool {
    (s.kind, s.flags, s.addr, s.align, s.entsize, s.link, s.info) == (1, 0, 0, 1, 0, 0, 0)
        && s.size == s.data.len() as u64
        && s.data.starts_with(b"rust\0\0\0")
        && s.size > 16
        && s.data[8..16] == (s.size - 16).to_le_bytes()
}

pub fn read<'a>(cmd: Option<&'a Invocation>, objects: &[Elf<'a>]) -> Result<Option<Plugin<'a>>, ReadError> {
    let Some(cmd) = cmd.filter(|cmd| cmd.plugin()) else { return Ok(None) };
    let names = script(&cmd.version_script.as_ref().unwrap().1)?;
    let mut found = None;
    let mut declaration = false;
    for (f, obj) in objects.iter().enumerate() {
        for (i, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.name == b".rustc") {
            if found.is_some() || !metadata(s) || obj.symbols.len() != 2 || !obj.relas.is_empty() {
                return Err(Unsupported("expected isolated rustc metadata".into()));
            }
            let symbol = obj.symbols[1];
            if (symbol.name, symbol.kind, symbol.bind, symbol.vis, symbol.section, symbol.value, symbol.size)
                != (names[1], 1, 1, 0, i, 0, s.size)
            {
                return Err("metadata export differs from script".into());
            }
            found = Some(Plugin { id: (f, i), names, bytes: s.data });
        }
        for sym in &obj.symbols {
            if sym.name == names[0] && sym.section != 0 {
                let s = obj.sections.get(sym.section).ok_or("invalid declaration section")?;
                let mut fields = obj.relas.iter().filter(|r| r.section == sym.section);
                if declaration
                    || (sym.bind, sym.kind, sym.vis, sym.value, sym.size) != (1, 1, 0, 0, 16)
                    || s.name.strip_prefix(b".data.rel.ro.") != Some(names[0])
                    || s.size != 16
                    || (s.kind, s.flags, s.align, s.entsize, s.link, s.info) != (1, 0x20_0003, 8, 0, 0, 0)
                    || !fields.next().is_some_and(|r| (r.offset, r.kind) == (0, 1))
                    || fields.next().is_some()
                {
                    return Err("expected rustc declaration slice".into());
                }
                declaration = true;
            }
        }
        if obj.relas.iter().any(|r| obj.symbols[r.symbol].name == names[1]) {
            return Err(Unsupported("reference to nonallocated rustc metadata".into()));
        }
    }
    if !declaration || found.is_none() {
        return Err("missing Rust plugin export".into());
    }
    Ok(found)
}

impl Plugin<'_> {
    pub fn placement(&self, image: &Elf<'_>) -> Result<(Id, usize, u64), ReadError> {
        let mut sections = image.sections.iter().enumerate().filter(|(_, s)| s.name == b".rustc");
        let (i, s) = sections.next().ok_or("missing .rustc metadata")?;
        if sections.next().is_some() || !metadata(s) || s.data != self.bytes {
            return Err("wrong .rustc metadata".into());
        }
        Ok((self.id, i, 0))
    }
}

pub fn exports<'a>(
    cmd: Option<&'a Invocation>,
    plugin: Option<&Plugin<'_>>,
    objects: &[Elf<'a>],
    bindings: &mut Bindings<'a>,
    req: Request<'_>,
) -> Result<Exports<'a>, ReadError> {
    bindings.gnu_export_dynamic = cmd.is_some_and(|c| c.driver == Driver::Gnu && c.export_dynamic());
    for name in bald_validate_exports::anonymous::private(cmd, bindings.winning_symbols(objects))? {
        bindings.localize(name);
    }
    let exports = Exports::derive(
        cmd,
        plugin.map(|p| p.names),
        objects,
        bindings.winning_symbols(objects),
        req.libraries.iter().map(|d| d.library),
    )?;
    match cmd.filter(|c| c.soname.is_some()).and_then(|c| c.version_script.as_ref()) {
        Some(_) => exports.versioned(|name| bindings.localize(name)),
        None => Ok(exports),
    }
}
