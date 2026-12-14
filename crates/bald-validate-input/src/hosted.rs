//! Prepare a frozen search scope from input DSOs. Treat the libraries as
//! inputs to this link. Their own build and runtime environment are trusted.
use bald_validate_client::{Dependency, Request, Search};
use bald_validate_dynsym::HashStyle;
use bald_validate_elf::ReadError::{self, Unsupported};
use bald_validate_invocation::{HashStyle as Style, Invocation, select_dynamic};
use std::collections::BTreeMap;

/// Use the same parsed output as the placement and relocation checks.
pub fn check_output(cmd: &Invocation, out: &bald_validate_elf::Elf<'_>) -> Result<(), ReadError> {
    for plt in
        out.sections.iter().filter(|s| matches!(s.name, b".plt" | b".plt.got" | b".plt.sec" | b".iplt") && s.size != 0)
    {
        let retpoline = plt.name == b".plt" && (plt.entsize == 32 || plt.data.first() == Some(&0xe8));
        if retpoline != cmd.symbols.retpoline {
            return Err(ReadError::Malformed("retpoline PLT policy".into()));
        }
    }
    check_strip(out, cmd.stripped, cmd.unchecked.iter().any(|f| f == "--strip-debug"))
}

pub(super) fn check_strip(out: &bald_validate_elf::Elf<'_>, stripped: bool, debug: bool) -> Result<(), ReadError> {
    if (stripped || debug)
        && out.sections.iter().any(|s| {
            // rustc's allocated debugger-script pointer belongs to the runtime image.
            (s.name.starts_with(b".debug") || s.name.starts_with(b".zdebug"))
                && !(s.name == b".debug_gdb_scripts" && s.kind == 1 && s.flags == 0x32)
        })
    {
        let flag = if stripped { "--strip-all" } else { "--strip-debug" };
        return Err(ReadError::Malformed(format!("debug sections retained despite {flag}")));
    }
    Ok(())
}

pub fn with_client<R>(
    cmd: &Invocation,
    validate: impl FnOnce(&[&[u8]], Request<'_>, Vec<bald_validate_invocation::Origin>) -> R,
) -> Result<R, ReadError> {
    if cmd.shared && (cmd.interpreter.is_some() || cmd.entry.is_some() || cmd.gc_sections && !cmd.plugin() || cmd.pie) {
        return Err(Unsupported("unsupported hosted shared object entry, interpreter, GC or PIE".into()));
    }
    if !cmd.plugin()
        && (cmd.soname.is_some() != cmd.shared
            || cmd.version_script.is_some() && cmd.driver != bald_validate_invocation::Driver::Gnu)
        || !(cmd.no_incremental || cmd.incremental_client())
        || cmd.entry.as_deref().is_some_and(|s| s != "_start")
    {
        return Err(Unsupported("dynamic executable profile".into()));
    }
    if cmd.relr && !cmd.pie || cmd.icf.is_some() || cmd.emit_relocs || !cmd.checkable_options() {
        return Err(Unsupported("dynamic executable flags outside the client profile".into()));
    }
    let interpreter = cmd.interpreter.as_deref().map(str::as_bytes);
    if !cmd.shared && interpreter.is_none() {
        return Err(Unsupported("client without interpreter".into()));
    }
    let hashes = match cmd.hash_style {
        Some(Style::Gnu) => HashStyle::Gnu,
        Some(Style::Both) => HashStyle::Both,
        Some(Style::Sysv) => HashStyle::Sysv,
        None => return Err(Unsupported("explicit executable hash style required".into())),
    };
    let selected = select_dynamic(cmd).map_err(|why| match why {
        bald_validate_archive::Error::Unsupported(s) => Unsupported(s),
        bald_validate_archive::Error::Contradiction(s) => ReadError::Malformed(s),
    })?;
    let mut identities = BTreeMap::new();
    let mut providers = Vec::new();
    for file in selected.dsos {
        let library = bald_validate_provider::read(&file.bytes)?;
        // Raw LLD packing omits the loader compatibility requirement.
        // This profile checks glibc with -z pack-relative-relocs only.
        if cmd.relr && library.soname() == b"libc.so.6" && cmd.expanded.iter().any(|s| s == "--pack-dyn-relocs=relr") {
            return Err(Unsupported("glibc RELR requires -z pack-relative-relocs".into()));
        }
        let identity = (file.bytes.as_ref(), file.state.as_needed);
        if let Some(previous) = identities.insert(library.soname(), identity) {
            // The archive selector has ruled out new demands across the
            // duplicate. A different file or retention policy is ambiguous.
            if previous != identity {
                return Err(Unsupported("same SONAME with different provider or policy".into()));
            }
            continue;
        }
        providers.push((library, file.state.as_needed));
    }
    let libraries =
        providers.iter().map(|(library, as_needed)| Dependency { library, as_needed: *as_needed }).collect::<Vec<_>>();
    let binding = cmd.unchecked.iter().map(String::as_str).rfind(|s| matches!(*s, "-z now" | "-z lazy"));
    let request = Request {
        libraries: &libraries,
        hashes,
        interpreter,
        search: cmd.rpath.as_deref().map(|value| {
            if cmd.legacy_rpath { Search::Rpath(value.as_bytes()) } else { Search::Runpath(value.as_bytes()) }
        }),
        legacy_dtags: cmd.legacy_rpath,
        now: binding == Some("-z now"),
    };
    Ok(validate(&selected.objects, request, selected.owners))
}

pub fn binding(cmd: &Invocation) -> bald_validate_dynsym::Binding {
    use bald_validate_dynsym::Binding;
    use bald_validate_invocation::Symbolic;
    match cmd.symbolic {
        None => Binding::Preemptible,
        Some(Symbolic::All) => Binding::Symbolic,
        Some(Symbolic::Functions) => Binding::SymbolicFunctions,
    }
}

pub fn library_request(cmd: &Invocation) -> Result<bald_validate_dynsym::Request<'_>, ReadError> {
    if cmd.gcc_plugin.is_some() {
        return Err(Unsupported("GCC shared objects require native input selection".into()));
    }
    use bald_validate_invocation::HashStyle;
    let hashes = match cmd.hash_style {
        Some(HashStyle::Gnu) => bald_validate_dynsym::HashStyle::Gnu,
        Some(HashStyle::Sysv) => bald_validate_dynsym::HashStyle::Sysv,
        Some(HashStyle::Both) => bald_validate_dynsym::HashStyle::Both,
        None => return Err(Unsupported("specify library --hash-style".into())),
    };
    let request = bald_validate_dynsym::Request {
        soname: cmd.soname.as_deref().ok_or_else(|| Unsupported("specify library SONAME".into()))?.as_bytes(),
        hashes,
        version_script: cmd.version_script.as_ref().map(|(_, data)| data.as_ref()),
        version_symbols: cmd.driver == bald_validate_invocation::Driver::Gnu,
    };
    Ok(request)
}

/// Flags which remain to check after ruling out explicit dynamic inputs.
pub fn executable(cmd: &Invocation, image: &[u8]) -> Result<(), ReadError> {
    if cmd.soname.is_some()
        || cmd.version_script.is_some()
        || cmd.shared
        || !(cmd.no_incremental
            || cmd.incremental_crt()
            || bald_validate_evidence::static_link::StaticProfile::eligible(cmd)
            || cmd.incremental && !cmd.eh_frame_hdr && cmd.gcc_plugin.is_none())
        || cmd.entry.as_deref().is_some_and(|s| s != "_start")
    {
        return Err(Unsupported("expected an explicit executable layout with _start".into()));
    }
    if cmd.pie
        && let Some(hashes) = cmd.hash_style
    {
        use bald_validate_invocation::HashStyle;
        let elf = bald_validate_elf::parse_pie(image).map_err(|e| ReadError::Malformed(e.to_string()))?;
        for (name, required) in
            [(b".hash".as_slice(), hashes != HashStyle::Gnu), (b".gnu.hash", hashes != HashStyle::Sysv)]
        {
            if elf.sections.iter().any(|s| s.name == name) != required {
                return Err(ReadError::Malformed("PIE hash tables disagree with invocation".into()));
            }
        }
    }
    Ok(())
}

/// Resolve an imported client field before consulting ordinary bindings.
/// None leaves the full local field obligation with the caller.
pub fn field_target(
    client: &bald_validate_client::Client<'_>,
    file: usize,
    r: &bald_validate_elf::Rela,
    fixed: bool,
) -> Result<Option<u64>, ReadError> {
    let paired = bald_validate_got::tls::paired(r.kind);
    if let Some(target) = client.tls.target(file, r) {
        return Ok(Some(target));
    }
    if paired && let Some(slot) = client.got(file, r.symbol) {
        return Ok(Some(slot));
    }
    if !(paired
        || matches!(r.kind, 1 | 2 | 4 | 21 | 24)
        || bald_validate_tls::is_tpoff(r.kind)
        || fixed && matches!(r.kind, 10 | 11)
        || bald_validate_got::is_got(r.kind))
    {
        return Err(Unsupported("non-PC-relative client field".into()));
    }
    let address = match r.kind {
        1 => client.pointer(file, r).or_else(|| client.direct(file, r.symbol)),
        2 => client.got(file, r.symbol).or_else(|| client.direct(file, r.symbol)),
        4 => client.target(file, r.symbol),
        10 | 11 => client.direct(file, r.symbol),
        _ => None,
    };
    Ok(address)
}

/// A preemptible GOT load must reach its checked slot, with all bytes
/// outside the displacement unchanged. Keep the source type in the audit.
pub fn fields(
    file: usize,
    rows: &mut Vec<bald_validate_elf::Rela>,
    got: &mut bald_validate_got::Table<'_>,
    tls: &bald_validate_tls::shared::Plan,
    through_got: impl Fn(usize) -> bool,
) -> usize {
    let markers = tls.fields(file, rows, |a, b| got.normalized(a, b, "dynamic_tls"));
    for r in rows {
        if bald_validate_got::is_got(r.kind) && through_got(r.symbol) {
            got.normalized(r.kind, 2, "dynamic_got");
            r.kind = 2; // R_X86_64_PC32
        }
    }
    markers
}

/// Choose packed layout from the selected startup objects, never the output.
pub fn packed(cmd: &Invocation, inputs: &[&[u8]]) -> Result<bool, bald_validate_placement::Error> {
    let crt = cmd.incremental_crt()
        && super::objects(inputs)?.iter().any(|o| o.sections.iter().any(|s| s.name == b".tm_clone_table"));
    if !crt && !bald_validate_evidence::static_link::StaticProfile::standalone(cmd) {
        return Err(bald_validate_placement::Error::Unsupported("expected static CRT startup objects".into()));
    }
    Ok(crt)
}
