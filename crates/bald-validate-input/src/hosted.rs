//! Prepare a frozen search scope from input DSOs. Treat the libraries as
//! inputs to this link. Their own build and runtime environment are trusted.
use bald_validate_client::{Dependency, Request};
use bald_validate_dynsym::HashStyle;
use bald_validate_elf::ReadError::{self, Unsupported};
use bald_validate_invocation::{HashStyle as Style, Invocation, select_dynamic};
use std::collections::BTreeMap;

pub fn uses_dsos(cmd: &Invocation) -> bool {
    cmd.inputs.iter().any(|file| file.bytes.starts_with(b"\x7fELF") && file.bytes.get(16..18) == Some(&[3, 0]))
}

pub fn with_client<R>(cmd: &Invocation, validate: impl FnOnce(&[&[u8]], Request<'_>) -> R) -> Result<R, ReadError> {
    if cmd.relr && !cmd.pie || cmd.icf.is_some() || cmd.emit_relocs || cmd.gc_sections || !cmd.unchecked.is_empty() {
        return Err(Unsupported("dynamic executable flags outside the client profile".into()));
    }
    let interpreter = cmd.interpreter.as_deref().ok_or_else(|| Unsupported("client without interpreter".into()))?;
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
    let request =
        Request { libraries: &libraries, hashes, interpreter: Some(interpreter.as_bytes()), search: None, now: false };
    Ok(validate(&selected.objects, request))
}
