//! Bounded, checksummed parse rows, tied to the running linker's identity.
use bald_cache_codec::{Cursor, write_blob, write_u64, write_usize};
use bald_macho_dylib::{Inlined, MachoDylib};

const MAGIC: &[u8; 8] = b"BTBDWIR4";

pub(crate) fn encode(row: &MachoDylib, identity: u64, key: &[u8; 32]) -> Vec<u8> {
    let mut payload = Vec::new();
    write_blob(&mut payload, row.install_name.as_bytes());
    write_u64(&mut payload, u64::from(row.compatibility_version));
    write_u64(&mut payload, u64::from(row.current_version));
    write_usize(&mut payload, row.own_exports);
    write_u64(&mut payload, u64::from(row.dead_strippable));
    write_u64(&mut payload, u64::from(row.app_extension_unsafe));
    write_usize(&mut payload, row.warnings.len());
    for warning in &row.warnings {
        write_blob(&mut payload, warning.as_bytes());
    }
    for names in [&row.exports, &row.weak_exports, &row.thread_local_exports] {
        write_usize(&mut payload, names.len());
        for name in names {
            write_blob(&mut payload, name);
        }
    }
    for names in [&row.reexported, &row.allowable_clients] {
        write_usize(&mut payload, names.len());
        for name in names {
            write_blob(&mut payload, name.as_bytes());
        }
    }
    write_usize(&mut payload, usize::from(row.parent_umbrella.is_some()));
    if let Some(umbrella) = &row.parent_umbrella {
        write_blob(&mut payload, umbrella.as_bytes());
    }
    write_usize(&mut payload, row.inlined.len());
    for library in &row.inlined {
        write_blob(&mut payload, library.install_name.as_bytes());
        for range in [&library.exports, &library.weak_exports, &library.thread_local_exports] {
            write_usize(&mut payload, range.start);
            write_usize(&mut payload, range.end);
        }
        write_u64(&mut payload, u64::from(library.compatibility_version));
        write_u64(&mut payload, u64::from(library.current_version));
        write_u64(&mut payload, u64::from(library.reexported));
        write_u64(&mut payload, u64::from(library.allowable_clients));
        write_u64(&mut payload, u64::from(library.app_extension_unsafe));
    }
    let mut bytes = Vec::with_capacity(80 + payload.len());
    bytes.extend_from_slice(MAGIC);
    write_u64(&mut bytes, identity);
    bytes.extend_from_slice(key);
    bytes.extend_from_slice(&bald_sha256::sha256(&payload));
    bytes.extend_from_slice(&payload);
    bytes
}

pub(crate) fn decode(bytes: &[u8], identity: u64, key: &[u8; 32]) -> Option<MachoDylib> {
    let mut header = Cursor::new(bytes);
    if identity == 0 || header.take(8)? != MAGIC || header.word()? != identity || header.take(32)? != key {
        return None;
    }
    let hash = header.take(32)?;
    let payload = header.remaining();
    if hash != bald_sha256::sha256(payload) {
        return None;
    }
    let mut input = Cursor::new(payload);
    let install_name = input.string()?;
    let compatibility_version = u32::try_from(input.word()?).ok()?;
    let current_version = u32::try_from(input.word()?).ok()?;
    let own_exports = input.num()?;
    let dead_strippable = input.flag()?;
    let app_extension_unsafe = input.flag()?;
    let warnings = input.list::<8, _>(Cursor::string)?;
    let exports = input.list::<8, _>(|input| Some(input.blob()?.to_vec()))?;
    if own_exports > exports.len() {
        return None;
    }
    let weak_exports = input.list::<8, _>(|input| Some(input.blob()?.to_vec()))?;
    let thread_local_exports = input.list::<8, _>(|input| Some(input.blob()?.to_vec()))?;
    let reexported = input.list::<8, _>(Cursor::string)?;
    let allowable_clients = input.list::<8, _>(Cursor::string)?;
    let mut parent_umbrella = input.list::<8, _>(Cursor::string)?;
    if parent_umbrella.len() > 1 {
        return None;
    }
    let inlined = input.list::<96, _>(|input| {
        let install_name = input.string()?;
        let exports = input.num()?..input.num()?;
        let weak_exports = input.num()?..input.num()?;
        let thread_local_exports = input.num()?..input.num()?;
        Some(Inlined {
            install_name,
            exports,
            weak_exports,
            thread_local_exports,
            compatibility_version: u32::try_from(input.word()?).ok()?,
            current_version: u32::try_from(input.word()?).ok()?,
            reexported: input.flag()?,
            allowable_clients: input.flag()?,
            app_extension_unsafe: input.flag()?,
        })
    })?;
    let mut last = [0; 3];
    for library in &inlined {
        let ranges = [&library.exports, &library.weak_exports, &library.thread_local_exports];
        let lens = [exports.len(), weak_exports.len(), thread_local_exports.len()];
        for ((range, len), last) in ranges.into_iter().zip(lens).zip(&mut last) {
            if range.start < *last || range.start > range.end || range.end > len {
                return None;
            }
            *last = range.end;
        }
    }
    if input.remaining_len() != 0 {
        return None;
    }
    Some(MachoDylib {
        app_extension_unsafe,
        warnings,
        dead_strippable,
        install_name,
        exports,
        weak_exports,
        thread_local_exports,
        reexported,
        compatibility_version,
        current_version,
        own_exports,
        inlined,
        allowable_clients,
        parent_umbrella: parent_umbrella.pop(),
        flat_inherited: Vec::new(),
    })
}
