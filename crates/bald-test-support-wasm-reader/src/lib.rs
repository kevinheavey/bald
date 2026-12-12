pub fn leb(bytes: &[u8], at: &mut usize) -> u64 {
    let mut value = 0u64;
    let mut shift = 0;
    loop {
        let byte = bytes[*at];
        *at += 1;
        value |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return value;
        }
        shift += 7;
    }
}

pub fn name(bytes: &[u8], at: &mut usize) -> String {
    let length = leb(bytes, at) as usize;
    let text = String::from_utf8_lossy(&bytes[*at..*at + length]).into_owned();
    *at += length;
    text
}

/// Visit sections in file order, leaving the custom name in the payload.
fn payloads(mut bytes: &[u8]) -> impl Iterator<Item = (u8, &[u8])> {
    std::iter::from_fn(move || {
        let &id = bytes.first()?;
        let mut at = 1;
        let size = leb(bytes, &mut at) as usize;
        let (payload, rest) = bytes[at..].split_at(size);
        bytes = rest;
        Some((id, payload))
    })
}

/// The payload of each section, with custom sections keyed by name.
pub fn sections(module: &[u8]) -> Vec<(u8, String, &[u8])> {
    payloads(module.get(8..).unwrap_or_default())
        .map(|(id, bytes)| {
            let mut at = 0;
            let label = if id == 0 { name(bytes, &mut at) } else { String::new() };
            (id, label, &bytes[at..])
        })
        .collect()
}

/// The payload of the first section with this `id` (and, for custom
/// sections, this name).
pub fn section(module: &[u8], id: u8, custom: &str) -> Vec<u8> {
    find_section(module, id, custom).unwrap_or_default().to_vec()
}

fn find_section<'a>(module: &'a [u8], id: u8, custom: &str) -> Option<&'a [u8]> {
    payloads(module.get(8..).unwrap_or_default()).find_map(|(kind, bytes)| {
        let mut at = 0;
        (kind == id && (id != 0 || name(bytes, &mut at) == custom)).then(|| &bytes[at..])
    })
}

/// The function names of the `name` section, by function index.
pub fn function_names(module: &[u8]) -> Vec<(u64, String)> {
    indexed_names(module, 1).collect()
}

/// Names in a custom name subsection in encoded order.
pub fn indexed_names(module: &[u8], kind: u8) -> impl Iterator<Item = (u64, String)> + '_ {
    let payload = find_section(module, 0, "name").unwrap_or_default();
    payloads(payload).find(|&(id, _)| id == kind).into_iter().flat_map(|(_, bytes)| {
        let mut at = 0;
        (0..leb(bytes, &mut at)).map(move |_| (leb(bytes, &mut at), name(bytes, &mut at)))
    })
}

/// The export names of a module, in export-section order.
pub fn export_names(module: &[u8]) -> Vec<String> {
    exports(module).map(|(name, _)| name).collect()
}

pub fn export_names_in(module: &std::path::Path) -> Vec<String> {
    export_names(&std::fs::read(module).unwrap())
}

pub fn exports(module: &[u8]) -> impl Iterator<Item = (String, u8)> + '_ {
    find_section(module, 7, "").filter(|p| !p.is_empty()).into_iter().flat_map(export_rows)
}

fn export_rows(payload: &[u8]) -> impl Iterator<Item = (String, u8)> + '_ {
    let mut at = 0;
    let count = leb(payload, &mut at);
    (0..count).map(move |_| {
        let export = name(payload, &mut at);
        let kind = payload[at];
        at += 1;
        leb(payload, &mut at);
        (export, kind)
    })
}

/// Skip table or memory limits.
fn limits(bytes: &[u8], at: &mut usize) {
    let flags = bytes[*at];
    *at += 1;
    leb(bytes, at);
    if flags & 1 != 0 {
        leb(bytes, at);
    }
}

fn import_rows(bytes: &[u8]) -> impl Iterator<Item = (String, String, u8)> + '_ {
    let mut at = 0;
    let count = leb(bytes, &mut at);
    (0..count).map(move |_| {
        let module = name(bytes, &mut at);
        let field = name(bytes, &mut at);
        let kind = bytes[at];
        at += 1;
        match kind {
            0 => {
                leb(bytes, &mut at);
            }
            1 | 2 => {
                if kind == 1 {
                    at += 1;
                }
                limits(bytes, &mut at);
            }
            3 => at += 2,
            _ => {
                at += 1;
                leb(bytes, &mut at);
            }
        }
        (module, field, kind)
    })
}

/// Entries in the first import section in encoded order.
pub fn imports(module: &[u8]) -> impl Iterator<Item = (String, String, u8)> + '_ {
    find_section(module, 2, "").filter(|p| !p.is_empty()).into_iter().flat_map(import_rows)
}

fn import_fields(bytes: &[u8]) -> impl Iterator<Item = String> + '_ {
    import_rows(bytes).map(|(module, field, _)| format!("{module}.{field}"))
}

pub fn import_names(module: &[u8]) -> Vec<String> {
    payloads(module.get(8..).unwrap_or_default())
        .filter(|&(kind, _)| kind == 2)
        .flat_map(|(_, bytes)| import_fields(bytes))
        .collect()
}

/// Read both lists in one pass, preserving the order in the file.
pub fn imports_exports(module: &std::path::Path) -> (Vec<String>, Vec<String>) {
    let bytes = std::fs::read(module).unwrap();
    let (mut imports, mut exports) = (Vec::new(), Vec::new());
    for (kind, payload) in payloads(bytes.get(8..).unwrap_or_default()) {
        match kind {
            2 => imports.extend(import_fields(payload)),
            7 => exports.extend(export_rows(payload).map(|(name, _)| name)),
            _ => {}
        }
    }
    (imports, exports)
}
