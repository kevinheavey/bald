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

pub fn exports(module: &[u8]) -> impl Iterator<Item = (String, u8)> + '_ {
    let payload = find_section(module, 7, "").unwrap_or_default();
    let mut at = 0;
    let count = if payload.is_empty() { 0 } else { leb(payload, &mut at) };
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

/// Import names in file order, including tag imports in exception-aware tests.
pub fn import_names(module: &[u8], tags: bool) -> Vec<String> {
    read_imports(module, |module, field, kind| {
        assert!(tags || kind < 4, "unexpected import kind {kind}");
        format!("{module}.{field}")
    })
}

pub fn read_imports(module: &[u8], describe: impl Fn(&str, &str, u8) -> String) -> Vec<String> {
    let mut names = Vec::new();
    for (_, bytes) in payloads(module.get(8..).unwrap_or_default()).filter(|&(kind, _)| kind == 2) {
        let mut at = 0;
        for _ in 0..leb(bytes, &mut at) {
            let module = name(bytes, &mut at);
            let field = name(bytes, &mut at);
            let kind = bytes[at];
            names.push(describe(&module, &field, kind));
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
        }
    }
    names
}
