//! GNU .drectve commands lower through the module-definition model.
use anyhow::Result;
use bald_coff::CoffObject;
use bald_pe_definition::parse_module_definition;
use bald_pe_definition_types::ModuleDefinition;
use bald_pe_export_request::ExportRequest;

/// The pieces GNU ld cuts a `.drectve` section into: each option, or text
/// that is none, up to the next option, line or NUL.
fn pieces(data: &[u8]) -> impl Iterator<Item = &[u8]> {
    let mut offset = 0;
    std::iter::from_fn(move || {
        while offset < data.len() && (data[offset].is_ascii_whitespace() || data[offset] == 0) {
            offset += 1;
        }
        if offset == data.len() {
            return None;
        }
        let start = offset;
        offset += 1;
        loop {
            match memchr::memchr3(b'-', b'\n', 0, &data[offset..]) {
                None => offset = data.len(),
                Some(next) => {
                    offset += next;
                    if data[offset] == b'-' && !data[offset - 1].is_ascii_whitespace() {
                        offset += 1;
                        continue;
                    }
                }
            }
            break;
        }
        Some(&data[start..offset])
    })
}

/// A piece's option name and value, if GNU ld could read it as an option.
fn command(piece: &[u8]) -> Option<(&[u8], &[u8])> {
    let text = piece.strip_prefix(b"-")?;
    let key_end = text.iter().position(|b| !b.is_ascii_alphabetic() && *b != b'-').unwrap_or(text.len());
    matches!(text.get(key_end), Some(b':' | b' ')).then(|| (&text[..key_end], text[key_end + 1..].trim_ascii()))
}

fn commands(data: &[u8]) -> impl Iterator<Item = (&[u8], &[u8])> {
    pieces(data).filter_map(command)
}

/// Report each piece of the object's `.drectve` sections that GNU ld warns
/// about: one that is none of its options, or whose value it cannot parse.
pub fn unrecognized(object: &CoffObject<'_>, mut report: impl FnMut(&[u8])) {
    for piece in object.raw_directives().flat_map(pieces) {
        if !command(piece).is_some_and(|(key, value)| accepted(&object.name, key, value)) {
            report(piece);
        }
    }
}

/// Whether GNU ld's DEF grammar takes `value` after the option `key`.
fn accepted(object: &str, key: &[u8], value: &[u8]) -> bool {
    let parses = |statement: &[u8]| {
        parse_module_definition(object, &[statement, value, b"\n"].concat(), true)
            .map_or_else(|error| bald_pe_definition::invalid_export_ordinal(&error), |_| true)
    };
    match key {
        b"export" => {
            bald_pe_definition::simple_gnu_export(object, value).is_some_and(|export| export.is_ok())
                || parses(b"EXPORTS\n")
        }
        b"stack" => parses(b"STACKSIZE "),
        b"heap" => parses(b"HEAPSIZE "),
        b"aligncomm" => value.iter().rposition(|&byte| byte == b',').is_some_and(|comma| {
            let log2 = std::str::from_utf8(value[comma + 1..].trim_ascii()).unwrap_or_default();
            let (number, rest) = bald_args_spelling::numbers::strtoul(log2);
            !value[..comma].trim_ascii().is_empty() && number.is_some() && rest.is_empty()
        }),
        b"exclude-symbols" => {
            !value.is_empty()
                && !value.starts_with(b",")
                && !value.ends_with(b",")
                && memchr::memmem::find(value, b",,").is_none()
        }
        // SECTIONS: a name, which cannot start with a dot, and its attributes.
        b"attr" => {
            let name = value.iter().position(u8::is_ascii_whitespace).map(|end| &value[..end]);
            name.is_some_and(|name| !name.starts_with(b".") && !name.contains(&b','))
        }
        _ => false,
    }
}

/// GNU's parser retains exports emitted before a corrupt attribute tail.
pub fn exports(object: &CoffObject<'_>) -> Result<Vec<ExportRequest>> {
    let mut result = Vec::new();
    let mut sources = object.directive_sources().filter(|d| !d.name().is_empty()).peekable();
    while let Some(source) = sources.next() {
        if !source.name().eq_ignore_ascii_case(b"export") {
            continue;
        }
        if !source.gnu_export() {
            continue;
        }
        let mut raw = source.raw_tail();
        if let Some(next) = sources.peek().filter(|next| next.source_section() == source.source_section()) {
            let offset = next.raw_tail().as_ptr().addr().wrapping_sub(raw.as_ptr().addr());
            if offset < raw.len() {
                raw = &raw[..offset];
            }
        }
        if let Some(value) = raw.strip_prefix(b"-export:").or_else(|| raw.strip_prefix(b"-export "))
            && let Some(Ok(request)) = bald_pe_definition::simple_gnu_export(&object.name, value.trim_ascii())
        {
            result.push(request);
            continue;
        }
        for (_, value) in commands(raw).filter(|(key, _)| *key == b"export") {
            if let Some(Ok(request)) = bald_pe_definition::simple_gnu_export(&object.name, value) {
                result.push(request);
                continue;
            }
            let parse = |value: &[u8]| {
                parse_module_definition(&object.name, &[b"EXPORTS\n".as_slice(), value, b"\n"].concat(), true)
            };
            let mut end = value.len();
            loop {
                match parse(&value[..end]) {
                    Ok(definition) => {
                        result.extend(definition.exports);
                        break;
                    }
                    Err(error) if bald_pe_definition::invalid_export_ordinal(&error) => {
                        return Err(error);
                    }
                    Err(_) => {}
                }
                // The GNU parser commits complete exports/attributes before its
                // first syntax error. Reuse the DEF parser on token prefixes;
                // only malformed directives take this cold recovery path.
                let Some(previous) = (0..end)
                    .rev()
                    .find(|&at| value[at].is_ascii_whitespace() || matches!(value[at], b',' | b'@' | b'='))
                else {
                    break;
                };
                end = previous;
            }
        }
    }
    Ok(result)
}

/// BFD's final COFF pass applies sizes independently of the DEF parser.
/// Its reader starts immediately after the option name, uses strtoul and
/// narrows through C int; omitting a commit preserves the previous header.
pub fn settings<'a>(objects: impl IntoIterator<Item = &'a CoffObject<'a>>) -> ModuleDefinition {
    let mut settings = ModuleDefinition::default();
    // Only these three prefixes act. Rust's `-exclude-symbols:` lists put a
    // dash in every directive, so rule out a section by search first.
    let finders = [b"-stack".as_slice(), b"-heap", b"-attr"].map(memchr::memmem::Finder::new);
    for object in objects {
        for bytes in object.raw_directives() {
            if finders.iter().all(|finder| finder.find(bytes).is_none()) {
                continue;
            }
            let mut at = 0;
            while at < bytes.len() {
                let Some(next) = memchr::memchr(b'-', &bytes[at..]) else {
                    break;
                };
                at += next;
                let (target, prefix) = if bytes[at..].starts_with(b"-stack") {
                    (&mut settings.stack, 6)
                } else if bytes[at..].starts_with(b"-heap") {
                    (&mut settings.heap, 5)
                } else if bytes[at..].starts_with(b"-attr") {
                    // BFD consumes two space-delimited fields and changes
                    // input flags too late to affect output permissions.
                    at = skip_name(bytes, skip_name(bytes, at + 5));
                    continue;
                } else {
                    at += 1;
                    continue;
                };
                at += prefix;
                let (reserve, consumed) = size_number(&bytes[at..]);
                at += consumed;
                let mut commit = target.image().and_then(|(_, commit)| commit);
                if bytes.get(at) == Some(&b',') {
                    let (value, consumed) = size_number(&bytes[at + 1..]);
                    commit = Some(value);
                    at += 1 + consumed;
                }
                *target = (reserve, commit).into();
            }
        }
    }
    settings
}

fn size_number(bytes: &[u8]) -> (u64, usize) {
    let ascii = bytes.iter().position(|byte| !byte.is_ascii()).unwrap_or(bytes.len());
    let text = std::str::from_utf8(&bytes[..ascii]).expect("ASCII prefix");
    let (value, rest) = bald_args_spelling::numbers::strtoul(text);
    (value.unwrap_or(0) as i32 as u64, text.len() - rest.len())
}

fn skip_name(bytes: &[u8], mut at: usize) -> usize {
    while bytes.get(at) == Some(&b' ') {
        at += 1;
    }
    while bytes.get(at).is_some_and(|byte| !matches!(byte, b' ' | 0)) {
        at += 1;
    }
    (at + 1).min(bytes.len())
}
