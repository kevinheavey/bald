//! Native-byte counterpart of LLVM pdbMakeAbsolute's lexical path rules.
pub(super) fn is_absolute(path: &[u8]) -> bool {
    path.is_empty()
        || path.starts_with(b"/")
        || path.starts_with(b"\\\\")
        || path.get(1) == Some(&b':') && path.get(2).is_some_and(|&b| matches!(b, b'/' | b'\\'))
}

pub(super) fn absolute(base: &str, path: &str) -> String {
    let path = bald_input_file_name::restore(path.as_bytes());
    if is_absolute(&path) {
        return bald_input_file_name::encode(&path).into_owned();
    }
    let base = bald_input_file_name::restore(base.as_bytes());
    let separator = if base.starts_with(b"/") { b'/' } else { b'\\' };
    let mut joined = base.to_vec();
    joined.push(b'/');
    joined.extend_from_slice(&path);
    let is_separator = |b: &u8| matches!(b, b'/' | b'\\');
    let unc = joined.len() > 2 && is_separator(&joined[0]) && is_separator(&joined[1]) && !is_separator(&joined[2]);
    let (server, rest) = if unc {
        let end = joined[2..].iter().position(is_separator).map_or(joined.len(), |at| at + 2);
        (&joined[2..end], &joined[end..])
    } else {
        (&[][..], joined.as_slice())
    };
    let mut parts: Vec<&[u8]> = if unc { vec![b""] } else { Vec::new() };
    for part in rest.split(is_separator) {
        if part == b"." || part.is_empty() && !parts.is_empty() {
            continue;
        }
        if part == b".." && parts.last().is_some_and(|p| !p.is_empty() && *p != b".." && !p.ends_with(b":")) {
            parts.pop();
        } else if part != b".." || !parts.last().is_some_and(|p| p.is_empty() || p.ends_with(b":")) {
            parts.push(part);
        }
    }
    let mut out = Vec::new();
    if unc {
        out.extend_from_slice(&[separator, separator]);
        out.extend_from_slice(server);
    }
    for (at, part) in parts.iter().enumerate() {
        if at != 0 {
            out.push(separator);
        }
        out.extend_from_slice(part);
    }
    if parts.len() == 1 && (parts[0].is_empty() || parts[0].ends_with(b":")) {
        out.push(separator);
    }
    bald_input_file_name::encode(&out).into_owned()
}

pub(super) fn command_line<'a>(
    args: impl Iterator<Item = &'a str>,
    keep: impl Fn(&&str) -> bool,
    driver: bald_driver_options::Driver,
) -> String {
    let mut args = args.peekable();
    if args.peek().copied() != Some(bald_native_argv::HEADER) {
        return bald_pdb_linker::command_line(&args.filter(keep).collect::<Vec<_>>());
    }
    let mut args: Vec<_> = args.collect();
    let mut native = bald_native_argv::Parse::prepare(&mut args);
    // Preserve the native spelling of a runtime path in the PDB while
    // continuing to omit positional input files from the recorded command.
    let mut at = 0;
    let mut path_heads = bald_driver_options::scan::Options::new(&args, driver)
        .filter_map(|(head, values)| {
            let pos = at;
            at += 1 + values.len();
            (bald_native_argv::PathOption::separate(head).is_some() || matches!(head, "-o" | "--output")).then_some(pos)
        })
        .peekable();
    let mut words = args.iter().copied().enumerate().peekable();
    let mut options = Vec::new();
    while let Some((pos, arg)) = words.next() {
        if path_heads.next_if_eq(&pos).is_some()
            && let Some((_, next)) = words.peek()
            && let Some(value) = native.separate_path_value(next).ok().flatten()
        {
            words.next();
            let flag = match arg {
                "-rpath" => "--rpath",
                "-rpath-link" => "--rpath-link",
                _ => arg,
            };
            options.extend([flag.to_owned(), value]);
            continue;
        }
        if let Some(name) = native.unclaimed_option(arg).ok().flatten() {
            options.push(name);
            continue;
        }
        if native.file(arg).ok().flatten().is_some() {
            continue;
        }
        if let Some((kind, value)) = native.path_option(arg).ok().flatten() {
            use bald_native_argv::PathOption;
            match kind {
                PathOption::DefaultLibrary => options.push(format!("/defaultlib:{value}")),
                PathOption::Rpath => options.extend(["--rpath".to_owned(), value]),
                PathOption::RpathLink => options.extend(["--rpath-link".to_owned(), value]),
                PathOption::OsoPrefix => options.extend(["-oso_prefix".to_owned(), value]),
            }
        } else if keep(&arg) {
            let word = native.separate_path_value(arg).ok().flatten();
            options.push(word.unwrap_or_else(|| arg.to_owned()));
        }
    }
    // lld's PDB quote() doubles quotes inside a quoted word; apply it to
    // native bytes before retaining the whole command in the string model.
    let mut command = Vec::new();
    for option in options {
        let bytes = bald_input_file_name::restore(option.as_bytes());
        if !command.is_empty() {
            command.push(b' ');
        }
        let quoted = bytes.iter().any(|&b| matches!(b, b' ' | b'"'));
        if quoted {
            command.push(b'"');
        }
        for &byte in bytes.iter() {
            command.push(byte);
            if quoted && byte == b'"' {
                command.push(byte);
            }
        }
        if quoted {
            command.push(b'"');
        }
    }
    bald_input_file_name::encode(&command).into_owned()
}

#[cfg(all(test, unix))]
mod tests {
    use super::command_line;
    use bald_driver_options::Driver;
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    #[test]
    fn pdb_retains_a_native_rpath_value_and_omits_a_native_positional_input() {
        let path = OsString::from_vec(b"dir\xff".to_vec());
        for (words, expected) in [
            (vec!["-o".into(), "-rpath".into(), path.clone()], b"-o -rpath".as_slice()),
            (vec!["-o".into(), OsString::from_vec(b"--output=q\xff".to_vec())], b"-o --output=q\xff"),
            (vec![OsString::from_vec(b"-OuT:q\xff".to_vec())], b"-OuT:q\xff"),
            (vec![OsString::from_vec(b"-unknown\xff".to_vec())], b"-unknown\xff"),
            (vec!["-rpath".into(), path.clone()], b"--rpath dir\xff"),
            (
                vec!["-o".into(), "-rpath".into(), path.clone(), "-rpath".into(), path.clone()],
                b"-o -rpath --rpath dir\xff",
            ),
        ] {
            let argv = bald_native_argv::transport(words).unwrap();
            let command = command_line(argv.iter().map(String::as_str), |_| true, Driver::GnuPe);
            assert_eq!(bald_input_file_name::decode(&command).as_ref(), expected);
        }
    }
}
