//! Options that name a file with symbols, one on each line. `#` starts a comment.
use crate::setting::add_pattern;
use anyhow::{Result, bail};
use bald_args_macho::MachoArgs;
use bald_args_state::CommonState;
use bald_args_values::{content_hash, required_value};
use bald_error::implementation::io_context_message;
use bald_symbol_pattern::bytes::BytePattern;
use std::path::PathBuf;

/// The padding that LLVM's `StringRef` trims.
fn is_space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c)
}

/// The name on the line that starts at `at`, perhaps an empty one, and where the next line starts.
pub fn name_at(text: &[u8], at: usize) -> (&[u8], usize) {
    let mut line = at;
    while line < text.len() && text[line] != b'\n' {
        line += 1;
    }
    let mut end = at;
    while end < line && text[end] != b'#' {
        end += 1;
    }
    let mut start = at;
    while start < end && is_space(text[start]) {
        start += 1;
    }
    while start < end && is_space(text[end - 1]) {
        end -= 1;
    }
    (&text[start..end], if line < text.len() { line + 1 } else { line })
}

/// The two names on a line.
fn pair(line: &[u8]) -> Option<(&[u8], &[u8])> {
    let mut end = 0;
    while end < line.len() && !is_space(line[end]) {
        end += 1;
    }
    let mut start = end;
    while start < line.len() && is_space(line[start]) {
        start += 1;
    }
    let mut at = start;
    while at < line.len() {
        if is_space(line[at]) {
            return None;
        }
        at += 1;
    }
    if start == line.len() { None } else { Some((&line[..end], &line[start..])) }
}

fn contents(file: &str) -> std::io::Result<Vec<u8>> {
    std::fs::read(file)
}

/// Read the file of an option. A link over an earlier output depends on its content.
pub fn read(common: &mut CommonState<'_>, option: &str, file: &str, rotate: u32) -> Result<Vec<u8>> {
    let text = contents(file).map_err(|error| io_context_message(error, format!("cannot read {option} {file}")))?;
    common.args.aux_files.push(PathBuf::from(file));
    common.aux_hash = common.aux_hash.rotate_left(rotate) ^ content_hash(&text);
    Ok(text)
}

pub fn add_patterns(list: &mut Option<Vec<BytePattern>>, text: &[u8]) -> Result<()> {
    // An empty list counts too.
    list.get_or_insert_default();
    let mut at = 0;
    while at < text.len() {
        let (name, next) = name_at(text, at);
        if !name.is_empty() {
            add_pattern(list, name)?;
        }
        at = next;
    }
    Ok(())
}

fn name(bytes: &[u8]) -> Result<String> {
    match std::str::from_utf8(bytes) {
        Ok(name) => Ok(name.to_owned()),
        Err(_) => bail!("-alias_list: `{}` is not UTF-8", String::from_utf8_lossy(bytes)),
    }
}

fn add_aliases(list: &mut Vec<(String, String)>, text: &[u8]) -> Result<()> {
    let mut at = 0;
    while at < text.len() {
        let (line, next) = name_at(text, at);
        if !line.is_empty() {
            let Some((real, alias)) = pair(line) else {
                bail!("-alias_list: expected `<symbol> <alias>`, got `{}`", String::from_utf8_lossy(line));
            };
            list.push((name(real)?, name(alias)?));
        }
        at = next;
    }
    Ok(())
}

pub fn take<'arg, I: Iterator<Item = &'arg str>>(
    arg: &str,
    argv: &mut I,
    common: &mut CommonState<'_>,
    macho: &mut MachoArgs,
) -> Result<bool> {
    match arg {
        "-exported_symbols_list" => {
            let text = read(common, arg, required_value(argv, arg)?, 9)?;
            add_patterns(&mut macho.exported_symbols, &text)?;
            if macho.no_exported_symbols && macho.exported_symbols.as_ref().is_some_and(|names| !names.is_empty()) {
                bail!("cannot use both -exported_symbol* and -no_exported_symbols");
            }
        }
        // The names that must not be external.
        "-unexported_symbols_list" => {
            let text = read(common, arg, required_value(argv, arg)?, 11)?;
            add_patterns(&mut macho.unexported_symbols, &text)?;
        }
        "-reexported_symbols_list" => {
            let text = read(common, arg, required_value(argv, arg)?, 21)?;
            add_patterns(&mut macho.reexported_symbols, &text)?;
        }
        // The pairs of -alias from a file.
        "-alias_list" => {
            let text = read(common, arg, required_value(argv, arg)?, 15)?;
            add_aliases(&mut macho.aliases, &text)?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}
