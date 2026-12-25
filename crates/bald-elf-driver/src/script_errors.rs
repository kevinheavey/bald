//! Naming the script, and the line in it, that a late script error is about.
use bald_args_elf::LinkArgs;
use bald_input_load::InputContext;
use std::path::{Path, PathBuf};

/// No script is larger, but an object that the command line names can be.
const LARGEST: u64 = 16 << 20;

/// Layout evaluates expressions long after their script was parsed. Read the
/// scripts again to find the only statement that uses the undefined symbol.
#[cold]
pub fn locate(error: anyhow::Error, context: &InputContext<'_>, args: &LinkArgs<'_, '_>) -> anyhow::Error {
    let text = format!("{error:#}");
    let quoted = |before: &str| Some(text.split_once(before)?.1.split_once('`')?.0.as_bytes());
    let Some(symbol) = quoted("undefined symbol `").filter(|_| text.ends_with("` in a script expression")) else {
        return error;
    };
    let assigned = quoted("the assignment to `").unwrap_or(symbol);
    let inputs = args.common.inputs.iter().filter_map(|input| input.kind.file_path().map(PathBuf::from));
    let mut paths: Vec<PathBuf> = args.common.aux_files.iter().cloned().chain(inputs).collect();
    paths.sort();
    paths.dedup();
    let mut found = Vec::new();
    for path in paths {
        let held = context.opened.held(&path).map(<[u8]>::to_vec);
        let Some(script) = held.or_else(|| read(&context.resolve(&path))) else { continue };
        found.extend(uses(&script, symbol, assigned).into_iter().map(|line| (path.clone(), line)));
    }
    let [(path, line)] = &found[..] else { return error };
    error.context(format!("{}:{line}", path.display()))
}

fn read(path: &Path) -> Option<Vec<u8>> {
    let small = std::fs::metadata(path).is_ok_and(|file| file.is_file() && file.len() <= LARGEST);
    let bytes = small.then(|| std::fs::read(path).ok()).flatten()?;
    (!bytes.contains(&0)).then_some(bytes)
}

/// The lines where a statement with an expression uses both names.
fn uses(script: &[u8], symbol: &[u8], assigned: &[u8]) -> Vec<usize> {
    let mut text = script.to_vec();
    let mut at = 0;
    while let Some(start) = memchr::memmem::find(&text[at..], b"/*").map(|start| at + start) {
        let end = memchr::memmem::find(&text[start..], b"*/").map_or(text.len(), |end| start + end + 2);
        text[start..end].iter_mut().filter(|byte| **byte != b'\n').for_each(|byte| *byte = b' ');
        at = end;
    }
    let (mut lines, mut line) = (Vec::new(), 1);
    for statement in text.split_inclusive(|byte| matches!(byte, b';' | b'{' | b'}')) {
        if statement.iter().any(|byte| matches!(byte, b'=' | b'(')) && words(statement, assigned).next().is_some() {
            let newlines = |at: usize| statement[..at].iter().filter(|byte| **byte == b'\n').count();
            lines.extend(words(statement, symbol).next().map(|at| line + newlines(at)));
        }
        line += statement.iter().filter(|byte| **byte == b'\n').count();
    }
    lines
}

/// Where `name` stands alone in `text`.
fn words<'a>(text: &'a [u8], name: &'a [u8]) -> impl Iterator<Item = usize> + 'a {
    let part = |byte: Option<&u8>| byte.is_some_and(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'$'));
    memchr::memmem::find_iter(text, name)
        .filter(move |&at| !part(at.checked_sub(1).and_then(|at| text.get(at))) && !part(text.get(at + name.len())))
}

#[cfg(test)]
mod tests {
    use super::uses;

    #[test]
    fn a_use_is_found_outside_comments_and_longer_names() {
        let script =
            b"/* y = gone;\n */ x = gone_too;\ny =\n  gone + 1;\nSECTIONS { .text : { *(.text) z = gone; } }\n";
        assert_eq!(uses(script, b"gone", b"y"), [4]);
        assert_eq!(uses(script, b"gone", b"gone"), [4, 5]);
        assert!(uses(b"V { global: gone; };\n", b"gone", b"gone").is_empty());
    }
}
