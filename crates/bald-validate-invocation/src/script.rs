//! Input-only linker scripts. Parse the entire file before following any
//! references. Layout, assignments and search-state changes are out of scope.
use crate::options::{Flags, Operand};
use crate::{Driver, Error, Error::Unsupported, Files, Input, Script, search};
use std::io;
use std::path::{Path, PathBuf};

struct List<'a> {
    group: bool,
    items: Vec<(&'a str, bool)>,
}

fn tokens(mut text: &str) -> Result<Vec<&str>, Error> {
    let mut words = Vec::new();
    loop {
        text = text.trim_ascii_start();
        if text.is_empty() {
            return Ok(words);
        }
        if let Some(comment) = text.strip_prefix("/*") {
            text = comment.split_once("*/").ok_or_else(|| Unsupported("unterminated script comment".into()))?.1;
        } else if text.starts_with('#') {
            text = text.split_once('\n').map_or("", |(_, rest)| rest);
        } else if text.starts_with(['(', ')', ';']) {
            words.push(&text[..1]);
            text = &text[1..];
        } else {
            let end = text.find(|c: char| c.is_ascii_whitespace() || "()".contains(c)).unwrap_or(text.len());
            let word = &text[..end];
            if !word.bytes().all(|b| b.is_ascii_alphanumeric() || b"./_:+-$=".contains(&b)) {
                return Err(Unsupported(format!("script token {word:?}")));
            }
            words.push(word);
            text = &text[end..];
        }
    }
}

fn lists(text: &str) -> Result<Vec<List<'_>>, Error> {
    let words = tokens(text)?;
    let mut tokens = words.into_iter().peekable();
    let mut lists = Vec::new();
    let mut format = false;
    while let Some(op) = tokens.next() {
        if tokens.next() != Some("(") {
            return Err(Unsupported(format!("expected '(' after script directive {op}")));
        }
        match op {
            "OUTPUT_FORMAT" if lists.is_empty() && !format => {
                if tokens.next() != Some("elf64-x86-64") || tokens.next() != Some(")") {
                    return Err(Unsupported("expected x86-64 script output format".into()));
                }
                format = true;
            }
            "INPUT" | "GROUP" => {
                let mut list = List { group: op == "GROUP", items: Vec::new() };
                let mut needed = false;
                loop {
                    match tokens.next() {
                        Some(")") if needed => needed = false,
                        Some(")") if !list.items.is_empty() => break,
                        Some("AS_NEEDED") if !needed && tokens.next() == Some("(") && tokens.peek() != Some(&")") => {
                            needed = true;
                        }
                        Some("AS_NEEDED" | ")" | "(" | ";") | None => {
                            return Err(Unsupported(format!("invalid {op} list")));
                        }
                        Some(word) => list.items.push((word, needed)),
                    }
                }
                lists.push(list);
            }
            _ => return Err(Unsupported(format!("script directive {op}"))),
        }
        tokens.next_if_eq(&";");
    }
    if lists.is_empty() {
        return Err(Unsupported("script contains no input lists".into()));
    }
    Ok(lists)
}

fn is_script(bytes: &[u8]) -> bool {
    if bytes.starts_with(b"BC\xc0\xde") || bytes.starts_with(b"\x7fELF") || bytes.starts_with(b"!<arch>\n") || bytes.starts_with(b"!<thin>\n") {
        return false;
    }
    let text = bytes.trim_ascii_start();
    text.iter().any(|c| matches!(c, b'(' | b'{' | b'='))
        || [b"/*".as_slice(), b"#", b"INPUT", b"GROUP", b"OUTPUT_FORMAT", b"INCLUDE"]
            .iter()
            .any(|prefix| text.starts_with(prefix))
}

struct Discovery<'a> {
    cwd: &'a Path,
    driver: Driver,
    sysroot: Option<&'a str>,
    directories: &'a [PathBuf],
    inputs: Vec<Input>,
    scripts: Vec<Script>,
    stack: Vec<PathBuf>,
    budget: usize,
    next_group: usize,
    unchecked: &'a mut Vec<String>,
}

impl Discovery<'_> {
    fn include(
        &mut self,
        op: Operand<'_>,
        files: &mut Files<impl FnMut(&Path) -> io::Result<Vec<u8>>>,
    ) -> Result<(), Error> {
        let origin = self.stack.last().map(PathBuf::as_path);
        let file = search::resolve(self.cwd, self.driver, self.sysroot, self.directories, op, origin, files)?;
        let bytes = &file.bytes;
        if !is_script(bytes) {
            // Unknown opaque input formats remain subject to the object reader.
            self.inputs.push(file);
            return Ok(());
        }
        if self.stack.len() >= 16 || self.stack.contains(&file.path) {
            return Err(Unsupported(format!("recursive or deeply nested script {}", file.path.display())));
        }
        self.budget =
            self.budget.checked_sub(bytes.len()).ok_or_else(|| Unsupported("script expansion exceeds 8 MiB".into()))?;
        let data = bytes.clone();
        let text = std::str::from_utf8(&data).map_err(|_| Unsupported("expected a UTF-8 input script".into()))?;
        let lists = lists(text).map_err(|e| Unsupported(format!("{}: {e}", file.path.display())))?;
        let index = self.scripts.len();
        let inherited = file.group;
        let state = file.state;
        self.stack.push(file.path.clone());
        self.scripts.push(Script { file, inputs: self.inputs.len()..self.inputs.len() });
        for list in lists {
            let group = match (inherited, list.group) {
                (Some(id), true) => {
                    // Inventory must still discover dependencies, but a single
                    // group id cannot describe nested GNU archive rescans.
                    self.unchecked.push("nested script GROUP".into());
                    Some(id)
                }
                (None, true) => {
                    self.next_group += 1;
                    Some(self.next_group)
                }
                (_, false) => inherited,
            };
            for (word, needed) in list.items {
                let mut state = state;
                state.as_needed |= needed;
                let (name, library) = if let Some(name) = word.strip_prefix("-l") {
                    (name, true)
                } else if word.starts_with('-') {
                    return Err(Unsupported(format!("script input option {word}")));
                } else {
                    (word, false)
                };
                self.include(Operand { name, library, state, group }, files)?;
            }
        }
        self.scripts[index].inputs.end = self.inputs.len();
        self.stack.pop();
        Ok(())
    }
}

pub(crate) fn discover(
    cwd: &Path,
    driver: Driver,
    directories: &[PathBuf],
    flags: &mut Flags<'_>,
    files: &mut Files<impl FnMut(&Path) -> io::Result<Vec<u8>>>,
) -> Result<(Vec<Input>, Vec<Script>), Error> {
    let mut d = Discovery {
        cwd,
        driver,
        sysroot: flags.sysroot,
        directories,
        inputs: Vec::new(),
        scripts: Vec::new(),
        stack: Vec::new(),
        budget: 8 * 1024 * 1024,
        next_group: flags.operands.iter().filter_map(|op| op.group).max().unwrap_or(0),
        unchecked: &mut flags.unchecked,
    };
    for op in flags.operands.drain(..) {
        d.include(op, files)?;
    }
    Ok((d.inputs, d.scripts))
}
