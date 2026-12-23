//! Expand implicit scripts, preserving the lookup order and group boundaries.
use crate::files::Files;
use crate::options::{Flags, Operand};
use crate::paths::Paths;
use crate::{Error, Error::Unsupported, Input, Script, search};
use std::path::PathBuf;

enum Directive<'a> {
    List { group: bool, items: Vec<&'a str> },
    Include(&'a str),
    Search(&'a str),
}

fn tokens(mut text: &str) -> Result<Vec<&str>, String> {
    let mut words = Vec::new();
    loop {
        text = text.trim_ascii_start();
        if text.is_empty() {
            return Ok(words);
        }
        if let Some(comment) = text.strip_prefix("/*") {
            text = comment.split_once("*/").ok_or("unterminated script comment")?.1;
        } else if text.starts_with('#') {
            text = text.split_once('\n').map_or("", |(_, rest)| rest);
        } else if let Some(rest) = text.strip_prefix('"') {
            let end = rest.find('"').ok_or("unterminated quoted script name")? + 2;
            words.push(&text[..end]);
            text = &text[end..];
            if text.starts_with(|c: char| !c.is_ascii_whitespace() && !"();,".contains(c)) {
                return Err("expected separator after quoted script name".into());
            }
        } else if text.starts_with(|c: char| "();,".contains(c)) {
            words.push(&text[..1]);
            text = &text[1..];
        } else {
            let end = text.find(|c: char| c.is_ascii_whitespace() || "();,".contains(c)).unwrap_or(text.len());
            let word = &text[..end];
            if !word.bytes().all(|b| b.is_ascii_alphanumeric() || b"./_:+-$=<>&|!~*%?".contains(&b)) {
                return Err(format!("script token {word:?}"));
            }
            words.push(word);
            text = &text[end..];
        }
    }
}

fn path(token: Option<&str>) -> Result<&str, String> {
    let word = token.ok_or("expected a script path")?;
    let word = word.strip_prefix('"').and_then(|rest| rest.strip_suffix('"')).unwrap_or(word);
    if matches!(word, "" | "(" | ")" | ";" | ",") || word.contains('\\') || word.chars().any(char::is_control) {
        return Err(format!("invalid script path {word:?}"));
    }
    Ok(word)
}

fn parse(text: &str) -> Result<Vec<Directive<'_>>, String> {
    let words = tokens(text)?;
    let mut tokens = words.into_iter().peekable();
    let mut directives = Vec::new();
    let mut found = false;
    while let Some(op) = tokens.next() {
        // An assignment names no file. It ends at a semicolon.
        if tokens.peek() == Some(&"=") {
            if !tokens.by_ref().any(|word| word == ";") {
                return Err(format!("unterminated assignment of {op}"));
            }
            found = true;
            continue;
        }
        if op == "INCLUDE" {
            let name = path(tokens.next())?;
            if name.contains(['$', '=']) {
                return Err("ambiguous INCLUDE path marker".into());
            }
            directives.push(Directive::Include(name));
            tokens.next_if_eq(&";");
            continue;
        }
        if tokens.next() != Some("(") {
            return Err(format!("expected '(' after script directive {op}"));
        }
        match op {
            "ASSERT" | "EXTERN" | "OUTPUT_FORMAT" => {
                let mut depth = 1;
                while depth != 0 {
                    depth = match tokens.next().ok_or_else(|| format!("unterminated {op}"))? {
                        "(" => depth + 1,
                        ")" => depth - 1,
                        _ => depth,
                    };
                }
                found |= op != "OUTPUT_FORMAT";
            }
            "SEARCH_DIR" => {
                let dir = path(tokens.next())?;
                if tokens.next() != Some(")") || dir.contains(['$', '=']) {
                    return Err("invalid or rooted script search directory".into());
                }
                directives.push(Directive::Search(dir));
            }
            "INPUT" | "GROUP" => {
                let mut items = Vec::new();
                let mut needed = false;
                loop {
                    match tokens.next() {
                        Some(")") if needed => needed = false,
                        Some(")") if !items.is_empty() => break,
                        Some("AS_NEEDED") if !needed && tokens.next() == Some("(") && tokens.peek() != Some(&")") => {
                            needed = true;
                        }
                        Some("AS_NEEDED" | ")" | "(" | ";") | None => {
                            return Err(format!("invalid {op} list"));
                        }
                        Some(word) => {
                            let name = path(Some(word))?;
                            if word.starts_with('"') && name.starts_with('-') {
                                return Err("quoted script option".into());
                            }
                            items.push(name);
                        }
                    }
                }
                directives.push(Directive::List { group: op == "GROUP", items });
            }
            _ => return Err(format!("script directive {op}")),
        }
        tokens.next_if_eq(&";");
    }
    if directives.is_empty() && !found {
        return Err("script contains no dependencies".into());
    }
    Ok(directives)
}

fn is_script(bytes: &[u8]) -> bool {
    if [b"BC\xc0\xde".as_slice(), b"\x7fELF", b"!<arch>\n", b"!<thin>\n"].iter().any(|magic| bytes.starts_with(magic)) {
        return false;
    }
    let text = bytes.trim_ascii_start();
    text.iter().any(|c| matches!(c, b'(' | b'{' | b'='))
        || [b"/*".as_slice(), b"#", b"INPUT", b"GROUP", b"OUTPUT_FORMAT", b"INCLUDE"]
            .iter()
            .any(|prefix| text.starts_with(prefix))
}

struct Discovery<'a> {
    paths: Paths<'a>,
    directories: &'a mut Vec<PathBuf>,
    nostdlib: bool,
    inputs: Vec<Input>,
    scripts: Vec<Script>,
    stack: Vec<(PathBuf, bool)>,
    budget: usize,
    next_group: usize,
}

impl Discovery<'_> {
    fn include(&mut self, op: Operand<'_>, included: bool, first: usize, files: &mut Files<'_>) -> Result<(), Error> {
        // A GNU INCLUDE contributes text to the enclosing script. LLD
        // resolves relative inputs beside the file containing the directive.
        let origin = self.stack.iter().rev().find(|(_, inc)| !inc || !self.paths.gnu).map(|(p, _)| p.as_path());
        let (logical, file) = search::resolve(self.paths, self.directories, op, origin, included, files)?;
        let bytes = &file.bytes;
        if !is_script(bytes) {
            if included {
                return Err(Unsupported(format!("expected a script in INCLUDE: {}", file.path.display())));
            }
            // Unknown opaque input formats remain subject to the object reader.
            self.inputs.push(file);
            return Ok(());
        }
        if self.stack.len() >= 16 || self.stack.iter().any(|(p, _)| *p == logical) {
            return Err(Unsupported(format!("recursive or deeply nested script {}", file.path.display())));
        }
        self.budget =
            self.budget.checked_sub(bytes.len()).ok_or_else(|| Unsupported("script expansion exceeds 8 MiB".into()))?;
        let data = bytes.clone();
        let text = std::str::from_utf8(&data).map_err(|_| Unsupported("expected a UTF-8 input script".into()))?;
        let directives = parse(text).map_err(|e| Unsupported(format!("{}: {e}", file.path.display())))?;
        let index = self.scripts.len();
        let inherited = file.group;
        let state = file.state;
        self.stack.push((logical, included));
        self.scripts.push(Script { file, inputs: self.inputs.len()..self.inputs.len() });
        for directive in directives {
            let (group, items) = match directive {
                Directive::Search(name) => {
                    // GNU may use later search directories for earlier inputs.
                    // Check only a prefix before the first input of this script.
                    if self.nostdlib || self.inputs.len() != first {
                        return Err(Unsupported("late or disabled script SEARCH_DIR".into()));
                    }
                    self.directories.push(PathBuf::from(name));
                    continue;
                }
                Directive::Include(name) => {
                    self.include(Operand { name, library: false, state, group: inherited }, true, first, files)?;
                    continue;
                }
                Directive::List { group, items } => (group, items),
            };
            // A nested group belongs to the one around it.
            let group = inherited.or_else(|| {
                group.then(|| {
                    self.next_group += 1;
                    self.next_group
                })
            });
            for word in items {
                let (name, library) = if let Some(name) = word.strip_prefix("-l") {
                    (name, true)
                } else if word.starts_with('-') {
                    return Err(Unsupported(format!("script input option {word}")));
                } else {
                    (word, false)
                };
                self.include(Operand { name, library, state, group }, false, self.inputs.len(), files)?;
            }
        }
        self.scripts[index].inputs.end = self.inputs.len();
        self.stack.pop();
        Ok(())
    }
}

pub(crate) fn discover(
    paths: Paths<'_>,
    directories: &mut Vec<PathBuf>,
    flags: &mut Flags<'_>,
    files: &mut Files<'_>,
) -> Result<(Vec<Input>, Vec<Script>), Error> {
    let mut d = Discovery {
        paths,
        directories,
        nostdlib: flags.nostdlib,
        inputs: Vec::new(),
        scripts: Vec::new(),
        stack: Vec::new(),
        budget: 8 * 1024 * 1024,
        next_group: flags.operands.iter().filter_map(|op| op.group).max().unwrap_or(0),
    };
    if let Some(name) = flags.layout {
        let path = paths.physical(std::path::Path::new(name));
        let bytes = files.require(&path)?;
        // Any of these words could lead to a file that this does not find.
        let text = std::str::from_utf8(&bytes).map_err(|_| Unsupported("expected a UTF-8 layout script".into()))?;
        let mut words = text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        if let Some(word) = words.find(|w| ["INCLUDE", "INPUT", "GROUP", "STARTUP", "SEARCH_DIR"].contains(w)) {
            return Err(Unsupported(format!("{word} in a layout script")));
        }
        let file = Input { path, bytes, thin: vec![], state: Default::default(), group: None, missing: vec![] };
        d.scripts.push(Script { file, inputs: 0..0 });
    }
    for op in flags.operands.drain(..) {
        d.include(op, false, d.inputs.len(), files)?;
    }
    if d.inputs.is_empty() {
        return Err(Unsupported("no inputs after expanding scripts".into()));
    }
    Ok((d.inputs, d.scripts))
}
