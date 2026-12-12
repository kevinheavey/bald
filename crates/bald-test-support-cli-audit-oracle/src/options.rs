//! The options whose operands the audit fills with flag-looking values.
//!
//! Arity facts come from the pinned option tables and GNU ld's own help; the
//! oracles never use Bald's scanner.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

use crate::drivers::{Driver, is_gnu};

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The end of `(-{1,2}[\w-]+)[ =](?:[A-Z][A-Z0-9_]*(?=$|[\s,=])|<[^>]+>)`
/// at `at`, preceded by whitespace or the start, and the option it names.
fn metavariable(column: &[char], at: usize) -> Option<(String, usize)> {
    if column[at] != '-' || (at > 0 && !column[at - 1].is_whitespace()) {
        return None;
    }
    let name_end = at + column[at..].iter().take_while(|&&c| is_word(c) || c == '-').count();
    // `-{1,2}[\w-]+` backtracks to one dash, so two characters suffice.
    if name_end - at < 2 || !matches!(column.get(name_end), Some(' ' | '=')) {
        return None;
    }
    let value = name_end + 1;
    let name: String = column[at..name_end].iter().collect();
    if column.get(value).is_some_and(char::is_ascii_uppercase) {
        let end = value
            + 1
            + column[value + 1..]
                .iter()
                .take_while(|&&c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
                .count();
        if column.get(end).is_none_or(|&c| c.is_whitespace() || c == ',' || c == '=') {
            return Some((name, end));
        }
    }
    if column.get(value) == Some(&'<') {
        let close = column[value + 1..].iter().position(|&c| c == '>')?;
        if close > 0 {
            return Some((name, value + 1 + close + 1));
        }
    }
    None
}

/// The options GNU ld's `--help` shows with a required operand.
pub fn gnu_operand_options(help: &str) -> BTreeMap<String, usize> {
    let mut options = BTreeMap::new();
    for line in help.lines().filter(|line| line.starts_with("  -")) {
        let column: Vec<char> = line.trim().split("  ").next().unwrap_or_default().chars().collect();
        let mut at = 0;
        while at < column.len() {
            if let Some((option, end)) = metavariable(&column, at) {
                options.insert(option, 1);
                at = end;
            } else {
                at += 1;
            }
        }
    }
    // GNU PE's help has a long-standing typo: the parser accepts --base-file,
    // and explicitly rejects the documented --base_file spelling.
    if options.remove("--base_file").is_some() {
        options.insert("--base-file".to_owned(), 1);
    }
    // GNU's -G consumes a separate operand only when it is numeric. Its
    // --gpsize alias requires a value; the help presents both as SIZE.
    options.remove("-G");
    options
}

fn schema_lines(schemas: &Path, name: &str) -> Result<Vec<(String, String)>, String> {
    let path = schemas.join(format!("{name}.txt"));
    let text = std::fs::read_to_string(&path).map_err(|error| format!("{}: {error}", path.display()))?;
    let mut lines = Vec::new();
    for line in text.lines().filter(|line| !line.starts_with('#')) {
        let mut words = line.split_whitespace();
        match (words.next(), words.next(), words.next()) {
            (Some(kind), Some(option), None) => lines.push((kind.to_owned(), option.to_owned())),
            _ => return Err(format!("{}: malformed line {line:?}", path.display())),
        }
    }
    Ok(lines)
}

/// Each option that takes separate operands, with their count, sorted.
/// `schemas` holds the pinned option tables.
pub fn operand_options(driver: &Driver, schemas: &Path) -> Result<Vec<(String, usize)>, String> {
    let mut result: BTreeMap<String, usize> =
        ["--cache", "--lto-library", "--dependency-file", "--reproduce"].map(|option| (option.to_owned(), 1)).into();
    if is_gnu(driver.name) {
        // GNU and LLVM disagree about several arities. Obtain GNU's required
        // operands independently from its help rather than applying ELF.td.
        let help = Command::new(&driver.reference)
            .arg("--help")
            .env("LC_ALL", "C")
            .output()
            .map_err(|error| format!("{}: {error}", driver.reference.display()))?;
        if !help.status.success() {
            return Err(format!("{} --help failed", driver.reference.display()));
        }
        result.extend(gnu_operand_options(&String::from_utf8_lossy(&help.stdout)));
        if driver.name == "mingw-gnu" {
            // GNU PE's long-only spellings include -heap and -output-def.
            // Add only aliases for required options present in GNU's help.
            for (kind, option) in schema_lines(schemas, "mingw")? {
                if matches!(kind.as_str(), "1" | "3")
                    && option.starts_with('-')
                    && !option.starts_with("--")
                    && result.contains_key(&format!("-{option}"))
                {
                    result.insert(option, 1);
                }
            }
        }
        for (kind, option) in schema_lines(schemas, "native")? {
            if kind != "1" {
                return Err(format!("native.txt: {option} has kind {kind}"));
            }
            if option.starts_with("--") && !option[2..].starts_with('l') && option != "--debug" {
                result.insert(option[1..].to_owned(), 1);
            }
            result.insert(option, 1);
        }
        result.insert("-mllvm".to_owned(), 1);
    } else if !driver.schema.is_empty() {
        for (kind, option) in schema_lines(schemas, driver.schema)? {
            let kind: usize = kind.parse().map_err(|_| format!("{}.txt: bad kind {kind}", driver.schema))?;
            if matches!(kind, 1 | 3) || kind >= 5 {
                result.insert(option, if kind < 5 { 1 } else { kind - 4 });
            }
        }
    } else {
        // Wasm has a separate parser and no native option schema. Explicitly
        // enumerate its separate operands rather than importing another driver.
        for option in [
            "-o",
            "-m",
            "-e",
            "--entry",
            "-u",
            "--undefined",
            "-L",
            "-l",
            "--library",
            "--library-path",
            "-z",
            "--export",
            "--export-if-defined",
            "--allow-undefined-file",
            "--wrap",
            "--Map",
            "--mllvm",
            "-mllvm",
            "--trace-symbol",
            "--soname",
            "--rsp-quoting",
            "--threads",
            "--thinlto-cache-dir",
            "--lto-obj-path",
            "--error-limit",
        ] {
            result.insert(option.to_owned(), 1);
        }
    }
    Ok(result.into_iter().collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gnu_metavariables_skip_prose_and_optional_values() {
        let text = "\
Options:
  -e ADDRESS, --entry ADDRESS Set start address
  --section-start SECTION=ADDRESS Set address of named section
  --sysroot=<DIRECTORY>       Override the default sysroot location
  --base_file <basefile>      Generate a base file for rebasing
  -G SIZE, --gpsize SIZE      Small data size (if no size, same as --shared)
  --build-id[=STYLE]          Generate build ID note
  --allow-multiple-definition Allow multiple definitions
  --dynamic-list-cpp-typeinfo Use C++ typeinfo dynamic list
  -M, --print-map             Print map file on standard output
";
        let expected: BTreeMap<String, usize> =
            ["-e", "--entry", "--section-start", "--sysroot", "--gpsize", "--base-file"]
                .map(|o| (o.to_owned(), 1))
                .into();
        assert_eq!(gnu_operand_options(text), expected);
    }

    #[test]
    fn llvm_multiarg_operands_are_counted() {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(
            directory.path().join("macho.txt"),
            "# pinned schema\n0 -flag\n1 -map\n2 -joined=\n3 -o\n7 -platform_version\n",
        )
        .unwrap();
        let driver = Driver {
            name: "macho",
            package: "bald-macho",
            flavor: "ld64.lld",
            target: "x86_64-apple-macos11.0",
            flags: vec![],
            schema: "macho",
            reference: "unused".into(),
            warning: vec![],
            fatal: vec![],
            nonfatal: vec![],
            quiet: vec![],
        };
        let options: BTreeMap<_, _> = operand_options(&driver, directory.path()).unwrap().into_iter().collect();
        for (name, count) in [("-platform_version", 3), ("-map", 1), ("-o", 1)] {
            assert_eq!(options[name], count);
        }
        assert!(!options.contains_key("-flag") && !options.contains_key("-joined="));
    }
}
