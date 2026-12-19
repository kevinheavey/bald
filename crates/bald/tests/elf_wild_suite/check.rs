//! What the runner compares between GNU ld's output and Bald's: the tables
//! the loader reads, and Wild's symbol, section and string assertions where
//! GNU ld's output satisfies them.

use crate::directives::Assertions;
use crate::elf::{DT_NEEDED, DT_SONAME, Elf, PT_DYNAMIC, SHT_DYNSYM, SHT_SYMTAB, Symbol};
use std::collections::BTreeSet;

/// The parts of an output the dynamic loader acts on.
#[derive(Debug, PartialEq, Eq)]
pub struct LoaderView {
    elf_type: u16,
    interp: Option<String>,
    dynamic: bool,
    needed: Vec<String>,
    soname: Option<String>,
    /// Dynamic symbol names, undefined ones marked.
    dynsym: BTreeSet<String>,
}

impl LoaderView {
    /// `elf`'s view, with each `(path, placeholder)` prefix replaced so that
    /// the two links' build directories compare equal.
    pub fn of(elf: &Elf, prefixes: &[(&str, &str)]) -> Result<Self, String> {
        let normal =
            |text: String| prefixes.iter().fold(text, |text, (prefix, placeholder)| text.replace(prefix, placeholder));
        let mut needed = Vec::new();
        let mut soname = None;
        for (tag, value) in elf.dynamic()? {
            if tag == DT_NEEDED {
                needed.push(normal(elf.dynamic_string(value)?));
            } else if tag == DT_SONAME {
                soname = Some(normal(elf.dynamic_string(value)?));
            }
        }
        let dynsym = elf
            .symbols(SHT_DYNSYM)?
            .into_iter()
            .map(|symbol| if symbol.shndx == 0 { format!("{} (undefined)", symbol.name) } else { symbol.name })
            .collect();
        Ok(Self {
            elf_type: elf.kind,
            interp: elf.interp()?,
            dynamic: elf.has_segment(PT_DYNAMIC),
            needed,
            soname,
            dynsym,
        })
    }

    /// How `bald` differs from `gnu`, one line per table.
    pub fn differences(gnu: &Self, bald: &Self) -> Vec<String> {
        let mut out = Vec::new();
        let mut field = |name: &str, gnu: String, bald: String| {
            if gnu != bald {
                out.push(format!("{name}: GNU ld {gnu}, Bald {bald}"));
            }
        };
        field("ELF type", gnu.elf_type.to_string(), bald.elf_type.to_string());
        // Deliberate (clanker-docs/compatibility.md): with no -dynamic-linker,
        // GNU ld names `/lib/ld64.so.1`, which Linux does not have; Bald names
        // glibc's loader, or none for a PIE with no shared libraries.
        let gnu_default = gnu.interp.as_deref() == Some("/lib/ld64.so.1")
            && match bald.interp.as_deref() {
                None => bald.needed.is_empty(),
                Some(interp) => interp == "/lib64/ld-linux-x86-64.so.2",
            };
        if !gnu_default {
            field("PT_INTERP", format!("{:?}", gnu.interp), format!("{:?}", bald.interp));
        }
        field("PT_DYNAMIC", presence(gnu.dynamic), presence(bald.dynamic));
        field("DT_NEEDED", format!("{:?}", gnu.needed), format!("{:?}", bald.needed));
        field("DT_SONAME", format!("{:?}", gnu.soname), format!("{:?}", bald.soname));
        if gnu.dynsym != bald.dynsym {
            let only = |a: &BTreeSet<String>, b: &BTreeSet<String>| a.difference(b).cloned().collect::<Vec<_>>();
            out.push(format!(
                "dynsym: only GNU ld has {:?}, only Bald has {:?}",
                only(&gnu.dynsym, &bald.dynsym),
                only(&bald.dynsym, &gnu.dynsym)
            ));
        }
        out
    }
}

fn presence(present: bool) -> String {
    (if present { "present" } else { "absent" }).to_owned()
}

/// One check of a Wild assertion on an output: `Ok(())` when it holds.
type Check<'a> = Box<dyn Fn(&Elf) -> Result<(), String> + 'a>;

/// Each assertion as a description and a check.
fn checks(assertions: &Assertions) -> Vec<(String, Check<'_>)> {
    let mut out: Vec<(String, Check<'_>)> = Vec::new();
    for (table, kind, expects) in
        [("ExpectSym", SHT_SYMTAB, &assertions.syms), ("ExpectDynSym", SHT_DYNSYM, &assertions.dynsyms)]
    {
        for expect in expects {
            let name = &expect.name;
            out.push((format!("{table}:{name}"), Box::new(move |elf| find(elf, kind, name).map(drop))));
            for (key, value) in &expect.props {
                let check: Check<'_> = Box::new(move |elf| {
                    let symbol = find(elf, kind, name)?;
                    property(elf, &symbol, key, value)
                });
                out.push((format!("{table}:{name} {key}={value}"), check));
            }
        }
    }
    for name in &assertions.no_syms {
        out.push((
            format!("NoSym:{name}"),
            Box::new(move |elf| {
                for kind in [SHT_SYMTAB, SHT_DYNSYM] {
                    if elf.symbols(kind)?.iter().any(|symbol| &symbol.name == name) {
                        return Err(format!("`{name}` is in {}", table_name(kind)));
                    }
                }
                Ok(())
            }),
        ));
    }
    for name in &assertions.no_dynsyms {
        out.push((
            format!("NoDynSym:{name}"),
            Box::new(move |elf| match elf.symbols(SHT_DYNSYM)?.iter().any(|symbol| &symbol.name == name) {
                true => Err(format!("`{name}` is in .dynsym")),
                false => Ok(()),
            }),
        ));
    }
    for (directive, tags, wanted) in
        [("ExpectDynamic", &assertions.dynamic, true), ("NoDynamic", &assertions.no_dynamic, false)]
    {
        for tag in tags {
            out.push((
                format!("{directive}:{tag}"),
                Box::new(move |elf| {
                    let value = dynamic_tag(tag).ok_or_else(|| format!("unknown tag {tag}"))?;
                    let present = elf.dynamic()?.iter().any(|(t, _)| *t == value);
                    if present == wanted { Ok(()) } else { Err(format!("{tag} is {}", presence(present))) }
                }),
            ));
        }
    }
    for (directive, names, wanted) in
        [("ExpectSection", &assertions.sections, true), ("NoSection", &assertions.no_sections, false)]
    {
        for name in names {
            out.push((
                format!("{directive}:{name}"),
                Box::new(move |elf| match elf.section(name).is_some() == wanted {
                    true => Ok(()),
                    false => Err(format!("section {name} is {}", presence(!wanted))),
                }),
            ));
        }
    }
    for (directive, strings, wanted) in
        [("Contains", &assertions.contains, true), ("DoesNotContain", &assertions.does_not_contain, false)]
    {
        for text in strings {
            out.push((
                format!("{directive}:{text}"),
                Box::new(move |elf| {
                    let found = elf.data.windows(text.len().max(1)).any(|window| window == text.as_bytes());
                    if found == wanted { Ok(()) } else { Err(format!("the string is {}", presence(found))) }
                }),
            ));
        }
    }
    out
}

/// Bald's failures of the assertions GNU ld's output passes, and the
/// assertions GNU ld's output fails (Wild-specific, so not checked).
pub fn assertions(assertions: &Assertions, gnu: &Elf, bald: &Elf) -> (Vec<String>, Vec<String>) {
    let (mut failures, mut unchecked) = (Vec::new(), Vec::new());
    for (description, check) in checks(assertions) {
        match check(gnu) {
            Err(why) => unchecked.push(format!("{description} ({why} with GNU ld)")),
            Ok(()) => {
                if let Err(why) = check(bald) {
                    failures.push(format!("{description}: {why} (holds with GNU ld)"));
                }
            }
        }
    }
    (failures, unchecked)
}

fn table_name(kind: u32) -> &'static str {
    if kind == SHT_DYNSYM { ".dynsym" } else { ".symtab" }
}

fn find(elf: &Elf, kind: u32, name: &str) -> Result<Symbol, String> {
    elf.symbols(kind)?
        .into_iter()
        .find(|symbol| symbol.name == name)
        .ok_or_else(|| format!("no `{name}` in {}", table_name(kind)))
}

fn number(text: &str) -> Result<u64, String> {
    let parsed = match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => text.parse(),
    };
    parsed.map_err(|_| format!("bad number `{text}`"))
}

fn property(elf: &Elf, symbol: &Symbol, key: &str, value: &str) -> Result<(), String> {
    let section = || {
        elf.sections
            .get(usize::from(symbol.shndx))
            .filter(|_| symbol.shndx != 0 && symbol.shndx < 0xff00)
            .ok_or_else(|| format!("`{}` has section index {:#x}", symbol.name, symbol.shndx))
    };
    let (actual, expected) = match key {
        "section" => (section()?.name.clone(), value.to_owned()),
        "offset-in-section" => (symbol.value.wrapping_sub(section()?.addr).to_string(), number(value)?.to_string()),
        "address" => (format!("{:#x}", symbol.value), format!("{:#x}", number(value)?)),
        "size" => (symbol.size.to_string(), number(value)?.to_string()),
        "alignment" => {
            let alignment = number(value)?;
            return match alignment != 0 && symbol.value.is_multiple_of(alignment) {
                true => Ok(()),
                false => Err(format!("`{}` at {:#x} is not {alignment}-aligned", symbol.name, symbol.value)),
            };
        }
        "binding" => {
            let binding = match symbol.bind {
                0 => "local",
                1 => "global",
                2 => "weak",
                _ => "other",
            };
            (binding.to_owned(), value.to_owned())
        }
        "type" => {
            let kind = ["notype", "object", "func", "section", "file", "common", "tls"]
                .get(usize::from(symbol.kind))
                .copied()
                .unwrap_or(if symbol.kind == 10 { "ifunc" } else { "other" });
            (kind.to_owned(), value.to_owned())
        }
        _ => return Err(format!("property {key} is not checked by this runner")),
    };
    if actual == expected { Ok(()) } else { Err(format!("`{}` has {key} {actual}", symbol.name)) }
}

fn dynamic_tag(name: &str) -> Option<u64> {
    let tags = [
        ("DT_NEEDED", 1),
        ("DT_HASH", 4),
        ("DT_SONAME", 14),
        ("DT_RPATH", 15),
        ("DT_SYMBOLIC", 16),
        ("DT_TEXTREL", 22),
        ("DT_BIND_NOW", 24),
        ("DT_INIT_ARRAY", 25),
        ("DT_FINI_ARRAY", 26),
        ("DT_RUNPATH", 29),
        ("DT_FLAGS", 30),
        ("DT_PREINIT_ARRAY", 32),
        ("DT_RELRSZ", 35),
        ("DT_RELR", 36),
        ("DT_RELRENT", 37),
        ("DT_GNU_HASH", 0x6fff_fef5),
        ("DT_VERSYM", 0x6fff_fff0),
        ("DT_FLAGS_1", 0x6fff_fffb),
        ("DT_VERDEF", 0x6fff_fffc),
        ("DT_VERNEED", 0x6fff_fffe),
        ("DT_INIT", 12),
        ("DT_FINI", 13),
        ("DT_DEBUG", 21),
        ("DT_JMPREL", 23),
        ("DT_RELA", 7),
        ("DT_RELACOUNT", 0x6fff_fff9),
        ("DT_AUXILIARY", 0x7fff_fffd),
        ("DT_FILTER", 0x7fff_ffff),
        ("DT_ANDROID_RELR", 0x6fff_e000),
        ("DT_ANDROID_RELRSZ", 0x6fff_e001),
        ("DT_ANDROID_RELRENT", 0x6fff_e003),
    ];
    tags.iter().find(|(tag, _)| *tag == name).map(|(_, value)| *value)
}
