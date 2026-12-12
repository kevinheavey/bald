//! Recover symbol + offset from relocated probe tables, ignoring image layout.
use super::{Format, Tables, generate::Object};
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::checked;
use regex_lite::Regex;
use std::{fs, path::Path, process::Command, sync::LazyLock};

struct Section {
    name: String,
    base: u64,
    size: u64,
    raw: u64,
    offset: u64,
}
struct Symbol {
    name: String,
    base: u64,
    size: u64,
}
struct Image {
    format: Format,
    data: Vec<u8>,
    sections: Vec<Section>,
    symbols: Vec<Symbol>,
}
fn read_tool(tool: &str, args: &[&str], path: &Path) -> Result<String> {
    let output = checked(Command::new(tool).args(args).arg(path), 30, false)?;
    Ok(String::from_utf8(output.stdout)?)
}
fn hex(s: &str) -> Result<u64> {
    Ok(u64::from_str_radix(s.trim_start_matches("0x"), 16)?)
}

impl Image {
    fn new(path: &Path, format: Format) -> Result<Self> {
        static ELF_NAMES: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"^(l\d+_\d+_\d+|[gwcm]\d+|c?probe\d+(_end)?)$").unwrap());
        static MACH_NAMES: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"^(_q\d+_\d+_\d+|_[gwm]\d+|_probe\d+(_end)?)$").unwrap());
        static MACH_SECTIONS: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"sectname (\S+)\s+segname \S+\s+addr (0x[0-9a-fA-F]+)\s+size (0x[0-9a-fA-F]+)\s+offset (\d+)")
                .unwrap()
        });
        static PE_SECTIONS: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"(?s)Name: (\S+).*?VirtualSize: (0x[0-9A-Fa-f]+)\s+VirtualAddress: (0x[0-9A-Fa-f]+)\s+RawDataSize: (\d+)\s+PointerToRawData: (0x[0-9A-Fa-f]+)").unwrap()
        });
        let mut symbols = vec![];
        let mut sections = vec![];
        if format == Format::Elf {
            let data = read_tool("llvm-readelf", &["-SsW"], path)?;
            for line in data.lines() {
                let fields: Vec<_> = line.split_whitespace().collect();
                if fields.len() >= 8
                    && fields[0].strip_suffix(':').is_some_and(|s| s.parse::<usize>().is_ok())
                    && fields[6] != "UND"
                    && ELF_NAMES.is_match(fields[7])
                {
                    let size = if fields[2].bytes().all(|c| c.is_ascii_digit()) {
                        fields[2].parse()?
                    } else {
                        hex(fields[2])?
                    };
                    symbols.push(Symbol { name: fields[7].into(), base: hex(fields[1])?, size: size.max(1) });
                }
                let Some((_, section)) = line.trim_start().strip_prefix('[').and_then(|s| s.split_once(']')) else {
                    continue;
                };
                let f: Vec<_> = section.split_whitespace().collect();
                if f.len() < 7 || !f[6].contains('A') {
                    continue;
                }
                let size = hex(f[4])?;
                sections.push(Section {
                    name: f[0].into(),
                    base: hex(f[2])?,
                    size,
                    raw: if f[1] == "NOBITS" { 0 } else { size },
                    offset: hex(f[3])?,
                });
            }
        } else {
            let names = if format == Format::Pe { &ELF_NAMES } else { &MACH_NAMES };
            for line in read_tool("llvm-nm", &[], path)?.lines() {
                let fields: Vec<_> = line.split_whitespace().collect();
                if fields.len() == 3 && names.is_match(fields[2]) {
                    symbols.push(Symbol { name: fields[2].into(), base: hex(fields[0])?, size: 0 });
                }
            }
            if format == Format::Pe {
                let info = read_tool("llvm-readobj", &["--file-headers", "--sections"], path)?;
                let base = hex(info
                    .lines()
                    .find_map(|line| line.trim().strip_prefix("ImageBase: "))
                    .context("missing ImageBase")?)?;
                for f in PE_SECTIONS.captures_iter(&info) {
                    sections.push(Section {
                        name: f[1].into(),
                        base: base + hex(&f[3])?,
                        size: hex(&f[2])?,
                        raw: f[4].parse()?,
                        offset: hex(&f[5])?,
                    });
                }
            } else {
                let load = read_tool("llvm-objdump", &["--macho", "--private-headers"], path)?;
                for f in MACH_SECTIONS.captures_iter(&load) {
                    let offset = f[4].parse()?;
                    let size = hex(&f[3])?;
                    sections.push(Section {
                        name: f[1].into(),
                        base: hex(&f[2])?,
                        size,
                        raw: if offset == 0 { 0 } else { size },
                        offset,
                    });
                }
            }
        }
        ensure!(!sections.is_empty(), "no allocated sections in {}", path.display());
        Ok(Self { format, sections, symbols, data: fs::read(path)? })
    }
    fn section(&self, v: u64) -> Option<&Section> {
        self.sections.iter().find(|s| v >= s.base && v - s.base < s.size)
    }
    fn address(&self, name: &str) -> Option<u64> {
        self.symbols.iter().find(|s| s.name == name).map(|s| s.base)
    }
    fn read(&self, v: u64, n: usize) -> Option<&[u8]> {
        let s = self.section(v)?;
        let delta = v - s.base;
        if s.raw == 0 || (self.format == Format::Pe && delta.checked_add(n as u64)? > s.raw) {
            return [0; 16].get(..n);
        }
        let pos = usize::try_from(s.offset.checked_add(delta)?).ok()?;
        let bytes = self.data.get(pos..)?;
        Some(&bytes[..n.min(bytes.len())])
    }
    fn symbolize(&self, v: u64) -> String {
        if v == 0 {
            return "0".into();
        }
        let section = self.section(v);
        let name = section.map_or("unmapped", |s| s.name.as_str());
        let best = self
            .symbols
            .iter()
            .filter(|s| {
                !s.name.ends_with("_end")
                    && s.base <= v
                    && if self.format == Format::Elf {
                        v - s.base < s.size
                    } else {
                        section.is_some_and(|sec| s.base >= sec.base)
                    }
            })
            .max_by(|a, b| a.base.cmp(&b.base).then_with(|| b.name.cmp(&a.name)));
        if name == "__cstring" || (best.is_none() && name.starts_with(".rodata")) {
            let contents: String =
                self.read(v, 16).unwrap_or_default().iter().take_while(|&&b| b != 0).map(|&b| char::from(b)).collect();
            return format!("str:{contents}");
        }
        best.map_or_else(|| format!("?{name}"), |s| format!("{}+{}", s.name, v - s.base))
    }
    fn word(&self, addr: u64, size: usize, big: bool) -> Option<u64> {
        let bytes = self.read(addr, size)?;
        if size == 4 {
            let w = bytes.try_into().ok()?;
            Some(u64::from(if big { u32::from_be_bytes(w) } else { u32::from_le_bytes(w) }))
        } else {
            let w = bytes.try_into().ok()?;
            Some(if big { u64::from_be_bytes(w) } else { u64::from_le_bytes(w) })
        }
    }
    fn code(&self, mut addr: u64, kinds: &[&str]) -> Result<Vec<String>> {
        let mut words = vec![];
        for kind in kinds {
            let len = if *kind == "abs" { 10 } else { 7 };
            let raw = self.read(addr, len).filter(|r| r.len() == len).context("truncated code probe")?;
            addr += len as u64;
            let value = if *kind == "abs" {
                Some(u64::from_le_bytes(raw[2..].try_into()?))
            } else {
                let disp = i32::from_le_bytes(raw[3..].try_into()?) as i64;
                let relative = addr.wrapping_add_signed(disp);
                match raw[1] {
                    0x8d => Some(relative),
                    0x8b => self.word(relative, 8, false),
                    0xc7 => Some(disp as u64),
                    _ => None,
                }
            };
            words.push(value.map_or_else(|| format!("undecodable:{raw:02x?}"), |v| self.symbolize(v)));
        }
        Ok(words)
    }
}

pub fn probes(path: &Path, objects: &[Object], format: Format, arch: &str) -> Result<Tables> {
    let image = Image::new(path, format)?;
    let mut result = Tables::new();
    let size = if matches!(arch, "riscv32" | "i386" | "arm") { 4 } else { 8 };
    let big = matches!(arch, "ppc64" | "s390x" | "sparc64");
    for (i, object) in objects.iter().enumerate() {
        let name = if format == Format::Macho { format!("_probe{i}") } else { format!("probe{i}") };
        let Some(start) = image.address(&name) else { continue };
        let end = image.address(&format!("{name}_end")).context("missing end of probe table")?;
        ensure!(
            end >= start && (end - start).is_multiple_of(size as u64) && end - start <= image.data.len() as u64,
            "invalid range of {name}"
        );
        let values = (start..end)
            .step_by(size)
            .map(|a| image.word(a, size, big).map_or_else(|| "unreadable".into(), |v| image.symbolize(v)))
            .collect();
        result.insert(i.to_string(), values);
        if !object.code.is_empty()
            && let Some(addr) = image.address(&format!("cprobe{i}"))
        {
            result.insert(format!("c{i}"), image.code(addr, &object.code)?);
        }
    }
    Ok(result)
}
