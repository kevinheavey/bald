//! Constraints on an already mapped static image. Evaluate only explicit
//! section references. There is no location counter or layout algorithm.
use bald_validate_elf::{Elf, ReadError, ReadError::Unsupported, is_identifier, parse};
use std::collections::BTreeMap;
use std::iter::Peekable;
use std::vec::IntoIter;

type Tokens<'a> = Peekable<IntoIter<&'a str>>;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Term {
    Addr(String),
    Size(String),
    Number(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expression {
    first: Term,
    plus: Option<Term>,
    align: Option<u64>,
}

pub enum Constraint {
    Equal(Expression, Expression),
    Define(String, Expression),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Placement {
    base: Option<u64>,
    pub separate_code: bool,
    layout: Vec<(String, bool)>,
    pub discard_all: bool,
    starts: BTreeMap<String, u64>,
    assertions: Vec<(Expression, Expression)>,
    symbols: BTreeMap<String, Expression>,
}

fn number(token: &str) -> Result<u64, String> {
    let hex = token.strip_prefix("0x").ok_or("expected a hexadecimal address with 0x prefix")?;
    if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("invalid hexadecimal address".into());
    }
    u64::from_str_radix(hex, 16).map_err(|_| "address overflow".into())
}

fn section(name: &str) -> Result<&str, String> {
    if matches!(name, ".text" | ".data" | ".rodata" | ".bss") || is_identifier(name.as_bytes()) {
        Ok(name)
    } else {
        Err(format!("unsupported section name {name:?}"))
    }
}

fn expect(tokens: &mut Tokens<'_>, word: &str) -> Result<(), String> {
    if tokens.next() != Some(word) {
        return Err(format!("expected {word:?} in script expression"));
    }
    Ok(())
}

fn term(tokens: &mut Tokens<'_>) -> Result<Term, String> {
    let kind = tokens.next().ok_or("missing expression")?;
    if !matches!(kind, "ADDR" | "SIZEOF") {
        return number(kind).map(Term::Number);
    }
    expect(tokens, "(")?;
    let name = section(tokens.next().ok_or("expected section")?)?.to_owned();
    expect(tokens, ")")?;
    Ok(if kind == "ADDR" { Term::Addr(name) } else { Term::Size(name) })
}

fn expression(tokens: &mut Tokens<'_>) -> Result<Expression, String> {
    let aligned = tokens.next_if_eq(&"ALIGN").is_some();
    if aligned {
        expect(tokens, "(")?;
    }
    let first = term(tokens)?;
    let plus = tokens.next_if_eq(&"+").map(|_| term(tokens)).transpose()?;
    if matches!(plus, Some(Term::Addr(_))) {
        return Err("expected a size or offset after +".into());
    }
    let align = if aligned {
        expect(tokens, ",")?;
        let a = number(tokens.next().ok_or("missing alignment")?)?;
        if !a.is_power_of_two() {
            return Err("alignment must be a power of two".into());
        }
        expect(tokens, ")")?;
        Some(a)
    } else {
        None
    };
    Ok(Expression { first, plus, align })
}

pub(super) fn constraint(op: &str, tokens: &mut Tokens<'_>) -> Result<Constraint, String> {
    if op == "ASSERT" {
        expect(tokens, "(")?;
        let lhs = expression(tokens)?;
        expect(tokens, "==")?;
        let rhs = expression(tokens)?;
        expect(tokens, ",")?;
        if !tokens.next().is_some_and(|msg| msg.starts_with('"') && msg.ends_with('"')) {
            return Err("expected a quoted assertion message".into());
        }
        expect(tokens, ")")?;
        tokens.next_if_eq(&";");
        return Ok(Constraint::Equal(lhs, rhs));
    }
    if !is_identifier(op.as_bytes()) {
        return Err("invalid linker symbol".into());
    }
    expect(tokens, "=")?;
    let value = expression(tokens)?;
    expect(tokens, ";")?;
    Ok(Constraint::Define(op.into(), value))
}

const ABS: usize = 0xfff1;

fn allocated(elf: &Elf<'_>, name: &str) -> Result<(usize, u64, u64), ReadError> {
    let mut sections = elf.sections.iter().enumerate().filter(|(_, s)| s.name == name.as_bytes() && s.flags & 2 != 0);
    let Some((i, s)) = sections.next() else {
        return Err(format!("missing requested section {name}").into());
    };
    if sections.next().is_some() || s.size == 0 {
        return Err(Unsupported(format!("ambiguous or empty section {name}")));
    }
    Ok((i, s.addr, s.size))
}

impl Expression {
    fn value(&self, elf: &Elf<'_>, gnu: bool) -> Result<(usize, u64), ReadError> {
        let evaluate = |term: &Term| -> Result<_, ReadError> {
            Ok(match term {
                Term::Addr(name) => {
                    let (i, address, _) = allocated(elf, name)?;
                    (i, address)
                }
                Term::Size(name) => (ABS, allocated(elf, name)?.2),
                Term::Number(n) => (ABS, *n),
            })
        };
        let (mut index, mut value) = evaluate(&self.first)?;
        if let Some(offset) = &self.plus {
            value = value.checked_add(evaluate(offset)?.1).ok_or("script addition overflow")?;
        }
        if let Some(a) = self.align {
            value = value.checked_next_multiple_of(a).ok_or("script alignment overflow")?;
            // GNU makes two-argument ALIGN absolute. LLD keeps the section.
            if gnu {
                index = ABS;
            }
        }
        Ok((index, value))
    }
}

impl Placement {
    pub fn scripted(&self) -> bool {
        !self.layout.is_empty()
    }

    // Demand explicit starts for load boundaries and one selector per output.
    pub fn script(&mut self, bytes: &[u8]) -> Result<(), String> {
        if !self.is_empty() || bytes.len() > 8 * 1024 * 1024 {
            return Err("combined or oversized layout script".into());
        }
        let text = std::str::from_utf8(bytes).map_err(|_| "expected a UTF-8 layout script")?;
        let mut words = bald_validate_script::tokens(text, true)?.into_iter().peekable();
        expect(&mut words, "SECTIONS")?;
        expect(&mut words, "{")?;
        while words.next_if_eq(&"}").is_none() {
            let base = if words.next_if_eq(&".").is_some() {
                expect(&mut words, "=")?;
                let addr = number(words.next().ok_or("missing script address")?)?;
                expect(&mut words, ";")?;
                Some(addr)
            } else {
                None
            };
            let name = words.next().ok_or("missing output section")?;
            if !matches!(name, ".text" | ".data" | ".rodata" | ".bss") || self.layout.iter().any(|(n, _)| n == name) {
                return Err(format!("unsupported or repeated script section {name}"));
            }
            if let Some(addr) = base {
                if addr % 4096 != 0 {
                    return Err(format!("expected page boundary for {name}"));
                }
                self.starts.insert(name.into(), addr);
            } else if name != ".bss" || !self.layout.last().is_some_and(|(n, _)| n == ".data") {
                return Err(format!("expected explicit page address for {name}"));
            }
            for token in [":", "{", "*", "("] {
                expect(&mut words, token)?;
            }
            let wildcard = words.next_if(|s| s.strip_suffix('*') == Some(name)).is_some();
            if !wildcard {
                expect(&mut words, name)?;
            }
            expect(&mut words, ")")?;
            expect(&mut words, "}")?;
            self.layout.push((name.into(), wildcard));
        }
        if words.next().is_some() || !self.starts.contains_key(".text") {
            return Err("unsupported layout outside explicit .text rules".into());
        }
        Ok(())
    }

    fn check_script(&self, elf: &Elf<'_>, inputs: &[&[u8]]) -> Result<(), ReadError> {
        for bytes in inputs {
            let obj = parse(bytes).map_err(|e| Unsupported(e.to_string()))?;
            for s in obj.sections.iter().filter(|s| s.size != 0 && s.flags & 2 != 0) {
                // Ordinary placement independently checks each contribution's family and bytes.
                if !self.layout.iter().any(|(name, wildcard)| {
                    s.name == name.as_bytes() || *wildcard && s.name.starts_with(name.as_bytes())
                }) {
                    return Err(Unsupported("orphan input outside explicit SECTIONS layout".into()));
                }
            }
        }
        if !elf
            .sections
            .iter()
            .filter(|s| s.size != 0 && s.flags & 2 != 0)
            .map(|s| s.name)
            .eq(self.layout.iter().map(|(name, _)| name.as_bytes()))
        {
            return Err("script section order or inventory".into());
        }
        Ok(())
    }

    pub fn base(&mut self, value: &str) -> Result<(), String> {
        let base = number(value)?;
        if base % 4096 != 0 {
            return Err("expected a page-aligned --image-base".into());
        }
        self.base = Some(base);
        Ok(())
    }

    pub fn defsym(&mut self, value: &str) -> Result<(), String> {
        let (name, literal) = value.split_once('=').ok_or("expected --defsym=name=value")?;
        if !is_identifier(name.as_bytes()) {
            return Err("unsupported --defsym name".into());
        }
        let n = if literal.starts_with("0x") {
            number(literal)?
        } else if literal.starts_with('0') && literal.len() > 1 || !literal.bytes().all(|c| c.is_ascii_digit()) {
            return Err("expected a decimal or hexadecimal --defsym constant".into());
        } else {
            literal.parse().map_err(|_| "invalid --defsym constant")?
        };
        self.add(Constraint::Define(name.into(), Expression { first: Term::Number(n), plus: None, align: None }))
    }

    pub fn addresses_only(&self) -> bool {
        self.layout.is_empty()
            && self.symbols.is_empty()
            && self.assertions.is_empty()
            && self.base.is_none()
            && !self.discard_all
            && !self.separate_code
    }

    pub fn start(&mut self, option: &str, arg: &str) -> Result<(), String> {
        let (name, addr) = match option {
            "-Ttext" | "--Ttext" => (".text", arg),
            "-Tdata" | "--Tdata" => (".data", arg),
            "-Tbss" | "--Tbss" => (".bss", arg),
            "--section-start" | "-section-start" => arg.split_once('=').ok_or("missing section address")?,
            _ => return Err(format!("unknown placement option {option}")),
        };
        if self.starts.insert(section(name)?.into(), number(addr)?).is_some() {
            return Err(format!("duplicate section address {name}"));
        }
        Ok(())
    }

    pub fn add(&mut self, constraint: Constraint) -> Result<(), String> {
        match constraint {
            Constraint::Equal(a, b) => self.assertions.push((a, b)),
            Constraint::Define(name, value) => {
                if self.symbols.insert(name.clone(), value).is_some() {
                    return Err(format!("duplicate script symbol {name}"));
                }
            }
        }
        Ok(())
    }

    pub fn is_empty(&self) -> bool {
        self.starts.is_empty() && self.addresses_only()
    }

    pub fn defines_symbols(&self) -> bool {
        !self.symbols.is_empty()
    }

    pub fn check(&self, image: &[u8], inputs: &[&[u8]], gnu: bool, pie: bool) -> Result<(), ReadError> {
        if self.is_empty() {
            return Ok(());
        }
        let elf = if pie {
            bald_validate_elf::parse_dynamic_debug(image, true)?
        } else {
            bald_validate_elf::parse_companion(image)?
        };
        if self.scripted() {
            self.check_script(&elf, inputs)?;
        }
        if let Some(base) = self.base
            && !elf.segments.iter().any(|p| p.kind == 1 && p.offset == 0 && p.vaddr == base && p.filesz >= 64)
        {
            return Err(format!("wrong --image-base, expected {base:#x}").into());
        }
        if self.discard_all && elf.symbols.iter().skip(1).any(|s| s.bind == 0) {
            return Err("local symbol retained with --discard-all".into());
        }
        if self.separate_code {
            // The mapping checker verifies virtual separation. File pages
            // of code must not be shared with adjacent non-code loads either.
            let mut last = None;
            for p in elf.segments.iter().filter(|p| p.kind == 1 && p.filesz != 0) {
                let exec = p.flags & 1 != 0;
                if let Some((page, prev)) = last
                    && exec != prev
                    && p.offset / 4096 <= page
                {
                    return Err("executable and non-executable loads share file pages".into());
                }
                last = Some((p.offset.checked_add(p.filesz - 1).ok_or("file range overflow")? / 4096, exec));
            }
        }
        for (name, address) in &self.starts {
            if allocated(&elf, name)?.1 != *address {
                return Err(format!("wrong requested section address for {name}, expected {address:#x}").into());
            }
        }
        for (a, b) in &self.assertions {
            let left = a.value(&elf, gnu)?.1;
            let right = b.value(&elf, gnu)?.1;
            if left != right {
                return Err(format!("script assertion failed: {left:#x} != {right:#x}").into());
            }
        }
        if self.defines_symbols() {
            for input in inputs {
                let object = parse(input).map_err(|e| Unsupported(e.to_string()))?;
                for s in &object.symbols {
                    if let Ok(name) = std::str::from_utf8(s.name)
                        && self.symbols.contains_key(name)
                    {
                        return Err(Unsupported(format!("input reference or definition of script symbol {name}")));
                    }
                }
            }
        }
        for (name, expr) in &self.symbols {
            let (section, value) = expr.value(&elf, gnu)?;
            let mut matches = elf.symbols.iter().filter(|s| s.name == name.as_bytes());
            if !matches
                .next()
                .is_some_and(|s| (s.bind, s.kind, s.vis, s.size, s.section, s.value) == (1, 0, 0, 0, section, value))
                || matches.next().is_some()
            {
                return Err(format!("wrong script symbol {name}, expected {value:#x} in section {section}").into());
            }
        }
        Ok(())
    }
}
