//! Random programs that state facts about themselves: what each symbol, stored
//! pointer and constant string holds, how it is aligned, what a load sequence
//! computes, and which code bytes are data. Each program is linked in several
//! ways and every fact is checked by reading the image: pointers through the
//! fixups, code by following its few instructions. Images of the reference
//! ld64.lld are held to the same facts.
//!
//! `BALD_MACHO_FACT_SEEDS` (default 24) and `BALD_MACHO_FACT_FIRST_SEED`
//! (default 0) select the programs, `BALD_MACHO_FAR_FACT_SEEDS`
//! (default 3) how many have distant code; a failure names its seed and link.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::{load_commands, segments};
use bald_test_support_macho::lld_pairs::{Image, LldPairs};
use bald_test_support_macho::macho::have_tools;
use bald_test_support_macho::tbd::Tbd;
use bald_test_support_macho_decode::chained::{Pointer, fixups};
use bald_test_support_relink_rng::Rng;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

const LC_DATA_IN_CODE: u32 = 0x29;
/// What a zero-filled common or `__bss` datum is read as at most.
const ZEROS: usize = 256;

/// A value a program computes or stores.
#[derive(Clone, Debug, PartialEq)]
enum Value {
    Number(u64),
    /// The address of a dylib's symbol, plus an addend.
    Import(String, i64),
}

/// What a value must be.
#[derive(Clone, Debug)]
enum Want {
    Number(u64),
    /// An address at which these bytes are.
    Address(Vec<u8>),
    /// The address of a constant string object with this UTF-16 text.
    CfString(Vec<u8>),
    Import(String, i64),
}

/// Where a fact reads its value.
#[derive(Debug)]
enum Source {
    /// The address of the symbol.
    Symbol,
    /// The pointer stored at the symbol.
    Stored,
    /// What the function returns, or the address it stores to.
    Result,
}

#[derive(Debug)]
struct Fact {
    symbol: String,
    source: Source,
    want: Want,
    align: u64,
    /// Bytes no other fact may occupy; none for data the linker may merge.
    extent: u64,
    /// Whether ld64.lld is known to differ.
    ours: bool,
    /// Whether dead stripping may drop the symbol.
    hidden: bool,
}

impl Fact {
    fn new(symbol: String, source: Source, want: Want, align: usize, extent: usize) -> Self {
        Fact { symbol, source, want, align: align as u64, extent: extent as u64, ours: false, hidden: false }
    }
}

/// A datum that code and pointers may refer to.
#[derive(Clone)]
struct Datum {
    /// Its global name.
    name: String,
    /// The object that also has an assembler-local label `L<name>` on it, if
    /// not all do.
    object: Option<usize>,
    /// Zero-filled data has no such label.
    labelled: bool,
    bytes: Vec<u8>,
    align: usize,
}

struct Program {
    sources: Vec<String>,
    facts: Vec<Fact>,
    /// (symbol, length, kind) of each data region in code.
    regions: Vec<(String, u16, u16)>,
    functions: Vec<String>,
}

fn list(bytes: &[u8]) -> String {
    bytes.iter().map(u8::to_string).collect::<Vec<_>>().join(",")
}

fn number(bytes: &[u8]) -> u64 {
    bytes.iter().rev().fold(0, |value, byte| value << 8 | u64::from(*byte))
}

/// Adds one datum to `text` and gives it and its fact.
fn datum(rng: &mut Rng, text: &mut String, object: usize, id: usize) -> (Datum, Fact) {
    let name = format!("_d{id}");
    let mut align = 1usize << *rng.pick(&[0, 0, 0, 1, 2, 3, 4, 6]);
    let mut bytes: Vec<u8> = (0..1 + rng.below(20)).map(|_| rng.next_u64() as u8).collect();
    let mut merged = false;
    let words = ["", "tail", "a tail", "other"];
    let section = match rng.below(10) {
        0 | 1 => "__TEXT,__const",
        2 | 3 => "__DATA,__data",
        4 => "__DATA,__const",
        5 => {
            bytes = rng.pick(&words).bytes().chain([0]).collect();
            merged = true;
            "__TEXT,__cstring,cstring_literals"
        }
        6 => {
            let size = *rng.pick(&[4, 8, 16]);
            bytes = (0..size).map(|_| rng.below(2) as u8).collect();
            align = size;
            merged = true;
            *rng.pick(&[&[
                "__TEXT,__literal4,4byte_literals",
                "__TEXT,__literal8,8byte_literals",
                "__TEXT,__literal16,16byte_literals",
            ][size / 8]])
        }
        7 => {
            bytes = vec![0; 1 + rng.below(ZEROS)];
            ""
        }
        _ => {
            bytes = utf16(rng.pick(&["\u{e9}a", "\u{e8}b", "\u{e9}", "\u{e9}a\u{e8}b"]));
            align = align.max(2);
            "__TEXT,__ustring"
        }
    };
    let (power, size) = (align.trailing_zeros(), bytes.len());
    if section.is_empty() {
        writeln!(text, ".globl {name}\n.zerofill __DATA,__bss,{name},{size},{power}").unwrap();
    } else {
        writeln!(text, ".section {section}\n.globl {name}\n.p2align {power}\n{name}: L{name}: .byte {}", list(&bytes))
            .unwrap();
    }
    let extent = if merged { 0 } else { size };
    let fact = Fact::new(name.clone(), Source::Symbol, Want::Address(bytes.clone()), align, extent);
    (Datum { name, object: Some(object), labelled: !section.is_empty(), bytes, align }, fact)
}

fn utf16(text: &str) -> Vec<u8> {
    text.encode_utf16().chain([0]).flat_map(u16::to_le_bytes).collect()
}

/// A name for `datum` in `object`: assembler-local ones make relocations
/// against sections instead of symbols.
fn spell(rng: &mut Rng, datum: &Datum, object: usize) -> String {
    let local = datum.labelled && datum.object.is_none_or(|home| home == object);
    if local && rng.chance(50) { format!("L{}", datum.name) } else { datum.name.clone() }
}

/// A function that computes the address of `target` or loads from it: its
/// instructions and what it returns.
fn function(rng: &mut Rng, arm64: bool, id: usize, target: &Datum, spelled: &str) -> (String, Want) {
    let name = &target.name;
    let mut widths: Vec<usize> = [1, 2, 4, 8].into_iter().filter(|width| *width <= target.bytes.len()).collect();
    let address = Want::Address(target.bytes.clone());
    if !arm64 {
        widths.retain(|width| *width >= 4);
        return match (rng.below(3), widths.is_empty()) {
            (0, _) | (_, true) => (format!("leaq {spelled}(%rip),%rax\n"), address),
            (1, _) => (format!("movq {name}@GOTPCREL(%rip),%rax\n"), address),
            _ => {
                let width = *rng.pick(&widths);
                let load = if width == 4 { "movl" } else { "movq" };
                let register = if width == 4 { "%eax" } else { "%rax" };
                (format!("{load} {spelled}(%rip),{register}\n"), Want::Number(number(&target.bytes[..width])))
            }
        };
    }
    let label = |n: usize| format!("Lh{id}_{n}");
    let (l0, l1, l2) = (label(0), label(1), label(2));
    let width = *rng.pick(&widths);
    let (load, store, register) =
        [("ldrb", "strb", "w"), ("ldrh", "strh", "w"), ("ldr", "str", "w"), ("ldr", "str", "x")]
            [width.trailing_zeros() as usize];
    // Another element of the datum, reached with the load's own offset.
    let element = rng.below(target.bytes.len() / width) * width;
    let loaded = Want::Number(number(&target.bytes[element..element + width]));
    let kinds = if target.align >= width { 7 } else { 6 };
    let (body, hint, want) = match rng.below(kinds) {
        0 => (
            format!("{l0}: adrp x0,{spelled}@PAGE\n{l1}: add x0,x0,{spelled}@PAGEOFF\n"),
            format!("AdrpAdd {l0},{l1}"),
            address,
        ),
        1 => (
            format!("{l0}: adrp x0,{name}@GOTPAGE\n{l1}: ldr x0,[x0,{name}@GOTPAGEOFF]\n"),
            format!("AdrpLdrGot {l0},{l1}"),
            address,
        ),
        2 => (
            format!(
                "{l0}: adrp x8,{spelled}@PAGE\n{l1}: add x8,x8,{spelled}@PAGEOFF\n\
                 {l2}: {load} {register}0,[x8,#{element}]\n"
            ),
            format!("AdrpAddLdr {l0},{l1},{l2}"),
            loaded,
        ),
        3 => (
            format!(
                "{l0}: adrp x8,{name}@GOTPAGE\n{l1}: ldr x8,[x8,{name}@GOTPAGEOFF]\n\
                 {l2}: {load} {register}0,[x8,#{element}]\n"
            ),
            format!("AdrpLdrGotLdr {l0},{l1},{l2}"),
            loaded,
        ),
        4 => (
            format!(
                "{l0}: adrp x8,{spelled}@PAGE\n{l1}: add x8,x8,{spelled}@PAGEOFF\n{l2}: {store} {register}9,[x8]\n"
            ),
            format!("AdrpAddStr {l0},{l1},{l2}"),
            address,
        ),
        5 => (
            format!(
                "{l0}: adrp x8,{name}@GOTPAGE\n{l1}: ldr x8,[x8,{name}@GOTPAGEOFF]\n{l2}: {store} {register}9,[x8]\n"
            ),
            format!("AdrpLdrGotStr {l0},{l1},{l2}"),
            address,
        ),
        _ => (
            format!("{l0}: adrp x8,{spelled}@PAGE\n{l1}: {load} {register}0,[x8,{spelled}@PAGEOFF]\n"),
            format!("AdrpLdr {l0},{l1}"),
            Want::Number(number(&target.bytes[..width])),
        ),
    };
    let hint = if rng.chance(85) { format!(".loh {hint}\n") } else { String::new() };
    (format!("{body}{hint}"), want)
}

/// A program; with `far`, one with code beyond the reach of a branch.
fn program(rng: &mut Rng, arm64: bool, far: bool) -> Program {
    let objects = 2 + rng.below(3);
    let mut out = Program {
        sources: vec![String::new(); objects],
        facts: Vec::new(),
        regions: Vec::new(),
        functions: Vec::new(),
    };
    let mut data: Vec<Datum> = Vec::new();
    // Weak definitions that several objects have, each in its own place.
    let weak: Vec<(Datum, &str)> = (0..3)
        .map(|index| {
            let bytes: Vec<u8> = (0..1 + rng.below(20)).map(|_| rng.next_u64() as u8).collect();
            let (name, align) = (format!("_w{index}"), 1 << rng.below(5));
            let datum = Datum { name, object: None, labelled: true, bytes, align };
            (datum, *rng.pick(&["__TEXT,__const", "__DATA,__data"]))
        })
        .collect();
    let mut commons: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
    let mut id = 0;
    for object in 0..objects {
        let text = &mut out.sources[object];
        // About the reach of an ADR or a literal load.
        if object == 0 && rng.chance(25) {
            let size = (1 << 20) - 512 + rng.below(1024);
            writeln!(text, ".section __TEXT,__const\n.globl _gap\n_gap: .space {size}").unwrap();
        }
        for _ in 0..4 + rng.below(8) {
            id += 1;
            let (datum, fact) = datum(rng, text, object, id);
            data.push(datum);
            out.facts.push(fact);
        }
        for (datum, section) in &weak {
            let Datum { name, bytes, align, .. } = datum;
            let padding = 1 + rng.below(9);
            writeln!(
                text,
                ".section {section}\n.globl _pad{object}{name}\n_pad{object}{name}: .space {padding}\n\
                 .globl {name}\n.weak_definition {name}\n.p2align {}\n{name}: L{name}: .byte {}",
                align.trailing_zeros(),
                list(bytes)
            )
            .unwrap();
        }
        for common in 0..4 {
            if rng.chance(50) {
                let (size, power) = (1 + rng.below(40), rng.below(7));
                writeln!(text, ".comm _common{common},{size},{power}").unwrap();
                let entry = commons.entry(common).or_default();
                *entry = (entry.0.max(size), entry.1.max(power));
            }
        }
    }
    for (datum, _) in weak {
        let (name, bytes) = (datum.name.clone(), datum.bytes.clone());
        out.facts.push(Fact::new(name, Source::Symbol, Want::Address(bytes.clone()), datum.align, bytes.len()));
        data.push(datum);
    }
    for (common, (size, power)) in commons {
        let symbol = format!("_common{common}");
        // ld64.lld takes the alignment of the largest definition.
        out.facts.push(Fact {
            ours: true,
            ..Fact::new(symbol, Source::Symbol, Want::Address(vec![0; size]), 1 << power, size)
        });
    }
    for object in 0..objects {
        let text = &mut out.sources[object];
        for _ in 0..2 + rng.below(6) {
            id += 1;
            let symbol = format!("_p{id}");
            let target = rng.pick(&data).clone();
            let spelled = spell(rng, &target, object);
            let section = *rng.pick(&["__data", "__const"]);
            let mut ours = false;
            let (value, want) = match rng.below(4) {
                0 => {
                    let addend = *rng.pick(&[0, 1, 8, 255, 256, 257, 4096, 65536, -1, -256]);
                    (format!("_imported{:+}", addend), Want::Import("_imported".to_owned(), addend))
                }
                1 => {
                    // A constant string as clang lays it out.
                    let text16 = rng.pick(&["\u{e9}a", "\u{e8}b", "\u{e9}", "\u{ea}"]);
                    let chars = utf16(text16);
                    let label = if rng.chance(50) { "L" } else { "l_" };
                    // ld64.lld 23 may fold string objects whose texts differ.
                    ours = true;
                    writeln!(
                        text,
                        ".section __TEXT,__ustring\n.p2align 1\n{label}u{id}: .byte {}\n\
                         .section __DATA,__cfstring\n.p2align 3\n{label}cf{id}:\n\
                         .quad ___CFConstantStringClassReference\n.long 2000\n.space 4\n.quad {label}u{id}\n.quad {}",
                        list(&chars),
                        chars.len() / 2 - 1
                    )
                    .unwrap();
                    (format!("{label}cf{id}"), Want::CfString(chars))
                }
                _ => {
                    let offset = rng.below(target.bytes.len());
                    (format!("{spelled}+{offset}"), Want::Address(target.bytes[offset..].to_vec()))
                }
            };
            writeln!(text, ".section __DATA,{section}\n.globl {symbol}\n.p2align 3\n{symbol}: .quad {value}").unwrap();
            out.facts.push(Fact { ours, ..Fact::new(symbol, Source::Stored, want, 8, 8) });
        }
        writeln!(text, ".text").unwrap();
        if far && object == 1 {
            let size = (1 << 27) - (1 << 12) + rng.below(1 << 12) * 4;
            writeln!(text, ".globl _far\n.p2align 2\n_far: .space {size}").unwrap();
        }
        for _ in 0..3 + rng.below(10) {
            id += 1;
            let symbol = format!("_f{id}");
            let power = *rng.pick(if far { &[4, 5] } else { &[2, 2, 2, 4, 5][..] });
            let hidden = rng.chance(30);
            let scope = if hidden { ".private_extern" } else { ".globl" };
            writeln!(text, "{scope} {symbol}\n.p2align {power}\n{symbol}:").unwrap();
            let target = rng.pick(&data).clone();
            let spelled = spell(rng, &target, object);
            let (body, want) = if rng.chance(10) {
                let body = if arm64 {
                    "adrp x0,_imported@GOTPAGE\nldr x0,[x0,_imported@GOTPAGEOFF]\n"
                } else {
                    "movq _imported@GOTPCREL(%rip),%rax\n"
                };
                (body.to_owned(), Want::Import("_imported".to_owned(), 0))
            } else {
                function(rng, arm64, id, &target, &spelled)
            };
            writeln!(text, "{body}ret").unwrap();
            if rng.chance(25) {
                writeln!(text, ".p2align 2").unwrap();
                for region in 0..1 + rng.below(2) {
                    let (kind, name) = *rng.pick(&[(1, ""), (2, "jt8"), (3, "jt16"), (4, "jt32")]);
                    let length = 4 * (1 + rng.below(4));
                    let bytes: Vec<u8> = (0..length).map(|_| rng.next_u64() as u8).collect();
                    writeln!(
                        text,
                        ".globl _r{id}_{region}\n.alt_entry _r{id}_{region}\n_r{id}_{region}:\n\
                         .data_region {name}\n.byte {}\n.end_data_region\nnop\n.p2align 2",
                        list(&bytes)
                    )
                    .unwrap();
                    out.regions.push((format!("_r{id}_{region}"), length as u16, kind));
                }
            }
            out.functions.push(symbol.clone());
            out.facts.push(Fact { hidden, ..Fact::new(symbol, Source::Result, want, 1 << power, 0) });
        }
    }
    for (object, text) in out.sources.iter_mut().enumerate() {
        writeln!(text, ".text").unwrap();
        for branch in 0..2 + rng.below(6) {
            let name = rng.pick(&out.functions).clone();
            let to = out.facts.iter().find(|fact| fact.symbol == name).unwrap();
            let symbol = format!("_b{object}_{branch}");
            let power = *rng.pick(&[2, 2, 4, 5]);
            let jump = if arm64 { "b" } else { "jmp" };
            writeln!(text, ".globl {symbol}\n.p2align {power}\n{symbol}: {jump} {name}").unwrap();
            let fact = Fact::new(symbol.clone(), Source::Result, to.want.clone(), 1 << power, 0);
            out.functions.push(symbol);
            out.facts.push(fact);
        }
        if far || rng.chance(80) {
            writeln!(text, ".subsections_via_symbols").unwrap();
        }
    }
    out
}

/// An image, its symbols, and what its fixups make of each pointer.
struct View {
    image: Image,
    symbols: BTreeMap<String, u64>,
    pointers: BTreeMap<u64, Value>,
    base: u64,
    chained: bool,
}

impl View {
    fn new(image: Image) -> Self {
        let base = image.segment("__TEXT").unwrap().vmaddr;
        let mut symbols = image.symbols();
        symbols.retain(|_, address| *address != 0); // undefined
        let mut pointers = BTreeMap::new();
        let fixups = fixups(&image.data);
        let chained = fixups.is_some();
        if let Some(fixups) = fixups {
            for (at, pointer) in fixups.pointers {
                let value = match pointer {
                    Pointer::Rebase { target, high8, .. } => Value::Number((base + target) | (u64::from(high8) << 56)),
                    Pointer::Bind { import, addend, .. } => {
                        let import = &fixups.imports[import as usize];
                        let addend = import.addend + addend;
                        // A weak definition is bound to the image's own.
                        match symbols.get(&import.name) {
                            Some(own) => Value::Number(own.wrapping_add_signed(addend)),
                            None => Value::Import(import.name.clone(), addend),
                        }
                    }
                };
                pointers.insert(at, value);
            }
        }
        View { symbols, image, pointers, base, chained }
    }

    /// The bytes at `address`; zeros past what the file holds.
    fn read(&self, address: u64, size: usize) -> Result<Vec<u8>, String> {
        let end = address + size as u64;
        let all = segments(&self.image.data);
        let segment = all
            .iter()
            .find(|s| s.vmaddr <= address && end <= s.vmaddr + s.vmsize && s.name != "__PAGEZERO")
            .ok_or_else(|| format!("{address:#x} is not mapped"))?;
        Ok((address..end)
            .map(|at| {
                let offset = at - segment.vmaddr;
                if offset < segment.filesize { self.image.data[(segment.fileoff + offset) as usize] } else { 0 }
            })
            .collect())
    }

    fn load(&self, address: u64, width: usize) -> Result<Value, String> {
        match self.pointers.get(&address) {
            Some(value) if width == 8 => Ok(value.clone()),
            _ => Ok(Value::Number(number(&self.read(address, width)?))),
        }
    }

    fn word(&self, address: u64) -> Result<u32, String> {
        Ok(number(&self.read(address, 4)?) as u32)
    }

    /// What the function at `pc` returns, or else the address it stores to.
    fn run_x86_64(&self, mut pc: u64) -> Result<Value, String> {
        let mut code = self.read(pc, 8)?;
        while code[0] == 0xe9 {
            pc = (pc + 5).wrapping_add_signed((Le::get_at::<u32>(&code, 1) as i32).into());
            code = self.read(pc, 8)?;
        }
        let (length, width) = match code[..] {
            [0x48, 0x8d, 0x05, ..] => (7, 0),
            [0x48, 0x8b, 0x05, ..] => (7, 8),
            [0x8b, 0x05, ..] => (6, 4),
            _ => return Err(format!("unexpected code {code:02x?}")),
        };
        let displacement = Le::get_at::<u32>(&code, length - 4) as i32;
        let address = (pc + length as u64).wrapping_add_signed(displacement.into());
        if self.read(pc + length as u64, 1)? != [0xc3] {
            return Err("no return after the load".to_owned());
        }
        if width == 0 { Ok(Value::Number(address)) } else { self.load(address, width) }
    }

    fn run_arm64(&self, mut pc: u64) -> Result<Value, String> {
        let mut registers: BTreeMap<u32, Value> = BTreeMap::new();
        let mut stored = None;
        let signed = |value: u32, bits: u32| i64::from((value << (32 - bits)) as i32 >> (32 - bits));
        loop {
            let word = self.word(pc)?;
            let (rd, rn) = (word & 31, word >> 5 & 31);
            let address = |registers: &BTreeMap<u32, Value>| match registers.get(&rn) {
                Some(Value::Number(value)) => Ok(*value),
                other => Err(format!("{word:#010x} uses x{rn}, which is {other:?}")),
            };
            let scaled = |shift: u32| u64::from(word >> 10 & 0xfff) << shift;
            match word {
                0xd503_201f => {}
                0xd65f_03c0 => {
                    return stored.or_else(|| registers.remove(&0)).ok_or_else(|| "returns nothing".to_owned());
                }
                0xd61f_0200 => {
                    pc = address(&registers)?;
                    continue;
                }
                _ if word >> 26 == 0b000101 => {
                    pc = pc.wrapping_add_signed(signed(word & 0x3ff_ffff, 26) * 4);
                    continue;
                }
                _ if word & 0x1f00_0000 == 0x1000_0000 => {
                    let immediate = signed((word >> 5 & 0x7_ffff) << 2 | word >> 29 & 3, 21);
                    let page = word >> 31 != 0;
                    let from = if page { pc & !0xfff } else { pc };
                    let distance = if page { immediate << 12 } else { immediate };
                    registers.insert(rd, Value::Number(from.wrapping_add_signed(distance)));
                }
                _ if word & 0xffc0_0000 == 0x9100_0000 => {
                    let sum = address(&registers)? + scaled(0);
                    registers.insert(rd, Value::Number(sum));
                }
                // LDR (literal), 32 and 64 bits wide.
                _ if word & 0xbf00_0000 == 0x1800_0000 => {
                    let width = if word >> 30 == 0 { 4 } else { 8 };
                    let at = pc.wrapping_add_signed(signed(word >> 5 & 0x7_ffff, 19) * 4);
                    registers.insert(rd, self.load(at, width)?);
                }
                // LDR and STR with an unsigned offset, 1 to 8 bytes wide.
                _ if word & 0x3f80_0000 == 0x3900_0000 => {
                    let shift = word >> 30;
                    let at = address(&registers)? + scaled(shift);
                    if word >> 22 & 1 == 0 {
                        stored = Some(Value::Number(at));
                    } else {
                        registers.insert(rd, self.load(at, 1 << shift)?);
                    }
                }
                _ => return Err(format!("unexpected instruction {word:#010x}")),
            }
            pc += 4;
        }
    }

    /// Why `value` is not what is wanted.
    fn differs(&self, value: &Value, want: &Want) -> Result<(), String> {
        match (want, value) {
            (Want::Number(want), Value::Number(value)) if want == value => Ok(()),
            (Want::Import(name, addend), Value::Import(found, plus)) if name == found && addend == plus => Ok(()),
            (Want::Address(bytes), Value::Number(address)) => {
                let found = self.read(*address, bytes.len())?;
                if found == *bytes { Ok(()) } else { Err(format!("{address:#x} holds {found:02x?}, not {bytes:02x?}")) }
            }
            (Want::CfString(text), Value::Number(address)) => {
                let header = self.read(address + 8, 4)?;
                let length = self.read(address + 24, 8)?;
                if number(&header) != 2000 || number(&length) != text.len() as u64 / 2 - 1 {
                    return Err(format!("the string object at {address:#x} has flags {header:?}, length {length:?}"));
                }
                self.differs(&self.load(address + 16, 8)?, &Want::Address(text.clone()))
            }
            _ => Err(format!("{value:x?}, not {want:x?}")),
        }
    }

    fn check(&self, fact: &Fact, arm64: bool) -> Result<(), String> {
        let address = *self.symbols.get(&fact.symbol).ok_or("the symbol is missing")?;
        if address % fact.align != 0 {
            return Err(format!("{address:#x} is not {}-aligned", fact.align));
        }
        // Classic images name their imports in opcodes that are not read here.
        if !self.chained && matches!(fact.want, Want::Import(..)) {
            return Ok(());
        }
        let value = match fact.source {
            Source::Symbol => Value::Number(address),
            Source::Stored => self.load(address, 8)?,
            Source::Result if arm64 => self.run_arm64(address)?,
            Source::Result => self.run_x86_64(address)?,
        };
        self.differs(&value, &fact.want)
    }

    /// The entries of `LC_DATA_IN_CODE` as (address, length, kind).
    fn data_in_code(&self) -> Vec<(u64, u16, u16)> {
        let data = &self.image.data;
        let Some(command) = load_commands(data).into_iter().find(|c| c.cmd == LC_DATA_IN_CODE) else {
            return Vec::new();
        };
        let word = |at: usize| Le::get_at::<u32>(data, command.offset + at) as usize;
        data[word(8)..word(8) + word(12)]
            .as_chunks::<8>()
            .0
            .iter()
            .map(|entry| {
                let offset = u64::from(Le::get_at::<u32>(entry, 0));
                (self.base + offset, Le::get_at::<u16>(entry, 4), Le::get_at::<u16>(entry, 6))
            })
            .collect()
    }

    fn problems(&self, program: &Program, arm64: bool, reference: bool, stripped: bool) -> Vec<String> {
        let mut problems = Vec::new();
        let mut extents = Vec::new();
        for fact in &program.facts {
            let gone = stripped && fact.hidden && !self.symbols.contains_key(&fact.symbol);
            if gone || reference && fact.ours {
                continue;
            }
            if let Err(problem) = self.check(fact, arm64) {
                problems.push(format!("{fact:?}: {problem}"));
            }
            if let Some(address) = self.symbols.get(&fact.symbol).filter(|_| fact.extent != 0) {
                extents.push((*address, address + fact.extent, &fact.symbol));
            }
        }
        extents.sort();
        for pair in extents.windows(2) {
            if pair[0].1 > pair[1].0 {
                problems.push(format!("{:x?} overlaps {:x?}", pair[0], pair[1]));
            }
        }
        // The regions of the same bytes that folded code leaves are one.
        let mut regions: Vec<(u64, u16, u16)> = (program.regions.iter())
            .map(|(symbol, length, kind)| (self.symbols.get(symbol).copied().unwrap_or(0), *length, *kind))
            .collect();
        regions.sort();
        regions.dedup();
        let found = self.data_in_code();
        if found != regions {
            problems.push(format!("data in code is {found:x?}, not {regions:x?}"));
        }
        problems
    }
}

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().unwrap())
}

/// Links the program of `seed` in `links` ways, by both linkers, and gives
/// what does not hold.
fn failures(t: &LldPairs, imports: &Path, seed: u64, far: bool, links: usize) -> Vec<String> {
    let mut rng = Rng::new(seed);
    let arm64 = far || !seed.is_multiple_of(3);
    let arch = if arm64 { "arm64" } else { "x86_64" };
    let program = program(&mut rng, arm64, far);
    let objects: Vec<_> = program.sources.iter().map(|source| t.asm(arch, source)).collect();
    let mut order = program.functions.clone();
    rng.shuffle(&mut order);
    let order = t.write(&format!("order{seed}"), &(order.join("\n") + "\n"));
    let options = [
        &["-order_file", order.to_str().unwrap()][..],
        &["-dead_strip"],
        &["--icf=all"],
        &["-no_fixup_chains"],
        &["-O2"],
    ];
    let mut failures = Vec::new();
    for _ in 0..links {
        let mut flags = vec!["-dylib"];
        for option in options {
            if rng.chance(35) {
                flags.extend(option);
            }
        }
        let mut inputs: Vec<&Path> = objects.iter().map(|object| object.as_path()).collect();
        // ld64.lld has no -r, but it reads the object bald makes.
        let combined = (!far && rng.chance(30)).then(|| t.link(arch, false, &inputs, &["-r"], true).0.unwrap());
        if let Some(object) = &combined {
            inputs = vec![object];
        }
        inputs.push(imports);
        for reference in [true, false] {
            let view = View::new(t.link_ok(arch, reference, &inputs, &flags).0);
            let who = if reference { "ld64.lld" } else { "bald" };
            for problem in view.problems(&program, arm64, reference, flags.contains(&"-dead_strip")) {
                failures.push(format!("seed {seed} {arch} {who} -r={} {flags:?}: {problem}", combined.is_some()));
            }
        }
    }
    failures
}

fn imports(t: &LldPairs) -> PathBuf {
    Tbd::new("/usr/lib/libimports.dylib", "_imported, ___CFConstantStringClassReference, dyld_stub_binder")
        .version("1")
        .write(t.path("libimports.tbd"))
}

#[test]
fn linked_programs_keep_their_stated_facts() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: arm64 Mach-O tools unavailable");
    let t = LldPairs::new();
    let imports = imports(&t);
    let first = setting("BALD_MACHO_FACT_FIRST_SEED", 0);
    let seeds = first..first + setting("BALD_MACHO_FACT_SEEDS", 24);
    let failures: Vec<String> = seeds.flat_map(|seed| failures(&t, &imports, seed, false, 3)).collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The same with 128 MiB of code between functions, which branches cross
/// through thunks.
#[test]
fn programs_beyond_the_reach_of_a_branch_keep_their_stated_facts() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: arm64 Mach-O tools unavailable");
    let first = setting("BALD_MACHO_FACT_FIRST_SEED", 0);
    let mut problems = Vec::new();
    for seed in first..first + setting("BALD_MACHO_FAR_FACT_SEEDS", 3) {
        let t = LldPairs::new();
        problems.extend(failures(&t, &imports(&t), seed, true, 1));
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
