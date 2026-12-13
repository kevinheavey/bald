//! LLVM bitstream envelope and module symbol declarations. Use the published
//! LLVMBitCodes.h block IDs and IRSymtab.h v3 storage format. The compiler
//! is trusted for function bodies, optimizations and generated machine code.
#![forbid(unsafe_code)]

pub mod archive;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Full,
    Thin,
    PostImport,
}

type Result<T> = std::result::Result<T, &'static str>;

struct Bits<'a> {
    data: &'a [u8],
    at: usize,
}

impl<'a> Bits<'a> {
    fn take(&mut self, n: usize) -> Result<u32> {
        let mut v = 0;
        for i in 0..n {
            let byte = *self.data.get(self.at / 8).ok_or("short bitstream")?;
            v |= u32::from(byte >> (self.at % 8) & 1) << i;
            self.at += 1;
        }
        Ok(v)
    }

    fn expect(&mut self, n: usize, value: u32) -> Result<()> {
        if self.take(n)? == value { Ok(()) } else { Err("unsupported bitcode encoding") }
    }

    fn vbr(&mut self, n: usize) -> Result<usize> {
        let mut result = 0u64;
        for shift in (0..32).step_by(n - 1) {
            let v = self.take(n)?;
            let flag = 1 << (n - 1);
            result |= u64::from(v & (flag - 1)) << shift;
            if v & flag == 0 && result <= u64::from(u32::MAX) {
                return Ok(result as usize);
            }
        }
        Err("overflowing bitcode operand")
    }

    fn align(&mut self) -> Result<()> {
        self.expect((32 - self.at % 32) % 32, 0)
    }

    fn bytes(&mut self, n: usize) -> Result<&'a [u8]> {
        let at = self.at / 8;
        let s = self.data.get(at..).and_then(|b| b.get(..n)).ok_or("truncated bitcode block")?;
        self.at = (at + n) * 8;
        Ok(s)
    }

    fn subblock(&mut self) -> Result<(usize, usize, Bits<'a>)> {
        let id = self.vbr(8)?;
        let width = self.vbr(4)?;
        self.align()?;
        let words = self.take(32)? as usize;
        let data = self.bytes(words.checked_mul(4).ok_or("block size overflow")?)?;
        Ok((id, width, Bits { data, at: 0 }))
    }

    fn top(&mut self, id: usize, width: usize) -> Result<Bits<'a>> {
        self.expect(2, 1)?; // ENTER_SUBBLOCK
        let (actual, bits, block) = self.subblock()?;
        if actual != id || bits != width {
            return Err("unexpected bitcode top-level block");
        }
        Ok(block)
    }

    fn end(&mut self) -> Result<()> {
        self.align()?;
        if self.at / 8 == self.data.len() { Ok(()) } else { Err("trailing bitcode records") }
    }

    // One literal opcode 1 plus blob abbreviation, one record and END_BLOCK.
    fn blob(mut self) -> Result<&'a [u8]> {
        self.expect(3, 2)?;
        self.expect(5, 2)?;
        self.expect(1, 1)?;
        self.expect(8, 1)?;
        self.expect(1, 0)?;
        self.expect(3, 5)?;
        self.expect(3, 4)?;
        let size = self.vbr(6)?;
        self.align()?;
        let bytes = self.bytes(size)?;
        self.align()?;
        self.expect(3, 0)?;
        self.end()?;
        Ok(bytes)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binding {
    Undefined,
    /// Available externally in ThinLTO's post-import module. Never
    /// eligible to supply a definition in the native link.
    Imported,
    Strong,
    Weak,
}

pub struct Module<'a> {
    pub producer: &'a [u8],
    pub source: &'a [u8],
    pub triple: &'a [u8],
    pub symbols: Vec<(&'a str, Binding)>,
}

struct Function {
    name: (usize, usize),
    binding: Binding,
}

// The narrow module grammar admits direct functions and the usual
// SOURCE_FILENAME and VSTOFFSET abbreviations. Skip nested compiler data
// by declared length. Never search for summary IDs in opaque data.
fn functions(mut b: Bits<'_>, stage: Stage, source: &[u8], triple: &[u8]) -> Result<Vec<Function>> {
    let mut have_source = false;
    let mut have_triple = false;
    let mut version = false;
    let mut filename = None;
    let mut vst = false;
    let mut summary = false;
    let mut funcs = Vec::new();
    loop {
        match b.take(3)? {
            0 => {
                b.end()?;
                break;
            }
            1 => {
                let (id, _, _) = b.subblock()?;
                if matches!(id, 20 | 24) {
                    if summary || stage == Stage::PostImport || (id == 20) != (stage == Stage::Thin) {
                        return Err("wrong or duplicate LTO summary");
                    }
                    summary = true;
                }
            }
            2 if filename.is_none() => {
                // DEFINE_ABBREV [literal 16, array of Char6 or Fixed].
                b.expect(5, 3)?;
                b.expect(1, 1)?;
                b.expect(8, 16)?;
                b.expect(1, 0)?;
                b.expect(3, 3)?;
                b.expect(1, 0)?;
                filename = Some(match b.take(3)? {
                    4 => 6,
                    1 => match b.vbr(5)? {
                        n @ (7 | 8) => n,
                        _ => return Err("source filename width"),
                    },
                    _ => return Err("source filename encoding"),
                });
            }
            2 if !vst => {
                b.expect(5, 2)?;
                b.expect(1, 1)?;
                b.expect(8, 13)?;
                b.expect(1, 0)?;
                b.expect(3, 1)?;
                if b.vbr(5)? != 32 {
                    return Err("value symbol table offset width");
                }
                vst = true;
            }
            3 => {
                let record = b.vbr(6)?;
                let n = b.vbr(6)?;
                if record == 2 {
                    if have_triple || n != triple.len() {
                        return Err("target triple length");
                    }
                    for &c in triple {
                        if b.vbr(6)? != usize::from(c) {
                            return Err("inconsistent LLVM target triple");
                        }
                    }
                    have_triple = true;
                    continue;
                }
                let mut prefix = [0; 19];
                for i in 0..n {
                    let v = b.vbr(6)?;
                    if let Some(slot) = prefix.get_mut(i) {
                        *slot = v;
                    }
                }
                match record {
                    1 if !version && n == 1 && prefix[0] == 2 => version = true,
                    3 | 17 => {} // Data layout and module hash.
                    // Ordinary C convention, no explicit section, hidden
                    // visibility, DLL storage class, COMDAT or address space.
                    8 if n >= 19 && [3, 8, 9, 13, 14, 18].into_iter().all(|i| prefix[i] == 0) => {
                        let binding = match (prefix[4], prefix[5]) {
                            (0, 0) => Binding::Strong,
                            (0, 16) => Binding::Weak,
                            (1, 0) => Binding::Undefined,
                            (0, 12) if stage == Stage::PostImport => Binding::Imported,
                            _ => return Err("function linkage"),
                        };
                        funcs.push(Function { name: (prefix[0], prefix[1]), binding });
                    }
                    _ => return Err("module record outside direct function profile"),
                }
            }
            4 => {
                let width = filename.ok_or("missing filename abbreviation")?;
                if have_source || b.vbr(6)? != source.len() {
                    return Err("source filename length");
                }
                for &c in source {
                    let v = b.take(width)? as u8;
                    let actual = if width == 6 {
                        b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._"[usize::from(v)]
                    } else {
                        v
                    };
                    if actual != c {
                        return Err("inconsistent source filename");
                    }
                }
                have_source = true;
            }
            5 if vst => {
                b.take(32)?;
            }
            _ => return Err("unsupported module abbreviation"),
        }
    }
    if !version || !have_triple || !have_source {
        return Err("missing module identity");
    }
    if stage != Stage::PostImport && (!summary || funcs.is_empty()) {
        return Err("missing summary or functions");
    }
    Ok(funcs)
}

fn word(bytes: &[u8], at: usize) -> Result<usize> {
    let part = bytes.get(at..at + 4).ok_or("short LLVM symbol table")?;
    Ok(u32::from_le_bytes(part.try_into().unwrap()) as usize)
}

/// The saved post-import bitcode carries no summary. Accept it only
/// at that explicit stage, never as an ordinary plugin input.
pub fn read(bytes: &[u8], stage: Stage) -> Result<Module<'_>> {
    let data = bytes.strip_prefix(b"BC\xc0\xde").ok_or("expected raw LLVM bitcode")?;
    let mut b = Bits { data, at: 0 };
    b.top(13, 5)?; // Identification.
    let module = b.top(8, 3)?;
    let table = b.top(25, 3)?.blob()?;
    let names = b.top(23, 3)?.blob()?;
    b.end()?;
    let w = |at| word(table, at);
    let name = |at| Ok::<_, &'static str>((w(at)?, w(at + 4)?));
    let string = |at| {
        let (start, len) = name(at)?;
        names.get(start..).and_then(|b| b.get(..len)).ok_or("invalid LLVM string")
    };
    let source = string(52)?;
    let triple = string(44)?;
    if source.is_empty() || source.contains(&0) {
        return Err("missing source filename");
    }
    let funcs = functions(module, stage, source, triple)?;
    let count = funcs.len();
    // Exactly one module. No COMDATs, uncommon records, linker
    // directives or dependent libraries. The table must be contiguous.
    if w(0)? != 3
        || name(12)? != (76, 1)
        || name(20)? != (88, 0)
        || name(28)? != (88, count)
        || name(36)? != (table.len(), 0)
        || !matches!(triple, b"x86_64-pc-linux-gnu" | b"x86_64-unknown-linux-gnu")
        || !string(60)?.is_empty()
        || name(68)? != (table.len(), 0)
        || name(76)? != (0, count)
        || w(84)? != 0
        || table.len() != 88 + 24 * count
    {
        return Err("expected LLVM v3 single-module function symbol table");
    }
    let producer = string(4)?;
    if producer.is_empty() {
        return Err("missing LLVM producer");
    };
    let mut symbols = Vec::new();
    for (i, function) in funcs.into_iter().enumerate() {
        let at = 88 + i * 24;
        let symbol = std::str::from_utf8(string(at)?).map_err(|_| "non-UTF8 symbol")?;
        if symbol.is_empty()
            || !symbol.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || name(at)? != function.name
            || name(at + 8)? != function.name
            || w(at + 16)? != u32::MAX as usize
        {
            return Err("unsupported or inconsistent function name");
        }
        // Executable, global, default visibility. Cross-check LLVM's
        // undefined and weak flags against the module declarations.
        let flags = match function.binding {
            Binding::Strong => 0x2400,
            Binding::Undefined | Binding::Imported => 0x2408,
            Binding::Weak => 0x2410,
        };
        if w(at + 20)? != flags {
            return Err("unsupported or inconsistent function flags");
        }
        symbols.push((symbol, function.binding));
    }
    Ok(Module { producer, source, triple, symbols })
}
