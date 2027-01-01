//! GNU's v0 base-62 arithmetic wraps at 64 bits. This fallback rewrites
//! numbers for rustc-demangle, which still validates and prints the result.
//! Identifiers and hex constants are copied verbatim; backreferences are
//! translated when a shorter integer changes a later path's byte offset.

use bald_failure::Failure;

pub fn normalize(name: &[u8]) -> Option<Vec<u8>> {
    let src = name.strip_prefix(b"_R")?;
    let mut p = Parser { src, pos: 0, out: Vec::new(), offsets: vec![None; src.len()], overflow: false };
    p.walk(Kind::Path, 0).ok()?;
    if p.src.get(p.pos).is_some_and(u8::is_ascii_uppercase) {
        p.walk(Kind::Path, 0).ok()?;
    }
    if p.pos != src.len() || !p.overflow {
        return None;
    }
    let mut out = Vec::with_capacity(p.out.len() + 2);
    out.extend_from_slice(b"_R");
    out.extend_from_slice(&p.out);
    Some(out)
}

#[derive(Clone, Copy)]
enum Kind {
    Path,
    Type,
    Const,
    Pattern,
    Trait,
    Arg,
}

struct Parser<'a> {
    src: &'a [u8],
    pos: usize,
    out: Vec<u8>,
    offsets: Vec<Option<usize>>,
    overflow: bool,
}

impl Parser<'_> {
    fn next(&mut self) -> Option<u8> {
        let byte = *self.src.get(self.pos)?;
        self.offsets[self.pos] = Some(self.out.len());
        self.out.push(byte);
        self.pos += 1;
        Some(byte)
    }

    fn eat<const BYTE: u8>(&mut self) -> bool {
        self.src.get(self.pos) == Some(&BYTE) && self.next().is_some()
    }

    fn ident(&mut self) -> Result<(), Failure> {
        self.eat::<b'u'>();
        let first =
            self.next().ok_or(Failure::Malformed)?.checked_sub(b'0').filter(|&d| d < 10).ok_or(Failure::Malformed)?;
        let mut len = usize::from(first);
        if first != 0 {
            while self.src.get(self.pos).is_some_and(u8::is_ascii_digit) {
                len = len
                    .checked_mul(10)
                    .ok_or(Failure::DoesNotFit)?
                    .checked_add(usize::from(self.next().ok_or(Failure::Malformed)? - b'0'))
                    .ok_or(Failure::DoesNotFit)?;
            }
        }
        self.eat::<b'_'>();
        self.src.get(self.pos..self.pos.checked_add(len).ok_or(Failure::DoesNotFit)?).ok_or(Failure::Malformed)?;
        for _ in 0..len {
            self.next().ok_or(Failure::Malformed)?;
        }
        Ok(())
    }

    fn number<const OPTIONAL: bool, const BACKREF: bool>(&mut self) -> Result<(), Failure> {
        let start = self.pos;
        if OPTIONAL && self.src.get(self.pos) != Some(&b's') && self.src.get(self.pos) != Some(&b'G') {
            return Ok(());
        }
        let tag = OPTIONAL.then(|| self.src[self.pos]);
        self.pos += usize::from(OPTIONAL);
        let mut value = 0u64;
        let mut digits = false;
        while *self.src.get(self.pos).ok_or(Failure::Malformed)? != b'_' {
            let d = match self.src[self.pos] {
                b @ b'0'..=b'9' => b - b'0',
                b @ b'a'..=b'z' => b - b'a' + 10,
                b @ b'A'..=b'Z' => b - b'A' + 36,
                _ => return Err(Failure::Malformed),
            };
            self.overflow |= value.checked_mul(62).and_then(|n| n.checked_add(u64::from(d))).is_none();
            value = value.wrapping_mul(62).wrapping_add(u64::from(d));
            self.pos += 1;
            digits = true;
        }
        self.pos += 1;
        for _ in 0..usize::from(digits) + usize::from(OPTIONAL) {
            self.overflow |= value == u64::MAX;
            value = value.wrapping_add(1);
        }
        if BACKREF {
            let target = usize::try_from(value).map_err(|_| Failure::DoesNotFit)?;
            if target >= start.checked_sub(1).ok_or(Failure::DoesNotFit)? {
                return Err(Failure::Malformed);
            }
            value =
                u64::try_from(*self.offsets.get(target).ok_or(Failure::Malformed)?.as_ref().ok_or(Failure::Malformed)?)
                    .map_err(|_| Failure::DoesNotFit)?;
        }
        if let Some(tag) = tag {
            if value == 0 {
                return Ok(());
            }
            self.out.push(tag);
            value -= 1;
        }
        encode(value, &mut self.out);
        Ok(())
    }

    fn optional<const TAG: u8>(&mut self) -> Result<(), Failure> {
        if self.src.get(self.pos) == Some(&TAG) { self.number::<true, false>() } else { Ok(()) }
    }

    fn list(&mut self, kind: Kind, depth: usize) -> Result<(), Failure> {
        while !self.eat::<b'E'>() {
            self.walk(kind, depth)?;
        }
        Ok(())
    }

    fn walk(&mut self, kind: Kind, depth: usize) -> Result<(), Failure> {
        if depth > 500 {
            return Err(Failure::Malformed);
        }
        let depth = depth + 1;
        match kind {
            Kind::Arg => {
                if self.eat::<b'L'>() {
                    self.number::<false, false>()
                } else if self.eat::<b'K'>() {
                    self.walk(Kind::Const, depth)
                } else {
                    self.walk(Kind::Type, depth)
                }
            }
            Kind::Trait => {
                self.walk(Kind::Path, depth)?;
                while self.eat::<b'p'>() {
                    self.ident()?;
                    let kind = if self.eat::<b'K'>() { Kind::Const } else { Kind::Type };
                    self.walk(kind, depth)?;
                }
                Ok(())
            }
            Kind::Path => match self.next().ok_or(Failure::Malformed)? {
                b'C' => {
                    self.optional::<b's'>()?;
                    self.ident()
                }
                b'N' => {
                    self.next()
                        .ok_or(Failure::Malformed)?
                        .is_ascii_alphabetic()
                        .then_some(())
                        .ok_or(Failure::Malformed)?;
                    self.walk(Kind::Path, depth)?;
                    self.optional::<b's'>()?;
                    self.ident()
                }
                tag @ (b'M' | b'X' | b'Y') => {
                    if tag != b'Y' {
                        self.optional::<b's'>()?;
                        self.walk(Kind::Path, depth)?;
                    }
                    self.walk(Kind::Type, depth)?;
                    if tag != b'M' {
                        self.walk(Kind::Path, depth)?;
                    }
                    Ok(())
                }
                b'I' => {
                    self.walk(Kind::Path, depth)?;
                    self.list(Kind::Arg, depth)
                }
                b'B' => self.number::<false, true>(),
                _ => Err(Failure::Malformed),
            },
            Kind::Type => {
                self.eat::<b'w'>();
                match self.src.get(self.pos).copied().ok_or(Failure::Malformed)? {
                    b'b' | b'c' | b'e' | b'u' | b'a' | b's' | b'l' | b'x' | b'n' | b'i' | b'h' | b't' | b'm' | b'y'
                    | b'o' | b'j' | b'f' | b'd' | b'z' | b'p' | b'v' => {
                        self.next().map(|_| ()).ok_or(Failure::Malformed)
                    }
                    b'R' | b'Q' => {
                        self.next().ok_or(Failure::Malformed)?;
                        if self.eat::<b'L'>() {
                            self.number::<false, false>()?;
                        }
                        self.walk(Kind::Type, depth)
                    }
                    b'P' | b'O' | b'S' => {
                        self.next().ok_or(Failure::Malformed)?;
                        self.walk(Kind::Type, depth)
                    }
                    b'A' => {
                        self.next().ok_or(Failure::Malformed)?;
                        self.walk(Kind::Type, depth)?;
                        self.walk(Kind::Const, depth)
                    }
                    b'T' => {
                        self.next().ok_or(Failure::Malformed)?;
                        self.list(Kind::Type, depth)
                    }
                    b'F' => {
                        self.next().ok_or(Failure::Malformed)?;
                        self.optional::<b'G'>()?;
                        self.eat::<b'U'>();
                        if self.eat::<b'K'>() && !self.eat::<b'C'>() {
                            self.ident()?;
                        }
                        self.list(Kind::Type, depth)?;
                        self.walk(Kind::Type, depth)
                    }
                    b'D' => {
                        self.next().ok_or(Failure::Malformed)?;
                        self.optional::<b'G'>()?;
                        self.list(Kind::Trait, depth)?;
                        self.eat::<b'L'>().then_some(()).ok_or(Failure::Malformed)?;
                        self.number::<false, false>()
                    }
                    b'W' => {
                        self.next().ok_or(Failure::Malformed)?;
                        self.walk(Kind::Type, depth)?;
                        self.walk(Kind::Pattern, depth)
                    }
                    _ => self.walk(Kind::Path, depth),
                }
            }
            Kind::Pattern => match self.next().ok_or(Failure::Malformed)? {
                b'R' => {
                    self.walk(Kind::Const, depth)?;
                    self.walk(Kind::Const, depth)
                }
                b'O' => self.list(Kind::Pattern, depth),
                b'N' => Ok(()),
                _ => Err(Failure::Malformed),
            },
            Kind::Const => match self.next().ok_or(Failure::Malformed)? {
                b'p' => Ok(()),
                b'h' | b't' | b'm' | b'y' | b'o' | b'j' | b'a' | b's' | b'l' | b'x' | b'n' | b'i' | b'b' | b'c'
                | b'e' => {
                    self.eat::<b'n'>();
                    while self.src.get(self.pos).is_some_and(u8::is_ascii_hexdigit) {
                        self.next().ok_or(Failure::Malformed)?;
                    }
                    self.eat::<b'_'>().then_some(()).ok_or(Failure::Malformed)
                }
                b'R' | b'Q' => self.walk(Kind::Const, depth),
                b'A' | b'T' => self.list(Kind::Const, depth),
                b'V' => {
                    self.walk(Kind::Path, depth)?;
                    match self.next().ok_or(Failure::Malformed)? {
                        b'U' => Ok(()),
                        b'T' => self.list(Kind::Const, depth),
                        b'S' => {
                            while !self.eat::<b'E'>() {
                                self.optional::<b's'>()?;
                                self.ident()?;
                                self.walk(Kind::Const, depth)?;
                            }
                            Ok(())
                        }
                        _ => Err(Failure::Malformed),
                    }
                }
                b'B' => self.number::<false, true>(),
                _ => Err(Failure::Malformed),
            },
        }
    }
}

fn encode(mut value: u64, out: &mut Vec<u8>) {
    if value != 0 {
        value -= 1;
        let mut digits = [0; 11];
        let mut pos = digits.len();
        loop {
            pos -= 1;
            digits[pos] = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"[(value % 62) as usize];
            value /= 62;
            if value == 0 {
                break;
            }
        }
        out.extend_from_slice(&digits[pos..]);
    }
    out.push(b'_');
}
