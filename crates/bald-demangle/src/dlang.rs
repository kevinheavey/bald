use bald_failure::Failure;

/// A name with more bytes of identifiers than this is left as it is. The Itanium demangler has the same limit.
const MAX_OUTPUT: usize = 1 << 20;
/// A name read so far, without the words that go in front of it.
#[derive(Default)]
struct Output {
    text: String,
    /// In reverse.
    front: Vec<&'static str>,
}
pub(super) fn demangle(input: &[u8]) -> Option<String> {
    if input == b"_Dmain" {
        return Some("D main".into());
    }
    let mut p = Parser { input, at: 2 };
    let mut output = Output::default();
    loop {
        while p.peek() == b'0' {
            p.at += 1;
        }
        if !output.text.is_empty() || !output.front.is_empty() {
            output.text.push('.');
        }
        p.identifier(&mut output, 0).ok()?;
        if p.peek().is_ascii_digit() || p.symbol_ref() {
            continue;
        }
        break;
    }
    if p.peek() == b'Z' {
        p.at += 1;
    } else {
        output.front.push(p.ty(input.len())?);
    }
    let Output { text, front } = output;
    let text = if front.is_empty() { text } else { front.into_iter().rev().chain([text.as_str()]).collect() };
    (p.at == input.len() && !text.is_empty()).then_some(text)
}
struct Parser<'a> {
    input: &'a [u8],
    at: usize,
}
impl Parser<'_> {
    fn peek(&self) -> u8 {
        self.input.get(self.at).copied().unwrap_or(0)
    }
    fn number(&mut self) -> Option<usize> {
        let start = self.at;
        let mut n = 0u32;
        while self.peek().is_ascii_digit() {
            n = n.checked_mul(10)?.checked_add(u32::from(self.peek() - b'0'))?;
            self.at += 1;
        }
        (self.at != start && self.at < self.input.len()).then_some(n as usize)
    }
    fn backref(&mut self) -> Option<usize> {
        if self.peek() != b'Q' {
            return None;
        }
        let origin = self.at;
        self.at += 1;
        let mut n = 0usize;
        loop {
            let b = self.peek();
            self.at += 1;
            n = n.checked_mul(26)?;
            if b.is_ascii_lowercase() {
                n = n.checked_add(usize::from(b - b'a'))?;
                return (n != 0).then(|| origin.checked_sub(n)).flatten();
            }
            if !b.is_ascii_uppercase() {
                return None;
            }
            n = n.checked_add(usize::from(b - b'A'))?;
        }
    }
    fn symbol_ref(&self) -> bool {
        let mut copy = Self { input: self.input, at: self.at };
        copy.backref().is_some_and(|at| self.input[at].is_ascii_digit())
    }
    fn identifier(&mut self, out: &mut Output, depth: usize) -> Result<(), Failure> {
        if depth >= 128 {
            return Err(Failure::Malformed);
        }
        if self.peek() == b'Q' {
            let at = self.backref().ok_or(Failure::Malformed)?;
            return Self { input: self.input, at }.lname(out);
        }
        let len = self.number().ok_or(Failure::Malformed)?;
        let name =
            self.input.get(self.at..self.at.checked_add(len).ok_or(Failure::DoesNotFit)?).ok_or(Failure::Malformed)?;
        if len == 0 {
            return Err(Failure::Malformed);
        }
        if name.starts_with(b"__S") && len >= 4 && name[3..].iter().all(u8::is_ascii_digit) {
            self.at += len;
            return self.identifier(out, depth + 1);
        }
        self.print_name(out, len)
    }
    fn lname(&mut self, out: &mut Output) -> Result<(), Failure> {
        let len = self.number().ok_or(Failure::Malformed)?;
        if len == 0 {
            return Err(Failure::Malformed);
        }
        self.print_name(out, len)
    }
    fn print_name(&mut self, out: &mut Output, len: usize) -> Result<(), Failure> {
        let name =
            self.input.get(self.at..self.at.checked_add(len).ok_or(Failure::DoesNotFit)?).ok_or(Failure::Malformed)?;
        let special = match (name, self.input.get(self.at + len)) {
            (b"__init", Some(b'Z')) => Some("initializer for "),
            (b"__vtbl", Some(b'Z')) => Some("vtable for "),
            (b"__Class", Some(b'Z')) => Some("ClassInfo for "),
            (b"__Interface", Some(b'Z')) => Some("Interface for "),
            (b"__ModuleInfo", Some(b'Z')) => Some("ModuleInfo for "),
            _ => None,
        };
        if let Some(prefix) = special {
            out.text.pop();
            out.front.push(prefix);
        } else {
            // Back references can repeat one long name.
            if out.text.len() + len > MAX_OUTPUT {
                return Err(Failure::Malformed);
            }
            out.text.push_str(std::str::from_utf8(name).map_err(|_| Failure::Malformed)?);
        }
        self.at += len;
        Ok(())
    }
    /// A type, or a chain of back references to one, each of which has to lead to an earlier place.
    fn ty(&mut self, mut last: usize) -> Option<&'static str> {
        let mut end = None;
        loop {
            let scalar = match self.peek() {
                b'a' => "char ",
                b'b' => "bool ",
                b'c' => "creal ",
                b'd' => "double ",
                b'e' => "real ",
                b'f' => "float ",
                b'g' => "byte ",
                b'h' => "ubyte ",
                b'i' => "int ",
                b'j' => "ireal ",
                b'k' => "uint ",
                b'l' => "long ",
                b'm' => "ulong ",
                b'n' => "",
                b'o' => "ifloat ",
                b'p' => "idouble ",
                b'q' => "cfloat ",
                b'r' => "cdouble ",
                b's' => "short ",
                b't' => "ushort ",
                b'u' => "wchar ",
                b'v' => "void ",
                b'w' => "dchar ",
                _ if self.at >= last => return None,
                _ => {
                    last = self.at;
                    let target = self.backref()?;
                    end.get_or_insert(self.at);
                    self.at = target;
                    continue;
                }
            };
            self.at = end.unwrap_or(self.at + 1);
            return Some(scalar);
        }
    }
}
