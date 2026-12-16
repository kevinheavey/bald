use bald_script_env::{BaseEnv, SectionRef};
use bald_script_expr::eval::{SymbolSection, eval_in};
use bald_script_parse::parse_expression_for;
use std::io::{self, BufRead};

struct Probe(bool);

impl BaseEnv for Probe {
    fn lld(&self) -> bool {
        self.0
    }
    fn dot(&self) -> u64 {
        0x4068
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        match name {
            b".data" => Some((0x4000, 128)),
            b".text" => Some((0x2000, 255)),
            _ => None,
        }
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        match name {
            b"foo" => Some(0x4017),
            b"bar" => Some(0x2033),
            b"constant" => Some(14),
            _ => None,
        }
    }
    fn symbol_section(&self, name: &[u8]) -> Option<SectionRef> {
        match name {
            b"foo" => Some(".data".into()),
            b"bar" => Some(".text".into()),
            _ => None,
        }
    }
    fn headers_size(&self) -> u64 {
        456
    }
    fn max_page_size(&self) -> u64 {
        4096
    }
    fn common_page_size(&self) -> u64 {
        4096
    }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        for lld in [false, true] {
            let expr = parse_expression_for(&line, lld);
            for scope in [None, Some(".data")] {
                let result = expr.as_ref().ok().and_then(|e| eval_in(e, &Probe(lld), scope).ok());
                let owner = match &result {
                    None => "err",
                    Some((_, SymbolSection::Absolute | SymbolSection::Dot)) => "-",
                    Some((
                        _,
                        SymbolSection::Section(SectionRef::Name(k)) | SymbolSection::BodyDot(SectionRef::Name(k)),
                    )) => std::str::from_utf8(k.as_bytes()).unwrap(),
                    _ => panic!("unexpected owner"),
                };
                println!(
                    "{} {} {} {} {}",
                    u8::from(lld),
                    u8::from(scope.is_some()),
                    result.as_ref().map_or(0, |x| x.0),
                    owner,
                    line
                );
            }
        }
    }
}
