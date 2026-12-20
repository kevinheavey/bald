//! Compare selection before the main parser consumes any words.
use bald_args_pe_gnu::ParserDriver;
use bald_driver_options::scan::Options;
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines().map(Result::unwrap) {
        let mut fields = line.split('\t');
        let program = fields.next().unwrap();
        let front = fields.next().unwrap() == "1";
        let env = fields.next().filter(|s| !s.is_empty());
        let words: Vec<_> = fields.collect();
        let d = ParserDriver::select(Some(program.as_ref()), &words, front, env);
        print!(
            "{:?} {} {} {} {:?} {}",
            d.grammar(),
            d.is_pe(),
            d.lld_semantics(),
            d.elf_lld_syntax(),
            d.script_search(),
            d.gnu_pe_i386().map_or_else(|| "-".to_owned(), |x| x.to_string())
        );
        let mut rest = words.as_slice();
        for (head, values) in Options::new(&words, d.grammar()) {
            assert_eq!(rest[0], head);
            assert_eq!(&rest[1..=values.len()], values);
            rest = &rest[values.len() + 1..];
            print!(" {}", values.len());
        }
        assert!(rest.is_empty() || rest[0] == "--");
        println!();
    }
}
