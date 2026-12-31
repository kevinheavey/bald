//! Exercise the entire Microsoft operator code alphabet, empty names and
//! unassigned slots. Print byte values so even control codes are unambiguous.
use bald_msvc_syntax::operator;

fn main() {
    for prefix in ["", "_", "__", "___"] {
        for byte in 0u8..=127 {
            let mut code = String::from(prefix);
            code.push(char::from(byte));
            println!("{} {} {:?}", prefix.len(), byte, operator(&code));
        }
    }
    for code in ["", "_", "__", "1A", "a_b", "é", "_中", "__𐀀"] {
        println!("{} {:?}", code, operator(code));
    }
}
