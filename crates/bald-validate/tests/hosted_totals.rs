//! Run a small C++ utility through startup, stream I/O, tree updates,
//! vector growth and exception handling in both standard and user code.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_elf::parse_pie;

const SOURCE: &str = r#"
#include <iostream>
#include <map>
#include <string>
#include <stdexcept>
#include <vector>

using Totals = std::map<std::string, long>;
static void update(Totals& totals, const std::string& line) {
    auto split = line.find(':');
    if (split == std::string::npos) throw std::invalid_argument("separator");
    totals[line.substr(0, split)] += std::stol(line.substr(split+1));
}
int main() {
    Totals totals;
    std::vector<std::string> errors;
    for (std::string line; std::getline(std::cin,line);) {
        try {
            update(totals, line);
        } catch (const std::exception& e) {
            errors.push_back(line);
        }
    }
    for (auto& [item, value] : totals) std::cout << item << ' ' << value << '\n';
    for (auto& line : errors) std::cout << "rejected " << line << '\n';
}
"#;

#[test]
#[ignore = "requires g++, libstdc++ 14, glibc IFUNCs, Bald and the link_snapshot example"]
fn gcc_iostream_copies_and_declaration_only_import() {
    check("g++", false);
}

#[test]
#[ignore = "requires clang++, libstdc++ 14, glibc IFUNCs, Bald and the link_snapshot example"]
fn clang_gc_localizes_hidden_terminate_and_discards_unused_declaration() {
    check("clang++", true);
}

fn check(compiler: &str, gc: bool) {
    let mut args = vec!["-pie", "-Wl,--build-id=0x1234abcd"];
    if gc {
        args.extend(["-fPIC", "-Wl,--gc-sections"]);
    }
    let saved = hosted::link_with_input(
        compiler,
        "bfd",
        SOURCE,
        &args,
        b"apples:12\npears:7\napples:-4\nplums:many\ninvalid\n",
        b"apples 8\npears 7\nrejected plums:many\nrejected invalid\n",
    );
    let report = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(report.fields > 0 && report.dynamic_fields > 0 && report.frames > 0);
    let image = parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| *image.sections.iter().find(|s| s.name == name).unwrap();
    let rows = section(b".dynsym");
    let names = section(b".dynstr");
    let index = |name: &[u8]| {
        rows.data.as_chunks::<24>().0.iter().position(|row| {
            let at = u32::from_le_bytes(row[..4].try_into().unwrap()) as usize;
            names.data[at..].split(|&b| b == 0).next() == Some(name)
        })
    };
    let reject = |bad: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, bad).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "{err}");
    };

    // The dependency defines an IFUNC. The executable imports its selected
    // function, without claiming to know which implementation will run.
    let libc = saved.invocation.inputs.iter().find(|i| i.path.ends_with("libc.so.6")).unwrap();
    let library = bald_validate_provider::read(&libc.bytes).unwrap();
    let definition = library.lookup(b"memcpy", None).unwrap();
    assert_eq!(definition.symbol.kind, 10);
    let info = rows.offset as usize + 24 * index(b"memcpy").unwrap() + 4;
    assert_eq!(saved.image[info] & 15, 2);
    let mut bad = saved.image.clone();
    bad[info] = bad[info] & 0xf0 | 10;
    reject(&bad, "client symbol metadata");

    // The libstdc++ header declares a strong symbol with no relocations.
    // It pins GLIBCXX_3.4.32 only when section GC is off.
    let startup = index(b"_ZSt21ios_base_library_initv");
    assert_eq!(startup.is_none(), gc);
    let mut bad = saved.image.clone();
    if let Some(row) = startup {
        let version = section(b".gnu.version").offset as usize + row * 2;
        bad[version..version + 2].copy_from_slice(&1u16.to_le_bytes());
        reject(&bad, "version");
    } else {
        let row = image.symbols.iter().position(|s| s.name == b"__clang_call_terminate").unwrap();
        assert_eq!((image.symbols[row].bind, image.symbols[row].vis), (0, 0));
        bad[section(b".symtab").offset as usize + row * 24 + 5] = 2;
        reject(&bad, "wrong output definition");
    }
}
