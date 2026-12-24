//! What PE adds to the generated sources: calls into DLLs, exports and the
//! start-up code.

use std::collections::BTreeSet;

/// The entry point and what a C runtime would provide.
pub(crate) const RUNTIME: &str = include_str!("runtime.c");

/// The imports units call:
/// (DLL, name, declared `__declspec(dllimport)`, delay-loaded).
const IMPORTS: &[(&str, &str, bool)] = &[
    ("fuzzk", "fuzz_k1", false),
    ("fuzzk", "fuzz_k2", false),
    ("fuzzk", "fuzz_k3", false),
    ("fuzzk", "fuzz_i1", true),
    ("fuzzk", "fuzz_i2", true),
    ("fuzzn", "fuzz_n1", false),
    ("fuzzn", "fuzz_n2", false),
    ("fuzzn", "fuzz_m1", true),
    ("fuzzd", "fuzz_d1", false),
    ("fuzzd", "fuzz_d2", false),
    ("fuzzd", "fuzz_d3", false),
];

pub(crate) const LIBRARIES: [&str; 3] = ["fuzzk", "fuzzn", "fuzzd"];
/// The library that is loaded at the first call into it.
pub(crate) const DELAYED: &str = "fuzzd";

/// Data that MinGW programs read from a DLL as if it were their own.
const DATA: [&str; 2] = ["fuzz_v1", "fuzz_v2"];

/// A DLL whose functions tell themselves apart.
pub(crate) fn library_source(dll: &str) -> String {
    let functions = IMPORTS.iter().enumerate().filter(|(_, import)| import.0 == dll);
    let data = DATA.iter().filter(|_| dll == "fuzzk");
    let data: String = data.map(|name| format!("__declspec(dllexport) unsigned {name} = {}u;\n", name.len())).collect();
    functions
        .map(|(index, (_, name, _))| {
            format!("__declspec(dllexport) unsigned {name}(unsigned a) {{ return a * 3u + {index}u; }}\n")
        })
        .collect::<String>()
        + &data
}

fn hash_of(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, b| (hash ^ u64::from(b)).wrapping_mul(0x100_0000_01b3))
}

/// A unit's source with import calls: each function picks none, one or two
/// by a hash of its name, and one body in sixteen by its whole text. An edit
/// that changes what a unit imports mostly gets a full link, so if each edit
/// of a body did, a history would hardly patch.
pub(crate) fn with_imports(source: &str, gnu: bool) -> String {
    let mut declarations = BTreeSet::new();
    let mut body = String::new();
    let mut function = String::new();
    for line in source.lines() {
        if line.contains("__attribute__((noinline))") {
            function.clear();
        }
        function.push_str(line);
        if line.trim() == "a += fuzz_walk();" {
            let mut hash = hash_of(&function);
            if hash >> 60 != 0 {
                hash = hash_of(function.split("unsigned ").nth(1).unwrap_or_default());
            }
            let picks: &[usize] = match hash % 10 {
                0..=3 => &[],
                4 => &[(hash >> 8) as usize % 3],
                5 => &[3 + (hash >> 8) as usize % 2],
                6 => &[5 + (hash >> 8) as usize % 3],
                7 => &[8 + (hash >> 8) as usize % 3],
                _ => &[(hash >> 8) as usize % 3, 8 + (hash >> 16) as usize % 3],
            };
            for &pick in picks {
                let (_, name, dllimport) = IMPORTS[pick];
                let attribute = if dllimport { "__declspec(dllimport) " } else { "" };
                declarations.insert(format!("{attribute}unsigned {name}(unsigned);\n"));
                body.push_str(&format!("  a += {name}(a);\n"));
            }
            // A type of its own, which moves to another unit with it.
            let name = function.split("unsigned ").nth(1).unwrap_or_default().split('(').next().unwrap_or_default();
            if hash_of(name).is_multiple_of(2) {
                body.push_str(&format!(
                    "  struct fuzz_t_{name} {{ unsigned first, second; }};\n  \
                     volatile struct fuzz_t_{name} kept = {{ a, a + 1u }};\n  a = kept.first + kept.second;\n"
                ));
            }
            if gnu {
                // Through code, or through a word that names the data.
                let name = DATA[(hash >> 24) as usize % DATA.len()];
                let read = match (hash >> 32) % 6 {
                    0 => format!("  a += {name};\n"),
                    1 => format!("  static unsigned *volatile held = &{name};\n  a += *held;\n"),
                    _ => String::new(),
                };
                if !read.is_empty() {
                    declarations.insert(format!("extern unsigned {name};\n"));
                }
                body.push_str(&read);
            }
        }
        body.push_str(line);
        body.push('\n');
    }
    declarations.into_iter().collect::<String>() + &body
}

/// Export what the generator calls protected, a visibility PE lacks. In
/// lld-link's directives a name has the `prefix` that symbols have.
pub(crate) fn with_exports(source: &str, gnu: bool, prefix: &str) -> String {
    const PROTECTED: &str = "__attribute__((visibility(\"protected\"))) ";
    let mut text = String::new();
    let mut exports = String::new();
    for line in source.lines() {
        // (No other image can read thread-local data by its export.)
        if line.contains(PROTECTED)
            && !line.contains("__thread ")
            && let Some(at) = line.find(" unsigned ").or_else(|| line.starts_with("unsigned ").then_some(0))
        {
            let declared = line[at..].trim_start().trim_start_matches("unsigned ");
            let name: String = declared.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
            let data = if declared[name.len()..].starts_with('[') { ",data" } else { "" };
            let directive = if gnu {
                format!(
                    "__asm__(\".section .drectve,\\\"yn\\\"\\n.ascii \\\" -export:{name}{data}\\\"\\n.text\\n\");\n"
                )
            } else {
                format!("#pragma comment(linker, \"/export:{prefix}{name}{data}\")\n")
            };
            exports.push_str(&directive);
        }
        text.push_str(&line.replace(PROTECTED, ""));
        text.push('\n');
    }
    text + &exports
}

/// A resource script's entry for a unit: by number or by name, and of a size
/// of its own.
pub(crate) fn resource(unit: u32) -> String {
    let name = if unit.is_multiple_of(3) { format!("unit{unit}") } else { unit.to_string() };
    format!("{name} RCDATA\nBEGIN\n  {unit}L, \"{}\"\nEND\n", "r".repeat(unit as usize % 13))
}
