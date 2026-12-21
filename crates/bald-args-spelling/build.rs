use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn main() {
    // tests/parsed_options.rs scans the parsers' sources and keeps this current.
    let parsed_file = Path::new("src/parsed-options.txt");
    println!("cargo:rerun-if-changed={}", parsed_file.display());
    let mut names = BTreeSet::new();
    let mut single = BTreeSet::new();
    for line in std::fs::read_to_string(parsed_file).unwrap().lines().filter(|line| !line.starts_with('#')) {
        match line.split_once(' ') {
            Some(("long", name)) => names.insert(name.to_owned()),
            Some(("single", name)) => single.insert(name.to_owned()),
            _ => panic!("malformed line in {}: {line}", parsed_file.display()),
        };
    }
    let option_file = Path::new("src/gnu-options.txt");
    println!("cargo:rerun-if-changed={}", option_file.display());
    let options = std::fs::read_to_string(option_file).unwrap();
    let mut exact = BTreeSet::new();
    let mut required = BTreeSet::new();
    let single_patterns = single.iter().map(|name| format!("{name:?}")).collect::<Vec<_>>().join(" | ");
    let parsed = by_length("parsed_long_option", &names);
    // Integer slices into one blob avoid hundreds of PIE loader relocations.
    let mut option_names = String::new();
    let mut identities = BTreeMap::new();
    // Specialize joined -m recognition to the relevant part of the same catalogs.
    let mut m_spellings: BTreeSet<_> = single.iter().map(String::as_str).filter(|name| name.starts_with('m')).collect();
    let options = options
        .lines()
        .filter(|line| !line.starts_with('#'))
        .filter_map(|line| line.split_once(' '))
        .map(|(name, identity)| {
            exact.insert(name.to_owned());
            if identity.contains("@required_argument:") {
                required.insert(name.to_owned());
            }
            // A GNU long-only abbreviation can take precedence over joined -mNAME.
            if name.starts_with('m') && identity.starts_with("regular@") {
                m_spellings.extend((2..=name.len()).map(|end| &name[..end]));
            }
            let start = u16::try_from(option_names.len()).expect("GNU option blob exceeds u16");
            let len = u8::try_from(name.len()).expect("GNU option name exceeds u8");
            option_names.push_str(name);
            let next = u16::try_from(identities.len() * 2).expect("too many GNU option identities")
                | u16::from(identity.starts_with("two@"));
            let identity = *identities.entry(identity).or_insert(next);
            format!("({start},{len},{identity})")
        })
        .collect::<Vec<_>>()
        .join(",");
    let exact = by_length("exact_gnu_long_option", &exact);
    let required = by_length("gnu_required_option", &required);
    let m_spellings = m_spellings.iter().map(|name| format!("{name:?}")).collect::<Vec<_>>().join(" | ");
    let m_long = names
        .iter()
        .filter(|name| name.starts_with('m'))
        .map(|name| format!("{name:?}"))
        .collect::<Vec<_>>()
        .join(" | ");
    let output = Path::new(&std::env::var_os("OUT_DIR").unwrap()).to_path_buf();
    std::fs::write(
        output.join("long_options.rs"),
        format!("{parsed}\n{exact}\n{required}\nfn m_single_or_prefix(name: &str) -> bool {{ matches!(name, {m_spellings}) }}\nfn m_long(name: &str) -> bool {{ matches!(name, {m_long}) }}\n"),
    )
    .unwrap();
    std::fs::write(output.join("driver_options.rs"),
        format!("fn parsed_single_option(name: &str) -> bool {{ matches!(name, {single_patterns}) }}\nconst GNU_LONG_OPTIONS: &[(u16, u8, u16)] = &[{options}];\nconst GNU_OPTION_NAMES: &str = {option_names:?};\n")).unwrap();
}

// Every lookup compares only names of the right byte length. Keep
// individual match expressions small enough to translate independently.
fn by_length(function: &str, names: &BTreeSet<String>) -> String {
    let mut groups = BTreeMap::<usize, Vec<String>>::new();
    for name in names {
        groups.entry(name.len()).or_default().push(format!("{name:?}"));
    }
    let mut out = format!("fn {function}(name: &str) -> bool {{\n");
    for (len, group) in &groups {
        let patterns = group.join(" | ");
        out.push_str(&format!("fn len_{len}(name: &str) -> bool {{ matches!(name, {patterns}) }}\n"));
    }
    out.push_str("match name.len() {");
    for len in groups.keys() {
        out.push_str(&format!("{len} => len_{len}(name),"));
    }
    out.push_str("_ => false, } }\n");
    out
}
