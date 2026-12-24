//! An `extern "C++"` pattern classifies a name exactly as a plain pattern
//! for its mangled spelling does, in every list and beside every other.

use bald_version_script::VersionScript;

/// Patterns that match `ns::hidden()`, as a plain pattern and in C++ terms.
const SPELLINGS: [(&str, &str); 3] = [
    ("", ""),
    ("_ZN2ns6hiddenEv;", r#"extern "C++" { "ns::hidden()"; };"#),
    ("_ZN2ns*;", r#"extern "C++" { ns::*; };"#),
];
const NAMES: [&[u8]; 3] = [b"_ZN2ns6hiddenEv", b"_ZN2ns5otherEv", b"plain"];

/// The four lists of a two-node script, each in the spelling `cpp` picks.
fn script(lists: [usize; 4], star: usize, cpp: usize) -> String {
    let list = |at: usize| {
        let (plain, spelled) = SPELLINGS[lists[at]];
        let everything = if star == at + 1 { "*;" } else { "" };
        format!("{}{everything}", if cpp >> at & 1 == 1 { spelled } else { plain })
    };
    let scope = |label: &str, body: String| if body.is_empty() { body } else { format!("{label}: {body} ") };
    format!(
        "V1 {{ {}{}}};\nV2 {{ {}{}}};\n",
        scope("global", list(0)),
        scope("local", list(1)),
        scope("global", list(2)),
        scope("local", list(3)),
    )
}

#[test]
fn cxx_patterns_rank_as_their_mangled_spellings_do() {
    for lld in [false, true] {
        for pick in 0..SPELLINGS.len().pow(4) {
            let lists: [usize; 4] = std::array::from_fn(|at| pick / SPELLINGS.len().pow(at as u32) % SPELLINGS.len());
            // A script that lists one pattern twice is refused.
            if (0..4).any(|at| lists[at] != 0 && lists[at + 1..].contains(&lists[at])) {
                continue;
            }
            for star in 0..=4 {
                let parse = |cpp| VersionScript::parse_with(&script(lists, star, cpp), lld).unwrap();
                let plain = parse(0);
                for cpp in 1..16 {
                    let spelled = parse(cpp);
                    for name in NAMES {
                        let context = || {
                            let name = String::from_utf8_lossy(name);
                            format!("lld={lld} {name}\n{}{}", script(lists, star, 0), script(lists, star, cpp))
                        };
                        assert_eq!(spelled.classify(name), plain.classify(name), "{}", context());
                        for (version, default) in [(b"V1", false), (b"V1", true), (b"V2", false), (b"V2", true)] {
                            assert_eq!(
                                spelled.classify_versioned(name, version, default),
                                plain.classify_versioned(name, version, default),
                                "{version:?} default={default} {}",
                                context()
                            );
                        }
                    }
                }
            }
        }
    }
}
