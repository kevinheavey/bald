//! Pairs of COMDAT functions that differ in one property: `/opt:icf` folds
//! the pairs lld-link folds and keeps the others apart.

use crate::lld_link_fixture::{Fixture, LINKERS, le};
use bald_test_support_pe::coff_object::{COMDAT, RawSection, RawSymbol, TEXT, section, section_aux, sym};

const DATA: u32 = 0xc040_0040;
const READ: u32 = 0x4030_0040;
const REL32: u16 = 4;

/// One function of a pair.
struct Function {
    section: &'static str,
    chars: u32,
    /// The byte after its code, and how often it is repeated.
    tail: (u8, usize),
    /// Offset, target and type of its reference.
    reference: (u32, &'static str, u16),
    selection: u8,
    /// An associative section and its contents.
    child: Option<(&'static str, &'static [u8])>,
}

const PLAIN: Function = Function {
    section: ".text$mn",
    chars: TEXT | COMDAT,
    tail: (0xc3, 1),
    reference: (8, "target_a", REL32),
    selection: 2,
    child: None,
};

const fn in_section(section: &'static str) -> Function {
    Function { section, ..PLAIN }
}

const fn flags(extra: u32) -> Function {
    Function { chars: TEXT | COMDAT | extra, ..PLAIN }
}

const fn refers(offset: u32, target: &'static str, kind: u16) -> Function {
    Function { reference: (offset, target, kind), ..PLAIN }
}

const fn with_child(name: &'static str, contents: &'static [u8]) -> Function {
    Function { child: Some((name, contents)), ..PLAIN }
}

const PAIRS: &[(&str, [Function; 2])] = &[
    ("nothing", [PLAIN, PLAIN]),
    ("grouped name", [PLAIN, in_section(".text$mo")]),
    ("name", [PLAIN, in_section(".text")]),
    ("output section", [in_section(".text"), in_section("PAGE")]),
    ("long name", [in_section("a_long_section_1"), in_section("a_long_section_2")]),
    ("same other name", [in_section("PAGE"), in_section("PAGE")]),
    ("contents", [PLAIN, Function { tail: (0x90, 1), ..PLAIN }]),
    ("size", [PLAIN, Function { tail: (0xc3, 2), ..PLAIN }]),
    ("alignment", [PLAIN, Function { chars: PLAIN.chars & !0x00f0_0000 | 0x0050_0000, ..PLAIN }]),
    ("obsolete padding flag", [PLAIN, flags(8)]),
    ("discardable", [PLAIN, flags(0x0200_0000)]),
    ("not cached", [PLAIN, flags(0x0400_0000)]),
    ("not paged", [PLAIN, flags(0x0800_0000)]),
    ("shared", [PLAIN, flags(0x1000_0000)]),
    ("writable", [PLAIN, flags(0x8000_0000)]),
    ("both writable", [flags(0x8000_0000), flags(0x8000_0000)]),
    ("relocation target", [PLAIN, refers(8, "target_b", REL32)]),
    ("alias of the target", [PLAIN, refers(8, "target_a_alias", REL32)]),
    ("foldable target", [refers(8, "fold_a", REL32), refers(8, "fold_b", REL32)]),
    ("relocation offset", [PLAIN, refers(9, "target_a", REL32)]),
    ("relocation type", [PLAIN, refers(8, "target_a", 5)]),
    ("selection", [PLAIN, Function { selection: 4, ..PLAIN }]),
    ("not COMDAT", [PLAIN, Function { chars: TEXT, ..PLAIN }]),
    ("equal children", [with_child(".xdata", &[1, 0, 0, 0]), with_child(".xdata", &[1, 0, 0, 0])]),
    ("child contents", [with_child(".xdata", &[1, 0, 0, 0]), with_child(".xdata", &[9, 0, 0, 0])]),
    ("child name", [with_child(".xdata", &[1, 0, 0, 0]), with_child(".rdata", &[1, 0, 0, 0])]),
    ("a child", [PLAIN, with_child(".xdata", &[1, 0, 0, 0])]),
];

#[test]
fn functions_fold_exactly_where_lld_link_folds_them() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    let mut symbols: Vec<RawSymbol> = vec![
        sym("entry", 0, 1, 2),
        sym("target_a", 0, 2, 2),
        sym("target_a_alias", 0, 2, 2),
        sym("target_b", 4, 2, 2),
        sym("addresses", 0, 3, 2),
    ];
    let mut sections: Vec<RawSection> = vec![
        section(".text", &[0xc3], TEXT, &[]),
        section(".data", &[0; 8], DATA, &[]),
        section(".table", &[], DATA, &[]),
    ];
    // A symbol's index counts the auxiliary records before it.
    let add = |symbols: &mut Vec<RawSymbol>, symbol: RawSymbol| {
        let index = symbols.iter().map(|symbol| 1 + symbol.aux.len() / 18).sum::<usize>() as u32;
        symbols.push(symbol);
        index
    };
    let define =
        |symbols: &mut Vec<RawSymbol>, sections: &mut Vec<RawSection>, section: RawSection, comdat: (u16, u8)| {
            let number = sections.len() as i16 + 1;
            if section.chars & COMDAT != 0 {
                let aux = section_aux(section.body.len() as u32, comdat.0, comdat.1);
                add(symbols, sym(&section.name, 0, number, 3).aux(aux));
            }
            sections.push(section);
            number
        };
    let mut known = vec![("target_a", 1), ("target_a_alias", 2), ("target_b", 3)];
    for name in ["fold_a", "fold_b"] {
        let body = section(".text$mn", &[0xb8, 1, 2, 3, 4, 0xc3], TEXT | COMDAT, &[]);
        let number = define(&mut symbols, &mut sections, body, (0, 2));
        known.push((name, add(&mut symbols, sym(name, 0, number, 2))));
    }
    let mut table = Vec::new();
    for (pair, (_, functions)) in PAIRS.iter().enumerate() {
        for (which, function) in functions.iter().enumerate() {
            // mov eax, pair; lea rcx, [rip + reference]; ...
            let mut code = [&[0xb8, pair as u8, 0, 0, 0, 0x48, 0x8d, 0x0d][..], &[0; 5]].concat();
            code.extend(std::iter::repeat_n(function.tail.0, function.tail.1));
            let (offset, target, kind) = function.reference;
            let target = known.iter().find(|(name, _)| *name == target).unwrap().1;
            let body = section(function.section, &code, function.chars, &[(offset, target, kind)]);
            let number = define(&mut symbols, &mut sections, body, (0, function.selection));
            table.push(add(&mut symbols, sym(&format!("function_{pair}_{which}"), 0, number, 2)));
            if let Some((name, contents)) = function.child {
                define(&mut symbols, &mut sections, section(name, contents, READ | COMDAT, &[]), (number as u16, 5));
            }
        }
    }
    sections[2] = section(
        ".table",
        &vec![0; table.len() * 8],
        DATA,
        &(0..).step_by(8).zip(table).map(|(at, symbol)| (at, symbol, 1)).collect::<Vec<_>>(),
    );
    let object = f.object("pairs", &sections, &symbols, 0x8664);
    for flags in [["/opt:noref", "/opt:icf"], ["/opt:ref", "/opt:icf"], ["/opt:noref", "/opt:noicf"]] {
        let [bald, lld] = LINKERS.map(|linker| {
            let all = [&flags[..], &["/include:addresses"]].concat();
            let image = f.link(linker, "pairs", &[&object], &all).0;
            let table = image.section(b".table").to_vec();
            table.as_chunks::<16>().0.iter().map(|pair| le(&pair[..8]) == le(&pair[8..])).collect::<Vec<_>>()
        });
        for ((name, _), (ours, theirs)) in PAIRS.iter().zip(bald.iter().zip(&lld)) {
            assert_eq!(ours, theirs, "{flags:?}: folds functions that differ in: {name}");
        }
        assert_eq!(bald.iter().any(|&folded| folded), flags[1] == "/opt:icf", "{flags:?}");
    }
}
