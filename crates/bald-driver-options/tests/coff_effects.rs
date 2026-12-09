use std::collections::{BTreeMap, BTreeSet};

#[test]
fn coff_effect_inventory_matches_every_pinned_spelling_and_operand_form() {
    let mut expected = BTreeMap::new();
    let mut families = BTreeSet::new();
    let mut forms_seen = BTreeSet::new();
    for line in include_str!("data/coff-option-effects.txt").lines().filter(|line| !line.starts_with('#')) {
        let (family, forms) = line.split_once(' ').unwrap();
        assert!(families.insert(family), "duplicate family {family}");
        for form in forms.split_whitespace() {
            assert!(forms_seen.insert(form), "duplicate form {form}");
            if form.starts_with("+/") {
                continue;
            }
            // LLVM's codes here are Flag (0) and Joined (2).
            let kind = if form.ends_with([':', '=']) { "2" } else { "0" };
            let mut add = |word| assert!(expected.insert(word, kind).is_none(), "duplicate form {form}");
            if let Some(key) = form.strip_prefix('/') {
                for prefix in ["/", "-", "/?", "-?"] {
                    add(format!("{prefix}{key}"));
                }
            } else {
                assert!(form.starts_with("--"), "{form}");
                add(form.to_owned());
            }
        }
    }
    let actual = entries(include_str!("../src/coff.txt"));
    assert_eq!(actual, expected, "review the COFF option families and operand forms");
}

#[test]
fn gnu_pe_emulation_table_matches_reviewed_effects_and_word_counts() {
    let mut expected = BTreeMap::new();
    let mut families = BTreeSet::new();
    for line in include_str!("data/gnu-pe-option-effects.txt").lines().filter(|line| !line.starts_with('#')) {
        let (family, forms) = line.split_once(' ').unwrap();
        assert!(families.insert(family), "duplicate family {family}");
        for form in forms.split_whitespace() {
            let (count, word) = form.strip_suffix('=').map_or(("0", form), |word| ("1", word));
            assert!(expected.insert(word.to_owned(), count).is_none(), "duplicate {form}");
        }
    }
    let actual = entries(include_str!("../src/gnu-pe.txt"));
    assert_eq!(expected, actual, "review the GNU PE emulation option families and operand forms");
}

#[test]
fn llvm_mingw_effects_preserve_every_exact_spelling_and_operand_form() {
    check_spelling_families(include_str!("data/mingw-option-effects.txt"), include_str!("../src/mingw.txt"));
}

#[test]
fn elf_effects_preserve_every_exact_spelling_and_operand_form() {
    check_spelling_families(include_str!("data/elf-option-effects.txt"), include_str!("../src/elf.txt"));
}

#[test]
fn macho_effects_preserve_every_exact_spelling_and_operand_form() {
    check_spelling_families(include_str!("data/macho-option-effects.txt"), include_str!("../src/macho.txt"));
}

fn check_spelling_families(inventory: &str, table: &str) {
    let mut expected = BTreeMap::new();
    let mut groups = BTreeSet::new();
    for line in inventory.lines().filter(|line| !line.starts_with('#')) {
        let mut fields = line.split_whitespace();
        let family = fields.next().unwrap();
        let form = fields.next().unwrap();
        assert!(groups.insert((family, form)), "duplicate {family} {form} row");
        let kind = match form {
            "flag" => "0",
            "separate" => "1",
            "joined" => "2",
            "joined-or-separate" => "3",
            "two" => "6",
            "three" => "7",
            "four" => "8",
            unknown => panic!("unknown operand form {unknown}"),
        };
        assert!(fields.clone().next().is_some(), "missing spellings for {family} {form}");
        for spelling in fields {
            assert!(expected.insert(spelling.to_owned(), kind).is_none(), "duplicate {spelling} in {family}");
        }
    }
    let mut actual = entries(table);
    for (spelling, kind) in expected {
        assert_eq!(actual.remove(&spelling), Some(kind), "review the operand form of {spelling}");
    }
    assert!(actual.is_empty(), "spellings missing from the effect inventory: {:?}", actual.keys());
}

fn entries(table: &str) -> BTreeMap<String, &str> {
    let mut actual = BTreeMap::new();
    for line in table.lines().filter(|line| !line.starts_with('#')) {
        let (kind, spelling) = line.split_once(' ').unwrap();
        assert!(actual.insert(spelling.to_owned(), kind).is_none(), "duplicate table entry {spelling}");
    }
    actual
}
