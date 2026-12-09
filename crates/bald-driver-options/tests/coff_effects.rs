use std::collections::{BTreeMap, BTreeSet};

#[test]
fn coff_effect_inventory_matches_every_pinned_spelling_and_operand_form() {
    let mut expected = BTreeMap::new();
    let mut families = BTreeSet::new();
    let mut family_by_word = BTreeMap::new();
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
            let mut add = |word: String| {
                family_by_word.insert(word.clone(), family);
                assert!(expected.insert(word, kind).is_none(), "duplicate form {form}");
            };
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
    for line in include_str!("data/coff-alias-groups.txt").lines().filter(|line| !line.starts_with('#')) {
        let mut group = line.split_whitespace();
        let first = group.next().unwrap();
        for word in group {
            assert_eq!(family_by_word[word], family_by_word[first], "COFF aliases {first} and {word}");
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
    let expected = reviewed_forms(include_str!("data/mingw-option-effects.txt"));
    let actual = entries(include_str!("../src/mingw.txt"));
    assert_eq!(expected, actual, "review the LLVM MinGW option families and operand forms");
}

#[test]
fn macho_effects_preserve_every_exact_spelling_and_operand_form() {
    let expected = reviewed_forms(include_str!("data/macho-option-effects.txt"));
    let actual = entries(include_str!("../src/macho.txt"));
    assert_eq!(expected, actual, "review the Mach-O option families and operand forms");
}

#[test]
fn llvm_elf_effects_preserve_every_exact_spelling_and_operand_form() {
    let expected = reviewed_forms(include_str!("data/elf-option-effects.txt"));
    let actual = entries(include_str!("../src/elf.txt"));
    assert_eq!(expected, actual, "review the LLVM ELF option families and operand forms");
}

#[test]
fn gnu_elf_effects_preserve_long_names_dash_rules_and_optional_operands() {
    let expected = reviewed_forms(include_str!("data/gnu-elf-option-effects.txt"));
    let grammar = include_str!("../../bald-args-spelling/src/gnu-options.txt");
    let mut actual = BTreeMap::new();
    for line in grammar.lines().filter(|line| !line.starts_with('#')) {
        let (name, declaration) = line.split_once(' ').unwrap();
        let (form, _) = declaration.split_once(':').unwrap();
        assert!(actual.insert(name.to_owned(), form).is_none(), "duplicate {name}");
    }
    assert_eq!(expected, actual, "review the GNU ELF long option families and dash and operand rules");
}

fn reviewed_forms(inventory: &str) -> BTreeMap<String, &str> {
    let mut expected = BTreeMap::new();
    let mut rows = BTreeSet::new();
    for line in inventory.lines().filter(|line| !line.starts_with('#')) {
        let mut fields = line.split_whitespace();
        let family = fields.next().unwrap();
        let form = fields.next().unwrap();
        assert!(rows.insert((family, form)), "duplicate {family} {form}");
        let kind = match form {
            "flag" => "0",
            "separate" => "1",
            "joined" => "2",
            "joined-or-separate" => "3",
            "two" => "6",
            "three" => "7",
            "four" => "8",
            "regular@no_argument"
            | "regular@optional_argument"
            | "regular@required_argument"
            | "two@no_argument"
            | "two@required_argument" => form,
            unknown => panic!("unknown operand form {unknown}"),
        };
        let mut spellings = fields.peekable();
        assert!(spellings.peek().is_some(), "empty {family} {form}");
        for spelling in spellings {
            assert!(expected.insert(spelling.to_owned(), kind).is_none(), "duplicate {spelling} in {family}");
        }
    }
    expected
}

fn entries(table: &str) -> BTreeMap<String, &str> {
    let mut actual = BTreeMap::new();
    for line in table.lines().filter(|line| !line.starts_with('#')) {
        let (kind, spelling) = line.split_once(' ').unwrap();
        assert!(actual.insert(spelling.to_owned(), kind).is_none(), "duplicate table entry {spelling}");
    }
    actual
}
