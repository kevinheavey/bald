use std::collections::BTreeMap;

fn check_aliases(inventory: &str, aliases: &str) {
    let mut families = BTreeMap::new();
    for line in inventory.lines().filter(|line| !line.starts_with('#')) {
        let mut fields = line.split_whitespace();
        let family = fields.next().unwrap();
        for spelling in fields.skip(1) {
            assert!(families.insert(spelling, family).is_none(), "duplicate spelling {spelling}");
        }
    }
    for line in aliases.lines().filter(|line| !line.starts_with('#')) {
        let mut words = line.split_whitespace();
        let first = words.next().unwrap();
        let family = families[first];
        for word in words {
            assert_eq!(families[word], family, "{word} and {first} are spellings of the same LLVM option");
        }
    }
}

#[test]
fn elf_aliases_belong_to_their_targets_family() {
    check_aliases(include_str!("data/elf-option-effects.txt"), include_str!("data/elf-alias-groups.txt"));
}

#[test]
fn macho_aliases_belong_to_their_targets_family() {
    check_aliases(include_str!("data/macho-option-effects.txt"), include_str!("data/macho-alias-groups.txt"));
}

#[test]
fn mingw_aliases_belong_to_their_targets_family() {
    check_aliases(include_str!("data/mingw-option-effects.txt"), include_str!("data/mingw-alias-groups.txt"));
}
