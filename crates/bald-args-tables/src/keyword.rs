//! The words that GNU ld takes after `-z`, apart from those with a value.
use bald_args_state::ZOptions;
use bald_args_z_switches::Switch;

/// Apply a word. The result says whether it is one of these.
pub fn set(word: &str, z: &mut ZOptions) -> bool {
    // LLD's word, which GNU ld ignores.
    if word == "nognustack" {
        return false;
    }
    if let Some((switch, on)) = Switch::parse(word, false) {
        switch.set(z, on);
        return true;
    }
    if bald_args_z_loader::flag(word, &mut z.flags) {
        return true;
    }
    match word {
        "defs" => z.unresolved.set_defs(),
        "undefs" => z.unresolved.set_undefs(),
        "muldefs" => z.multiple_definitions.allow_from_z(false),
        _ => return false,
    }
    true
}
