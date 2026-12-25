//! The words that GNU ld takes after `-z`, apart from most of those with a value.
pub mod feature;

use bald_args_state::{ElfLinkState, ZOptions};
use bald_args_words::number::number;
use bald_args_z_switches::Switch;
use feature::Feature;

/// Apply a word. The result says whether it is one of these.
pub fn set(word: &str, link: &mut ElfLinkState) -> bool {
    // GNU ld has one policy for text relocations, so these replace `--warn-textrel`.
    if matches!(word, "text" | "notext" | "textoff") {
        link.reports.text_relocations = None;
    }
    known(word, link)
}

fn known(word: &str, link: &mut ElfLinkState) -> bool {
    // LLD's words, which GNU ld ignores.
    if word == "nognustack" {
        return false;
    }
    if matches!(word, "copyreloc" | "force-ibt") {
        link.ignored_z.push(word.into());
        return true;
    }
    if let Some((switch, on)) = Switch::parse(word, false) {
        switch.set(&mut link.z, on);
        return true;
    }
    if bald_args_z_loader::flag(word, &mut link.z.flags) {
        return true;
    }
    if let Some(feature) = Feature::parse(word) {
        feature.set(link);
        return true;
    }
    let z = &mut link.z;
    match word {
        "defs" => z.unresolved.set_defs(),
        "undefs" => z.unresolved.set_undefs(),
        "muldefs" => z.multiple_definitions.allow_from_z(false),
        _ => return size(word, z),
    }
    true
}

/// The words that end in a size.
fn size(word: &str, z: &mut ZOptions) -> bool {
    if let Some(text) = word.strip_prefix("max-page-size=") {
        let Some(size) = number(text) else { return false };
        if !size.is_power_of_two() {
            return false;
        }
        z.max_page_size = Some(size);
        return true;
    }
    if let Some(text) = word.strip_prefix("stack-size=") {
        // GNU ld reads a signed number.
        let Some(size) = number(text) else { return false };
        if size > 0x7fff_ffff_ffff_ffff {
            return false;
        }
        z.flags.stack_size = Some(size);
        return true;
    }
    false
}
