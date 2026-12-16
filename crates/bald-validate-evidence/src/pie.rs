//! Classify the binding independently of the observed loader writes.
use bald_validate_pie::Target;

pub fn target(
    objects: &[bald_validate_elf::Elf<'_>],
    bindings: &bald_validate_bindings::Bindings<'_>,
    locations: &bald_validate_placement::Locations,
    weak: Option<bool>,
    anchor: Option<u64>,
    file: usize,
    r: &bald_validate_elf::Rela,
) -> Option<Target> {
    if bald_validate_got::fields::uses_anchor(r.kind) {
        return anchor.map(Target::Relative);
    }
    let row = r.symbol;
    let sym = objects[file].symbols[row];
    let Some((owner, winner)) = bindings.target(file, row, sym).ok()? else {
        return weak.map(Target::Weak);
    };
    if objects[owner].symbols[winner].section == 0xfff1 && objects[owner].sections.len() <= 0xfff1 {
        return Some(Target::Absolute);
    }
    if objects[owner].symbols[winner].kind == 6 {
        return Some(Target::ThreadOffset);
    }
    bindings.address(objects, locations, file, row).ok().map(Target::Relative)
}

pub fn uses_got(objects: &[bald_validate_elf::Elf<'_>], dead: &std::collections::BTreeSet<(usize, usize)>) -> bool {
    objects.iter().enumerate().any(|(file, obj)| {
        obj.relas.iter().any(|r| {
            (bald_validate_got::fields::got_offset(r.kind) || bald_validate_got::is_got(r.kind))
                && !dead.contains(&(file, r.section))
        })
    })
}
