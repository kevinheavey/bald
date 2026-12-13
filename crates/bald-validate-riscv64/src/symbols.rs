//! Translate both ends of a definition. A call or alignment reduction
//! inside a function changes its published size as well as later addresses.
use crate::{Contradiction, Error, Places, Unsupported};
use bald_validate_elf::{Elf, Symbol};
use std::collections::BTreeMap;

pub(super) type Globals<'a> = BTreeMap<&'a [u8], (u64, u8)>;

fn metadata(elf: &Elf<'_>, s: &Symbol<'_>) -> bool {
    s.bind == 0
        && s.vis == 0
        && s.size == 0
        && (s.kind == 4 && s.section == 0xfff1 && s.value == 0
            || s.kind == 0
                && s.name.starts_with(b"$d")
                && (s.section == 0xfff1 && s.value == 0
                    || elf
                        .sections
                        .get(s.section)
                        .is_some_and(|x| matches!(x.name, b".comment" | b".riscv.attributes"))))
}

fn private_anchor(s: &Symbol<'_>) -> bool {
    s.bind == 0 && s.kind == 0 && s.size == 0 && s.name.starts_with(b".L")
}

pub(super) fn check<'a>(inputs: &[Elf<'a>], image: &Elf<'_>, places: &Places, unit: u64) -> Result<Globals<'a>, Error> {
    // Some tools discard temporary PC-relative labels after applying
    // relocations. If retained, check all such labels at their new PCs.
    let retained = image.symbols.iter().any(private_anchor);
    let mut globals = Globals::new();
    let mut expected = Vec::new();
    for (file, input) in inputs.iter().enumerate() {
        for s in input.symbols.iter().skip(1) {
            if metadata(input, s) {
                continue;
            }
            if s.section == 0 && (s.bind, s.kind, s.vis, s.size, s.value) == (1, 0, 0, 0, 0) && !s.name.is_empty() {
                continue;
            }
            let Some(loc) = places.get(&(file, s.section)) else {
                return Err(Unsupported("symbol without an ordinary definition".into()));
            };
            let source = input.sections[s.section];
            if s.bind > 1
                || s.kind > 2
                || s.vis != 0
                || s.name.is_empty()
                || s.value >= source.size
                || s.size > source.size - s.value
                || s.kind == 2
                    && (source.flags != 6
                        || s.size == 0
                        || !s.value.is_multiple_of(unit)
                        || !s.size.is_multiple_of(unit))
            {
                return Err(Unsupported(format!("symbol {:?}", String::from_utf8_lossy(s.name))));
            }
            let start = loc.edits.translate(s.value)?;
            let end = loc.edits.translate(s.value + s.size)?;
            let value = loc.address + start;
            if s.bind == 1 && globals.insert(s.name, (value, s.kind)).is_some() {
                return Err(Unsupported("multiple strong definitions".into()));
            }
            if retained || !private_anchor(s) {
                expected.push((s.name, s.bind, s.kind, s.vis, loc.section, value, end - start));
            }
        }
    }
    if inputs.iter().flat_map(|x| x.symbols.iter().skip(1)).any(|s| s.section == 0 && !globals.contains_key(s.name)) {
        return Err(Unsupported("unresolved global".into()));
    }
    if globals.get(b"_start".as_slice()) != Some(&(image.entry, 2)) {
        return Err(Contradiction("wrong RV64 entry".into()));
    }
    let mut actual = image
        .symbols
        .iter()
        .skip(1)
        .filter(|s| !metadata(image, s))
        .map(|s| (s.name, s.bind, s.kind, s.vis, s.section, s.value, s.size))
        .collect::<Vec<_>>();
    expected.sort_unstable();
    actual.sort_unstable();
    if actual != expected {
        return Err("wrong RV64 symbol or resized range".into());
    }
    Ok(globals)
}
