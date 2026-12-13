//! Account for each selected shared-object contribution after export
//! resolution. Dynamic TLS records can consume more than one input field.
use bald_validate_elf::Elf;
use bald_validate_got::{Error, fields};
use bald_validate_placement::Location;
use std::collections::BTreeMap;

pub fn check(
    objects: &[Elf<'_>],
    out: &Elf<'_>,
    locations: &BTreeMap<(usize, usize), Location>,
    exports: &bald_validate_dynsym::Library<'_>,
    sections: usize,
    expected_fields: usize,
) -> Result<(), Error> {
    let mut relas = BTreeMap::<_, Vec<_>>::new();
    for (file, object) in objects.iter().enumerate() {
        for &r in &object.relas {
            if object.sections[r.section].name != b".eh_frame" {
                relas.entry((file, r.section)).or_default().push(r);
            }
        }
    }
    let mut fields = 0;
    let mut checked = 0;
    let mut got = bald_validate_got::Table::client_with_locals(true, &BTreeMap::new());
    for (&(file, idx), loc) in locations {
        let s = objects[file].sections[idx];
        if s.size == 0 {
            continue;
        }
        let dest = out.sections[loc.output];
        let offset = (loc.address - dest.addr) as usize;
        if s.kind != 8 {
            let data = dest
                .data
                .get(offset..)
                .and_then(|b| b.get(..s.data.len()))
                .ok_or_else(|| Error::Contradiction("truncated library contribution".into()))?;
            let mut rows = relas.remove(&(file, idx)).unwrap_or_default();
            rows.sort_by_key(|r| r.offset);
            fields += exports.tls().fields(file, &mut rows);
            for r in &mut rows {
                if bald_validate_got::is_got(r.kind) && exports.through_got(file, r.symbol) {
                    // A preemptible GOT load must still reach its checked
                    // slot. All instruction bytes outside disp32 must match.
                    r.kind = 2;
                }
            }
            fields += fields::check::<Error>(s.data, data, loc.address, &rows, &mut got, |r| {
                exports
                    .tls()
                    .target(file, r)
                    .or_else(|| exports.target(file, r.symbol))
                    .ok_or_else(|| Error::Unsupported("unknown shared target".into()))
            })
            .map_err(|e| {
                let context = |msg| format!("library input {file}, section {idx}: changed contribution: {msg}");
                match e {
                    Error::Unsupported(s) => Error::Unsupported(context(s)),
                    Error::Contradiction(s) => Error::Contradiction(context(s)),
                }
            })?;
        }
        checked += 1;
    }
    if sections != checked || fields != expected_fields || !relas.is_empty() {
        return Err(Error::Contradiction("missing library contribution or field".into()));
    }
    Ok(())
}
