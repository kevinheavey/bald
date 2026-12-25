#![forbid(unsafe_code)]

//! The rows of `.rela.dyn` when a patch writes all of the table again.
use bald_elf_replace_elf::Rela;
use bald_elf_replace_unbind::{GONE, renumbered};

/// The table's rows: the image's `records`, without those that are `gone`
/// and with the slots of thread-local variables told anew (`retell`), and
/// the patch's `new` ones. All name the image's own symbols until each names
/// its symbol where the patch put it (`index`): an export among the others
/// again, an import that the patch adds after the image's. `last` puts in
/// their place those that the loader has to take after the others.
pub fn whole(
    mut records: Vec<Rela>,
    gone: impl Fn(&Rela) -> bool,
    retell: impl FnOnce(Vec<Rela>) -> Result<Vec<Rela>, String>,
    new: &[Rela],
    last: impl FnOnce(Vec<Rela>) -> Vec<Rela>,
    index: Option<&[u32]>,
) -> Result<Vec<Rela>, String> {
    records.retain(|record| !gone(record));
    let mut records = retell(records)?;
    records.extend_from_slice(new);
    let records = last(records);
    match index {
        Some(index) => renumber(records, index),
        None => Ok(records),
    }
}

/// A slot that bound an export the patch removes goes with it: nothing
/// refers to the name any more.
fn renumber(mut records: Vec<Rela>, index: &[u32]) -> Result<Vec<Rela>, String> {
    records.retain(|record| index.get(record.sym as usize) != Some(&GONE));
    for record in &mut records {
        record.sym = renumbered(index, record.sym)?;
    }
    Ok(records)
}
