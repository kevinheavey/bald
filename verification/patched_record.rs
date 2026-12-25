//! Name the values in which two patch records of one object differ. Standard input has them in turn, each behind its length.
use bald_input_cache_fingerprint::{PatchBlobView, decode_patch_blob};
use bald_input_types::SectionId;
use std::collections::BTreeMap;
use std::io::Read;

fn sorted<K: Copy + Ord, V: Clone>(map: impl Iterator<Item = (K, V)>) -> BTreeMap<K, V> {
    map.collect()
}

/// The window proofs at the end of a record.
fn proofs<'a>(raw: &'a [u8], view: &PatchBlobView<'_>) -> Option<&'a [u8]> {
    bald_input_window_proof::WindowProofs::split(raw, view.flags.len()).map(|(front, _)| &raw[front.len()..])
}

fn differ((a, b): (&PatchBlobView<'_>, &PatchBlobView<'_>), same_proofs: bool) -> Vec<String> {
    let mut names = Vec::new();
    let mut note = |same: bool, name: &str| {
        if !same {
            names.push(name.to_owned());
        }
    };
    note(a.aggregate_hash == b.aggregate_hash, "aggregate_hash");
    note(a.branch_hash == b.branch_hash, "branch_hash");
    note(a.tls_shape == b.tls_shape, "tls_shape");
    note(a.notes == b.notes, "notes");
    note(a.shdr_hash == b.shdr_hash && a.strtab_hash == b.strtab_hash, "headers");
    note(a.masked_symtab_hash == b.masked_symtab_hash, "masked_symtab_hash");
    note((a.incremental, a.has_dynsym, a.symtab_idx) == (b.incremental, b.has_dynsym, b.symtab_idx), "header");
    note((a.out_symtab_off, a.out_dynsym_off) == (b.out_symtab_off, b.out_dynsym_off), "tables");
    note(a.eh_struct_hash == b.eh_struct_hash && a.eh_shndx == b.eh_shndx, "eh_struct_hash");
    let frames = |v: &PatchBlobView<'_>| v.fdes.iter().map(|f| (f.in_off, f.len, f.out_off)).collect::<Vec<_>>();
    note(frames(a) == frames(b), "fdes");
    note(a.sym_sizes == b.sym_sizes, "sym_sizes");
    let slots = |v: &PatchBlobView<'_>| {
        (sorted(v.sym_slots.iter().map(|(k, s)| (k.get(), s.index()))), sorted(v.dynsym_slots.iter().map(|(k, s)| (k.get(), s.index()))))
    };
    note(slots(a) == slots(b), "slots");
    note(a.flags == b.flags, "flags");
    let jobs = |v: &PatchBlobView<'_>| sorted(v.jobs.iter().map(|(k, j)| (k.get(), *j)));
    let (ours, theirs) = (jobs(a), jobs(b));
    let places = |jobs: &BTreeMap<u32, (u64, u64)>| jobs.iter().map(|(k, j)| (*k, j.0)).collect::<Vec<_>>();
    note(places(&ours) == places(&theirs), "places");
    note(ours.values().map(|j| j.1).eq(theirs.values().map(|j| j.1)), "jobs");
    let deletions = |v: &PatchBlobView<'_>| sorted(v.deletions.iter().map(|(k, d)| (k.get(), d.clone())));
    note(deletions(a) == deletions(b), "deletions");
    note(same_proofs, "window_proofs");
    // The values of each section, with its number. Those of a section without bytes in the output have names of their own.
    for i in 0..a.sizes.len().min(b.sizes.len()) {
        let id = SectionId::try_from_usize(i).unwrap();
        let absent = if a.jobs.contains_key(&id) || b.jobs.contains_key(&id) { "" } else { "absent_" };
        note(a.sizes[i] == b.sizes[i], &format!("{absent}size:{i}"));
        note(a.sechash[i] == b.sechash[i], &format!("{absent}section_hash:{i}"));
        note(a.winhash[i] == b.winhash[i], &format!("{absent}window_hash:{i}"));
        let rows = |v: &PatchBlobView<'_>| v.relocation_snapshot(id).map(|s| s.bytes.to_vec());
        note(rows(a) == rows(b), &format!("{absent}snapshot:{i}"));
    }
    note(a.sizes.len() == b.sizes.len(), "sections");
    names
}

fn main() {
    let mut data = Vec::new();
    std::io::stdin().read_to_end(&mut data).unwrap();
    let (mut at, mut blobs) = (0, Vec::new());
    while at < data.len() {
        let n = u64::from_le_bytes(data[at..at + 8].try_into().unwrap()) as usize;
        blobs.push(&data[at + 8..at + 8 + n]);
        at += 8 + n;
    }
    for pair in blobs.chunks(2) {
        let [a, b] = pair else { panic!("an odd number of records") };
        // An object without a record has none in both.
        let names = match (decode_patch_blob(a), decode_patch_blob(b)) {
            (Some(x), Some(y)) => differ((&x, &y), proofs(a, &x) == proofs(b, &y)),
            (None, None) => Vec::new(),
            _ => vec!["record".to_owned()],
        };
        println!("{}", names.join(" "));
    }
}
