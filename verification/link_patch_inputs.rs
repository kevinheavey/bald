//! Inputs to build_patch_file, before admission, comparison or repair.
//! The output mapping and the previous object files are not accessible
//! through this interface. Run in the directory of the current objects.
use bald_elf_types::Arch;
use bald_input_cache_fingerprint::decode_patch_blob;
use bald_input_fingerprint::{SectionCheck, aggregate_hash, fingerprint_for_patch_reusing};
use bald_input_types::SectionId;
use std::io::{self, Read, Write};

fn words(out: &mut impl Write, values: &[u64]) -> io::Result<()> {
    for value in values {
        out.write_all(&value.to_le_bytes())?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    // A cache is bound to its writer's executable identity. Read the
    // selected blobs offline. The driver checks their recorded checksums.
    let mut input = io::BufReader::new(io::stdin().lock());
    let mut out = io::BufWriter::new(io::stdout().lock());
    for name in std::env::args().skip(1) {
        let mut header = [0u8; 24];
        input.read_exact(&mut header)?;
        let n = u64::from_le_bytes(header[16..].try_into().unwrap());
        let mut patch = vec![0; usize::try_from(n).unwrap()];
        input.read_exact(&mut patch)?;
        let old = decode_patch_blob(&patch).expect("invalid patch blob");
        let id = |i| SectionId::try_from_usize(i).unwrap();
        let check = |i| old.check(id(i));
        let bytes = std::fs::read(&name)?;
        let fp = fingerprint_for_patch_reusing(&bytes, &|i| check(i) == SectionCheck::Output, &old.window_proofs)
            .expect("cannot fingerprint candidate");
        assert!(matches!((fp.arch, old.arch), (Arch::X86_64, Arch::X86_64)));
        assert_eq!(old.flags.len(), fp.secs.len());
        assert_eq!(fp.rela_target.len(), fp.secs.len());
        assert!(old.deletions.is_empty());
        let unions = fp.patch_windows.unwrap();
        assert_eq!(unions.len(), fp.secs.len());
        let aggregate = aggregate_hash(&fp.secs, |i| check(i) == SectionCheck::Aggregate);
        out.write_all(&header)?;
        words(&mut out, &[fp.shdr_hash, fp.strtab_hash, aggregate, fp.secs.len() as u64])?;
        for (i, sec) in fp.secs.iter().enumerate() {
            let mode = match check(i) {
                SectionCheck::Hashed => 0,
                SectionCheck::Output => 8,
                SectionCheck::Ignored => 16,
                SectionCheck::Aggregate => 32,
            };
            let fields = old.hash_field_offsets(id(i)).unwrap();
            let job = old.jobs.get(&id(i));
            let windows = unions[i].view();
            words(
                &mut out,
                &[
                    mode,
                    u64::from(old.sizes[i]),
                    old.sechash[i],
                    old.winhash[i],
                    fields.section.unwrap_or(0) as u64,
                    fields.relocation_window.unwrap_or(0) as u64,
                    u64::from(job.is_some()),
                    job.map_or(0, |j| j.0),
                    job.map_or(0, |j| j.1),
                    sec.sechash,
                    sec.winhash,
                    u64::from(sec.executable),
                    sec.body.offset as u64,
                    sec.body.len as u64,
                    fp.rela_target[i].map_or(0, |t| u64::from(t.get()) + 1),
                    windows.len() as u64,
                ],
            )?;
            for w in windows.iter() {
                words(&mut out, &[w.start as u64, w.end as u64])?;
            }
        }
    }
    assert_eq!(input.read(&mut [0])?, 0);
    out.flush()
}
