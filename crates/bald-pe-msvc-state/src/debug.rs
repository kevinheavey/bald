//! Reuse only the checked section numbers, never paths or compiler pointers.
use bald_c2_artifacts::Artifact;
use std::path::Path;
use twox_hash::XxHash3_128;

fn groups(base: &Path, object: &[u8], digest: &[u8]) -> Artifact {
    let mut hash = XxHash3_128::new();
    hash.write(digest);
    hash.write(object);
    Artifact { path: base.with_added_extension("c2groups"), key: hash.finish_128().to_le_bytes(), magic: b"BC2GRP01" }
}

pub fn read(base: &Path, object: &[u8], digest: &[u8]) -> Option<Vec<Vec<usize>>> {
    let data = groups(base, object, digest).read()?;
    let mut bytes = data.as_slice();
    let mut result = Vec::new();
    while !bytes.is_empty() {
        let n = u32::from_le_bytes(bytes.split_off(..4)?.try_into().ok()?) as usize;
        let items = bytes.split_off(..n.checked_mul(4)?)?;
        result.push(items.as_chunks::<4>().0.iter().map(|&word| u32::from_le_bytes(word) as usize).collect());
    }
    Some(result)
}

pub fn record<'a>(base: Option<&'a Path>, object: &[u8], db: Option<&[u8]>) -> impl FnOnce(&[Vec<usize>]) + 'a {
    let artifact = base.zip(db).map(|(base, db)| groups(base, object, &XxHash3_128::oneshot(db).to_le_bytes()));
    move |units| {
        if let Some((artifact, base)) = artifact.zip(base) {
            let mut bytes = Vec::new();
            for sections in units {
                bytes.extend_from_slice(&(sections.len() as u32).to_le_bytes());
                for &section in sections {
                    bytes.extend_from_slice(&(section as u32).to_le_bytes());
                }
            }
            let _ = artifact.save(base, &bytes);
        }
    }
}
