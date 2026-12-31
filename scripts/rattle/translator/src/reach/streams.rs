//! Keep complete private compiler records until their final comparison.
//! The binary alone can emit hundreds of MiB of repeated instance paths.
use anyhow::{Result, ensure};
use flate2::{Compression, bufread::MultiGzDecoder, write::GzEncoder};
use std::{
    fs::{self, File},
    io::{self, BufRead, BufReader, Read, Seek},
    path::Path,
};

const LARGE: u64 = 256 * 1024;
const MAGIC: [u8; 2] = [0x1f, 0x8b];

pub(super) fn reader(path: &Path) -> Result<Box<dyn BufRead>> {
    let mut file = BufReader::new(File::open(path)?);
    if file.fill_buf()?.starts_with(&MAGIC) {
        // A single-member reader would silently ignore trailing bytes.
        Ok(Box::new(BufReader::new(MultiGzDecoder::new(file))))
    } else {
        Ok(Box::new(file))
    }
}

fn verify(mut original: File, path: &Path) -> Result<()> {
    original.rewind()?;
    let mut decoded = reader(path)?;
    let mut bytes = [0; 64 * 1024];
    loop {
        let n = original.read(&mut bytes)?;
        if n == 0 {
            ensure!(decoded.fill_buf()?.is_empty(), "trailing compiler records");
            return Ok(());
        }
        let mut expected = &bytes[..n];
        while !expected.is_empty() {
            let actual = decoded.fill_buf()?;
            let count = actual.len().min(expected.len());
            ensure!(count != 0 && actual[..count] == expected[..count], "compiler records changed during compression");
            decoded.consume(count);
            expected = &expected[count..];
        }
    }
}

pub(super) fn compact(dir: &Path) -> Result<(u64, u64)> {
    let (mut before, mut after) = (0, 0);
    for name in super::records(dir)? {
        let path = dir.join(name);
        let metadata = fs::symlink_metadata(&path)?;
        ensure!(metadata.is_file(), "unexpected private trace");
        let len = metadata.len();
        if len < LARGE {
            continue;
        }
        let mut original = File::open(&path)?;
        let temp = tempfile::NamedTempFile::new_in(dir)?;
        let mut encoder = GzEncoder::new(temp, Compression::fast());
        ensure!(io::copy(&mut original, &mut encoder)? == len, "private trace changed length");
        let encoded = encoder.finish()?;
        let size = encoded.as_file().metadata()?.len();
        if size < len {
            verify(original, encoded.path())?;
            encoded.persist(&path)?;
            before += len;
            after += size;
        }
    }
    Ok((before, after))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_comparison_survives_compression_and_rejects_damage() -> Result<()> {
        let first = tempfile::tempdir()?;
        let second = tempfile::tempdir()?;
        let name = "main.reach";
        let row = "R\tfile:6\tunit:DefPathHash(3):g\tfile:8\tlib:DefPathHash(4):same\tu8\n";
        let trace = format!("U\tmain\tid\n{}", row.repeat(5200));
        for dir in [&first, &second] {
            fs::write(dir.path().join("units.json"), "{}")?;
            fs::write(dir.path().join(name), &trace)?;
            fs::write(dir.path().join("small.reach"), "U\tsmall\tid\n")?;
            fs::write(dir.path().join("other.bin"), &trace)?;
        }
        let (from, to) = compact(first.path())?;
        assert_eq!(from, trace.len() as u64);
        assert!(to > 0 && to < from / 4);
        assert_eq!(fs::read_to_string(first.path().join("small.reach"))?, "U\tsmall\tid\n");
        assert_eq!(fs::read_to_string(first.path().join("other.bin"))?, trace);
        let compare = || super::super::compare(first.path(), second.path(), &[]);
        compare()?;
        let file = second.path().join(name);
        fs::write(&file, trace.replacen("Hash(4)", "Hash(6)", 1))?;
        compact(second.path())?;
        assert!(compare().is_err());
        let bytes = fs::read(first.path().join(name))?;
        fs::write(&file, &bytes)?;
        compare()?;
        let mut broken = bytes.clone();
        broken[bytes.len() - 8] ^= 1;
        for bad in [broken, bytes[..bytes.len() - 1].to_vec(), [bytes.as_slice(), b"trailing"].concat()] {
            fs::write(&file, bad)?;
            assert!(compare().is_err());
        }
        Ok(())
    }
}
