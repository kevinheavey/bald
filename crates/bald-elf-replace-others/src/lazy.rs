//! Query unloaded lazy definitions only when an edit introduces a reference.

use crate::Others;
use bald_binary_read::endian::{Be, ByteOrder};
use rustc_hash::FxHashSet;
use std::io::Read as _;

impl Others<'_, '_, '_> {
    /// An unselected start-lib object or thin member can precede the old
    /// provider: its extraction and binding need command-line resolution.
    /// Thin indices are small and read without mapping their member files.
    pub fn lazy_defines(&self, par: &bald_par::Par, names: &FxHashSet<Vec<u8>>) -> Result<bool, String> {
        if !self.loose_defining(par, &|name| names.contains(name))?.is_empty() {
            return Ok(true);
        }
        // The cache already identifies thin containers. Do not open those
        // thousands of files in `all`, which ordinary body edits call too.
        let noted = self.noted();
        for (key, entry) in self.loaded.index.iter() {
            // An archive has no symbols of its own, so most blobs need no check.
            if entry.nsyms != 0 || !entry.patch().starts_with(b"BELFTHIN") {
                continue;
            }
            let path = std::str::from_utf8(key).map_err(|_| "a thin archive path is unreadable")?;
            if noted.is_some_and(|noted| !noted.contains(path)) {
                continue;
            }
            let mut renamed = self.changes.cache.rename.iter().flat_map(|rename| &rename.renamed);
            let path = renamed.find(|(before, _)| before == path).map_or(path, |(_, now)| now.as_str());
            if thin_defines(path, names).ok_or_else(|| format!("thin archive index {path} is unreadable"))? {
                return Ok(true);
            }
        }
        // A changed container has not acquired its new membership record yet.
        Ok(self.changes.files.iter().any(|file| file.data.starts_with(bald_ar::THIN_MAGIC)))
    }
}

fn thin_defines(path: &str, names: &FxHashSet<Vec<u8>>) -> Option<bool> {
    let mut file = std::fs::File::open(path).ok()?;
    let mut head = [0; 68];
    file.read_exact(&mut head).ok()?;
    (head[..8] == *bald_ar::THIN_MAGIC).then_some(())?;
    let header = bald_ar::Header::at(&head, 8).ok()?;
    let format = IndexFormat::parse(header.name_field())?;
    let size = bald_ar::decimal_field(header.size_field()).filter(|&size| size <= 1 << 28)?;
    let mut data = vec![0; size];
    file.read_exact(&mut data).ok()?;
    index_defines(&data, format, names)
}

#[derive(Clone, Copy)]
enum IndexFormat {
    Sym32 = 4,
    Sym64 = 8,
}

impl IndexFormat {
    fn parse(name: &[u8]) -> Option<Self> {
        match name {
            [b'/', b' ', ..] => Some(Self::Sym32),
            name if name.starts_with(b"/SYM64/") => Some(Self::Sym64),
            _ => None,
        }
    }
}

fn index_defines(data: &[u8], format: IndexFormat, names: &FxHashSet<Vec<u8>>) -> Option<bool> {
    let count = match format {
        IndexFormat::Sym32 => u64::from(Be::read::<u32>(data, 0)?),
        IndexFormat::Sym64 => Be::read::<u64>(data, 0)?,
    };
    let count = usize::try_from(count).ok()?;
    let start = count.checked_add(1)?.checked_mul(format as usize)?;
    let mut strings = data.get(start..)?;
    for _ in 0..count {
        let length = strings.iter().position(|&byte| byte == 0)?;
        if names.contains(&strings[..length]) {
            return Some(true);
        }
        strings = strings.get(length + 1..)?;
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::{IndexFormat, index_defines};
    use rustc_hash::FxHashSet;

    #[test]
    fn thin_indices_match_complete_names_in_both_offset_widths() {
        for format in [IndexFormat::Sym32, IndexFormat::Sym64] {
            let width = format as usize;
            let mut data = vec![0; 3 * width];
            data[width - 1] = 2;
            data.extend_from_slice(b"function\0other\0");
            for (name, expected) in [("function", true), ("other", true), ("fun", false), ("missing", false)] {
                let names = [name.as_bytes().to_vec()].into_iter().collect();
                assert_eq!(index_defines(&data, format, &names), Some(expected));
            }
            data.pop();
            assert_eq!(index_defines(&data, format, &FxHashSet::default()), None);
        }
    }

    #[test]
    fn truncated_and_overflowing_indices_do_not_prove_a_provider_absent() {
        let names = [b"function".to_vec()].into_iter().collect();
        assert_eq!(index_defines(&[], IndexFormat::Sym32, &names), None);
        assert_eq!(index_defines(&u64::MAX.to_be_bytes(), IndexFormat::Sym64, &names), None);
        assert_eq!(index_defines(&u32::MAX.to_be_bytes(), IndexFormat::Sym32, &names), None);
        assert!(IndexFormat::parse(b"/SYM32/").is_none());
        assert!(matches!(IndexFormat::parse(b"/ "), Some(IndexFormat::Sym32)));
        assert!(matches!(IndexFormat::parse(b"/SYM64/ "), Some(IndexFormat::Sym64)));
    }
}
