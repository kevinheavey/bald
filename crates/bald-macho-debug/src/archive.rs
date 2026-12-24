//! The dates of an archive's members, read once however many of them a link
//! loads.

use bald_macho_input::MachoObject;
use bald_par::Mutex;
use rustc_hash::FxHashMap;
use std::io::{Error, Result};
use std::sync::Arc;

struct Member {
    date: u64,
    /// Where its bytes are in the file; a thin archive has none.
    offset: usize,
    size: usize,
}

pub struct Archive {
    file: memmap2::Mmap,
    /// Each name's members, in archive order.
    members: FxHashMap<Vec<u8>, Vec<Member>>,
}

impl Archive {
    fn read(path: &str, cputype: i32, cpusubtype: i32) -> Result<Self> {
        let file = std::fs::File::open(bald_input_file_name::path(path))?;
        // SAFETY: a read-only view of an input, as every link takes.
        let file = unsafe { memmap2::Mmap::map(&file) }?;
        let bytes = if bald_macho_fat::is_fat(&file) {
            bald_macho_fat::fat_slice_for(path, &file, cputype, Some(cpusubtype)).map_err(Error::other)?
        } else {
            &file[..]
        };
        let base = bytes.as_ptr() as usize - file.as_ptr() as usize;
        let thin = bytes.starts_with(bald_ar::THIN_MAGIC);
        let (mut offset, mut names) = (8, &[][..]);
        let mut members: FxHashMap<Vec<u8>, Vec<Member>> = FxHashMap::default();
        while let Ok(header) = bald_ar::Header::at(bytes, offset) {
            let found =
                if thin { header.thin_member(bytes, &mut names) } else { header.regular_member(bytes, &mut names) };
            let Some(found) = found else {
                break;
            };
            if let Some(name) = found.name {
                let date = std::str::from_utf8(&bytes[offset + 16..offset + 28])
                    .ok()
                    .and_then(|value| value.trim().parse().ok())
                    .unwrap_or(0);
                let member = Member { date, offset: base + found.offset, size: found.data.len() };
                members.entry(name.to_vec()).or_default().push(member);
            }
            offset = found.next;
        }
        Ok(Self { file, members })
    }

    /// The date of the member called `name` that holds `data`, or of the
    /// first of that name.
    fn date(&self, name: &[u8], data: &[u8]) -> Option<u64> {
        let members = self.members.get(name)?;
        // One alone needs no look at its bytes.
        let holds = |member: &&Member| {
            member.size.checked_sub(data.len()).is_some_and(|rest| rest < 8)
                && self.file[member.offset..].starts_with(data)
        };
        let held = if members.len() == 1 { None } else { members.iter().find(holds) };
        Some(held.or(members.first())?.date)
    }
}

/// An archive's path, and the CPU type and subtype of the universal one's slice.
type Key = (String, i32, i32);

/// One archive, once read; its first user reads it while others wait.
type Shared = Arc<Mutex<Option<Archive>>>;

/// The archives read so far, shared by a link's workers.
#[derive(Clone, Default)]
pub struct Archives(Arc<Mutex<FxHashMap<Key, Shared>>>);

impl Archives {
    pub fn date(&self, path: &str, member: &[u8], object: &MachoObject<'_>) -> Result<u64> {
        let key = (path.to_owned(), object.cputype, object.cpusubtype);
        let archive = self.0.with(|archives| Arc::clone(archives.entry(key).or_default()));
        archive.with(|archive| {
            let archive = match archive {
                Some(archive) => archive,
                unread => unread.insert(Archive::read(path, object.cputype, object.cpusubtype)?),
            };
            archive.date(member, object.data).ok_or_else(|| Error::other("debug-map archive member is missing"))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write(members: &[(&str, u64, &[u8])]) -> tempfile::NamedTempFile {
        let mut bytes = b"!<arch>\n".to_vec();
        for (name, date, data) in members {
            bytes.extend(format!("{name:<16}{date:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, 0, 644, data.len()).bytes());
            bytes.extend_from_slice(data);
            bytes.resize(bytes.len().next_multiple_of(2), b'\n');
        }
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), bytes).unwrap();
        file
    }

    #[test]
    fn a_date_is_of_the_member_with_the_bytes_or_the_first_of_the_name() {
        let object = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
        let padded = [object.data, &[0; 7]].concat();
        let long = [object.data, &[0; 8]].concat();
        let file = write(&[
            ("one.o", 1, b"other"),
            ("two.o", 2, b"other"),
            ("two.o", 3, &long),
            ("two.o", 4, &padded),
            ("two.o", 5, object.data),
            ("six.o", 6, b"other"),
            ("six.o", 7, b"another"),
        ]);
        let archives = Archives::default();
        let date = |name: &str| archives.date(file.path().to_str().unwrap(), name.as_bytes(), &object);
        assert_eq!(["one.o", "two.o", "six.o"].map(|name| date(name).unwrap()), [1, 4, 6]);
        assert_eq!(date("none.o").unwrap_err().to_string(), "debug-map archive member is missing");
        // One read serves the link.
        std::fs::remove_file(file.path()).unwrap();
        assert_eq!(date("two.o").unwrap(), 4);
    }
}
