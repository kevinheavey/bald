//! The dates of an archive's members, read once however many of them a link
//! loads.

use bald_macho_input::MachoObject;
use bald_par::Mutex;
use rustc_hash::{FxHashMap, FxHasher};
use std::cell::OnceCell;
use std::hash::Hasher;
use std::io::{Error, Result};
use std::sync::Arc;

struct Member {
    date: u64,
    /// Where its bytes are in the file; a thin archive has none.
    offset: usize,
    size: usize,
}

/// Members of one name, in archive order. Many are looked up by size.
#[derive(Default)]
struct Named {
    members: Vec<Member>,
    by_size: OnceCell<FxHashMap<usize, OfSize>>,
}

/// The positions of members of one name and size. Many are looked up by the
/// bytes that are in any object a member of the size can hold.
#[derive(Default)]
struct OfSize {
    members: Vec<usize>,
    by_bytes: OnceCell<FxHashMap<u64, Vec<usize>>>,
}

/// More bytes than an archive pads a member with.
const PADDING: usize = 8;
/// More members than are worth an index.
const MANY: usize = 16;

fn hash(size: usize, bytes: &[u8]) -> u64 {
    let mut hasher = FxHasher::default();
    hasher.write(bytes.get(..size.saturating_sub(PADDING - 1)).unwrap_or_default());
    hasher.finish()
}

impl Named {
    /// The first member that holds `data`, but for padding after it.
    fn holding(&self, file: &[u8], data: &[u8]) -> Option<&Member> {
        let holds = |member: &&Member| {
            member.size.checked_sub(data.len()).is_some_and(|rest| rest < PADDING)
                && file[member.offset..].starts_with(data)
        };
        if self.members.len() < MANY {
            return self.members.iter().find(holds);
        }
        let by_size = self.by_size.get_or_init(|| {
            let mut by_size: FxHashMap<_, OfSize> = FxHashMap::default();
            for (at, member) in self.members.iter().enumerate() {
                by_size.entry(member.size).or_default().members.push(at);
            }
            by_size
        });
        let first = |size| {
            let same: &OfSize = by_size.get(&size)?;
            let mut members = &same.members;
            if members.len() >= MANY {
                let by_bytes = same.by_bytes.get_or_init(|| {
                    let mut by_bytes: FxHashMap<_, Vec<_>> = FxHashMap::default();
                    for &at in members {
                        let bytes = file.get(self.members[at].offset..).unwrap_or_default();
                        by_bytes.entry(hash(size, bytes)).or_default().push(at);
                    }
                    by_bytes
                });
                members = by_bytes.get(&hash(size, data))?;
            }
            members.iter().copied().find(|&at| holds(&&self.members[at]))
        };
        (data.len()..data.len() + PADDING).filter_map(first).min().map(|at| &self.members[at])
    }
}

pub struct Archive {
    file: memmap2::Mmap,
    /// Each name's members, in archive order.
    members: FxHashMap<Vec<u8>, Named>,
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
        let mut members: FxHashMap<Vec<u8>, Named> = FxHashMap::default();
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
                members.entry(name.to_vec()).or_default().members.push(member);
            }
            offset = found.next;
        }
        Ok(Self { file, members })
    }

    /// The date of the member called `name` that holds `data`, or of the
    /// first of that name.
    fn date(&self, name: &[u8], data: &[u8]) -> Option<u64> {
        let named = self.members.get(name)?;
        // One alone needs no look at its bytes.
        let held = if named.members.len() == 1 { None } else { named.holding(&self.file, data) };
        Some(held.or(named.members.first())?.date)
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

    #[test]
    fn many_members_of_one_name_are_found_as_one_after_another_finds_them() {
        // Sizes that repeat and differ by padding, and repeated and nested contents.
        let contents: Vec<Vec<u8>> = (0..400_usize)
            .map(|n| {
                let mut bytes = vec![b'a'; 40 + n % 3 * 5];
                bytes[n % 31] = b'0' + (n / 31 % 7) as u8;
                bytes
            })
            .collect();
        let members: Vec<_> = (contents.iter().zip(0..)).map(|(bytes, date)| ("same.o", date, &bytes[..])).collect();
        let file = write(&members);
        let archive = Archive::read(file.path().to_str().unwrap(), 0, 0).unwrap();
        let prefixes = contents.iter().flat_map(|bytes| (0..12).map(|cut| &bytes[..bytes.len() - cut]));
        for data in prefixes.chain([&b""[..], b"none"]) {
            let holds = |held: &&(&str, u64, &[u8])| held.2.starts_with(data) && held.2.len() - data.len() < 8;
            let expected = members.iter().find(holds).map_or(0, |member| member.1);
            assert_eq!(archive.date(b"same.o", data), Some(expected));
        }
    }
}
