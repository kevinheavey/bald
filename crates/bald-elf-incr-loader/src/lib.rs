#![forbid(unsafe_code)]

pub mod capture;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_relink_reuse::{Key, Session};
use std::sync::Arc;
const MAGIC: &[u8; 8] = b"BCETLDRS";
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoaderSite<Row> {
    pub section: u32,
    pub ordinal: u32,
    pub address: u64,
    /// RELA row coordinate (an absolute file offset in the cache), or None for packed RELR.
    pub row: Option<Row>,
}
/// A cached site with an absolute RELA file offset, or a packed RELR site.
pub type Site = LoaderSite<u64>;

#[derive(PartialEq, Eq)]
struct RuntimeAddress(u64);
struct RelaFileOffset(u64);
struct CheckedSite {
    address: RuntimeAddress,
    row: Option<RelaFileOffset>,
}
impl Site {
    fn checked(self) -> Option<CheckedSite> {
        self.address.checked_add(8)?;
        let row = if let Some(offset) = self.row {
            offset.checked_add(24)?;
            Some(RelaFileOffset(offset))
        } else {
            None
        };
        Some(CheckedSite { address: RuntimeAddress(self.address), row })
    }
}
fn number(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}
fn key(generation: [u8; 16], path: &str, member: &str) -> [u8; 16] {
    let mut key = Key::default();
    key.bytes(b"elf-cet-loader-source");
    key.bytes(&generation);
    key.bytes(path.as_bytes());
    key.bytes(member.as_bytes());
    key.finish()
}
pub fn load(session: &Session, generation: [u8; 16], path: &str, member: &str) -> Option<Arc<[u8]>> {
    session.retained(key(generation, path, member))
}
pub fn encode(sites: Vec<Site>) -> Option<Vec<u8>> {
    encode_sites(sites, |offset| (offset != u64::MAX).then_some(offset))
}

fn encode_sites<Row>(mut sites: Vec<LoaderSite<Row>>, offset: impl Fn(Row) -> Option<u64>) -> Option<Vec<u8>> {
    sites.sort_unstable_by_key(|site| (site.section, site.ordinal));
    let mut bytes = Vec::with_capacity(16usize.checked_add(sites.len().checked_mul(24)?)?);
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&(sites.len() as u64).to_le_bytes());
    for site in sites {
        let row = match site.row {
            Some(row) => offset(row)?,
            None => u64::MAX,
        };
        bytes.extend_from_slice(&record(site.section, site.ordinal, site.address, row));
    }
    View::parse(&bytes)?;
    Some(bytes)
}
#[inline(always)]
fn record(section: u32, ordinal: u32, address: u64, row: u64) -> [u8; 24] {
    let mut record = [0; 24];
    record[..4].copy_from_slice(&section.to_le_bytes());
    record[4..8].copy_from_slice(&ordinal.to_le_bytes());
    record[8..16].copy_from_slice(&address.to_le_bytes());
    record[16..].copy_from_slice(&row.to_le_bytes());
    record
}
#[derive(Clone, Copy)]
pub struct View<'a> {
    bytes: &'a [u8],
}
impl<'a> View<'a> {
    pub fn parse(bytes: &'a [u8]) -> Option<Self> {
        if bytes.get(..8)? != MAGIC {
            return None;
        }
        let count = usize::try_from(number(bytes.get(8..16)?)).ok()?;
        let rows = bytes.get(16..)?;
        if rows.len() != count.checked_mul(24)? {
            return None;
        }
        Self::ordered(rows.as_chunks::<24>().0).then_some(Self { bytes: rows })
    }
    /// Whether every row is valid and their keys increase.
    fn ordered(rows: &[[u8; 24]]) -> bool {
        let mut previous = None;
        for row in rows {
            previous = Self::follow(previous, row);
            if previous.is_none() {
                return false;
            }
        }
        true
    }
    /// The key of a valid row whose key is above the previous one.
    #[inline(always)]
    fn follow(previous: Option<(u32, u32)>, row: &[u8; 24]) -> Option<(u32, u32)> {
        let site = Self::site(row);
        let current = (site.section, site.ordinal);
        if previous.is_some_and(|old| old >= current) {
            return None;
        }
        site.checked()?;
        Some(current)
    }
    fn site(row: &[u8; 24]) -> Site {
        Site {
            section: Le::get_at::<u32>(row, 0),
            ordinal: Le::get_at::<u32>(row, 4),
            address: number(&row[8..16]),
            row: (number(&row[16..]) != u64::MAX).then(|| number(&row[16..])),
        }
    }
    pub fn get(&self, section: u32, ordinal: u32) -> Option<Site> {
        let rows = self.bytes.as_chunks::<24>().0;
        let index = rows
            .binary_search_by_key(&(section, ordinal), |row| {
                let site = Self::site(row);
                (site.section, site.ordinal)
            })
            .ok()?;
        Some(Self::site(&rows[index]))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Repair {
    Unchanged,
    Write { offset: u64, addend: u64 },
}
impl Repair {
    pub fn metadata(self) -> Option<(u64, u64)> {
        match self {
            Self::Unchanged => None,
            Self::Write { offset, addend } => Some((offset, addend)),
        }
    }
}
/// Check the one exact loader row, including its current selected S+A.
/// Packed RELR owns no independent addend: its image field is repaired by
/// the caller's authenticated last-writer byte mask instead.
pub fn repair(site: Site, image: &[u8], address: u64, old: u64, new: u64) -> Option<Repair> {
    repair_checked(site.checked()?, image, RuntimeAddress(address), old, new)
}
fn repair_checked(site: CheckedSite, image: &[u8], address: RuntimeAddress, old: u64, new: u64) -> Option<Repair> {
    if site.address != address {
        return None;
    }
    let Some(RelaFileOffset(offset)) = site.row else {
        return Some(Repair::Unchanged);
    };
    let start = usize::try_from(offset).ok()?;
    let row = image.get(start..start.checked_add(24)?)?;
    if number(&row[..8]) != address.0
        || number(&row[8..16]) != u64::from(bald_elf_types::R_X86_64_RELATIVE)
        || number(&row[16..]) != old
    {
        return None;
    }
    Some(if old != new { Repair::Write { offset: offset + 16, addend: new } } else { Repair::Unchanged })
}
