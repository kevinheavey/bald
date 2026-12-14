/// New alias publics paired with their providers' name keys.
pub struct PublicAliases<'a> {
    pub symbols: Vec<(PublicSymbol<'a>, u128)>,
    pub name_key: fn(&[u8]) -> u128,
}

struct PendingAlias<'a> {
    spelling: &'a [u8],
    address: (u16, u32),
    target: u128,
    fallback: bool,
}
impl<'a> PendingAlias<'a> {
    fn finish(self, resolved: Option<bool>) -> PublicSymbol<'a> {
        let (section, offset) = self.address;
        PublicSymbol { name: self.spelling, section, offset, function: resolved.unwrap_or(self.fallback) }
    }
}
impl<'a> PublicAliases<'a> {
    /// Prefer this patch's definitions, then binary-search the old PSI address
    /// map. Only records at the alias's address need their names checked.
    pub fn append(self, publics: &mut Vec<PublicSymbol<'a>>, psi: &[u8], global: &[u8]) -> Result<()> {
        let Self { symbols, name_key } = self;
        let mut changed: rustc_hash::FxHashMap<_, _> =
            symbols.iter().map(|(p, key)| ((*key, p.section, p.offset), None)).collect();
        for p in publics.iter() {
            if let Some(function) = changed.get_mut(&(name_key(p.name), p.section, p.offset)) {
                *function = Some(p.function);
            }
        }
        let map = public_map(psi)?;
        let record = |entry: &[u8; 4]| -> Result<_> {
            let record = record_at(global, u32::from_le_bytes(*entry))?;
            ensure!(u16_at(record, 2)? == 0x110e, "expected S_PUB32");
            Ok(((u16_at(record, 12)?, u32_at(record, 8)?), record))
        };
        for (PublicSymbol { name: spelling, section, offset, function: fallback }, target) in symbols {
            let pending = PendingAlias { spelling, address: (section, offset), target, fallback };
            let mut resolved = changed[&(pending.target, section, offset)];
            if resolved.is_none() {
                let address = pending.address;
                let (mut lo, mut hi) = (0, map.len());
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    if record(&map[mid])?.0 < address {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                for entry in &map[lo..] {
                    let (at, bytes) = record(entry)?;
                    if at != address {
                        break;
                    }
                    if name_key(name(bytes, 14)?) == pending.target {
                        resolved = Some(u32_at(bytes, 4)? & 2 != 0);
                        break;
                    }
                }
            }
            publics.push(pending.finish(resolved));
        }
        Ok(())
    }
}
