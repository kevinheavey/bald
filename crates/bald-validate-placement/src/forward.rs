//! A moved function can leave a single near jump at its old entry.
//! Require the prior live body (or its already verified forwarding jump)
//! and associate both entries with the same current strong definition.
use crate::{Error, Locations};
use bald_validate_elf::{Elf, Rela};
use std::collections::BTreeMap;

#[derive(Default, Debug)]
pub struct Forwarders {
    // Exactly one named strong function occupying the whole contribution.
    functions: BTreeMap<u64, (Vec<u8>, bool)>,
    jumps: BTreeMap<u64, u64>,
}

impl Forwarders {
    pub(super) fn collect(objects: &[Elf<'_>], image: &Elf<'_>, locations: &Locations) -> Self {
        let mut candidates = BTreeMap::new();
        for (file, obj) in objects.iter().enumerate() {
            for sym in &obj.symbols {
                let Some(loc) = locations.get(&(file, sym.section)) else { continue };
                if (sym.bind, sym.kind, sym.value) != (1, 2, 0)
                    || sym.name.is_empty()
                    || sym.size < 5
                    || sym.size != obj.sections[sym.section].size
                {
                    continue;
                }
                let moved = match image.sections[loc.output].name {
                    b".text" => false,
                    b".bald.text" => true,
                    _ => continue,
                };
                candidates.entry(loc.address).and_modify(|v| *v = None).or_insert(Some((sym.name, moved)));
            }
        }
        let functions =
            candidates.into_iter().filter_map(|(pc, c)| c.map(|(name, moved)| (pc, (name.to_vec(), moved)))).collect();
        Self { functions, jumps: BTreeMap::new() }
    }

    pub(super) fn record(&mut self, pc: u64, bytes: &[u8], previous: Option<&Self>) -> Result<(), Error> {
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == 0xcc {
                i += 1;
                continue;
            }
            // Adjacent retired functions can share one gap. Each jump
            // independently needs a prior entry and a current body.
            let [0xe9, a, b, c, d, ..] = &bytes[i..] else {
                return Err(Error::Contradiction("unexplained bytes in re-placed code".into()));
            };
            let Some(old) = previous else {
                return Err(Error::Unsupported("forwarding jump requires prior image".into()));
            };
            let overflow = || Error::Contradiction("forwarding jump overflow".into());
            let site = pc.checked_add(i as u64).ok_or_else(overflow)?;
            let target = site
                .checked_add(5)
                .and_then(|next| next.checked_add_signed(i32::from_le_bytes([*a, *b, *c, *d]).into()))
                .ok_or_else(overflow)?;
            let prior = old.jumps.get(&site).copied().unwrap_or(site);
            if !matches!((old.functions.get(&prior),self.functions.get(&target)),
                    (Some((before,_)),Some((after,true))) if before==after)
                || self.jumps.insert(site, target).is_some()
            {
                return Err(Error::Contradiction(format!("invalid forwarding jump at {site:#x}")));
            }
            i += 5;
        }
        Ok(())
    }

    /// Each released slot can contain one jump at its old entry, followed
    /// only by traps. The caller has already verified the slot bounds and
    /// the trap fill. Check both endpoints using the same rules as for
    /// static links, before permitting any caller to retain its old field.
    pub fn collected(
        objects: &[Elf<'_>],
        image: &Elf<'_>,
        locations: &Locations,
        jumps: &[(u64, &[u8], &[u8; 5])],
    ) -> Result<Self, Error> {
        if jumps.is_empty() {
            return Ok(Self::default());
        }
        let mut old = Self::default();
        let mut current = Self::collect(objects, image, locations);
        for &(pc, name, code) in jumps {
            old.functions.insert(pc, (name.to_vec(), false));
            current.record(pc, code, Some(&old))?;
        }
        Ok(current)
    }

    pub fn needs_decode(&self, base: u64) -> bool {
        !self.jumps.is_empty() && self.functions.contains_key(&base)
    }

    /// The caller decodes both versions of the whole calling function.
    /// A PLT32 direct call/jump may still lead to an old entry provided
    /// that jump takes it to exactly the selected definition. Every other
    /// field, including function addresses, needs the canonical address.
    pub fn route(&self, direct: &BTreeMap<u64, u64>, r: &Rela, canonical: u64) -> u64 {
        if (r.kind, r.addend) == (4, -4)
            && let Some(&via) = direct.get(&r.offset)
            && self.jumps.get(&via) == Some(&canonical)
        {
            return via;
        }
        canonical
    }
}

#[test]
fn jumps_require_history_identity_and_direct_call_fields() {
    let pc = 0x1000;
    let dest = 0x2000;
    let direct = BTreeMap::from([(1, pc)]);
    let old = Forwarders { functions: BTreeMap::from([(pc, (b"a".to_vec(), false))]), ..Forwarders::default() };
    let mut current =
        Forwarders { functions: BTreeMap::from([(dest, (b"b".to_vec(), true))]), ..Forwarders::default() };
    let code = [0xe9, 0xfb, 0x0f, 0, 0, 0xcc];
    assert!(matches!(current.record(pc, &code, None), Err(Error::Unsupported(_))));
    assert!(matches!(current.record(pc, &code, Some(&old)), Err(Error::Contradiction(_))));
    current.functions.insert(dest, (b"a".to_vec(), true));
    current.record(pc, &code, Some(&old)).unwrap();
    let call = Rela { section: 1, offset: 1, kind: 4, symbol: 1, addend: -4 };
    assert_eq!(current.route(&direct, &call, dest), pc);
    assert_eq!(current.route(&BTreeMap::new(), &call, dest), dest);
    assert_eq!(current.route(&direct, &call, dest + 1), dest + 1);
    for kind in [1, 2, 24] {
        assert_eq!(current.route(&direct, &Rela { kind, ..call }, dest), dest);
    }
    assert_eq!(current.route(&direct, &Rela { addend: 0, ..call }, dest), dest);
}
