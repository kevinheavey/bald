//! A moved function can leave a single near jump at its old entry.
//! Require the prior live body (or its already verified forwarding jump)
//! and associate both entries with the same current strong definition.
use crate::{Error, Locations};
use bald_validate_elf::{Elf, Rela};
use bald_validate_history::forward::{Identity, JumpError, checked_jump, route};
use std::collections::BTreeMap;

#[derive(Default, Debug)]
pub struct Forwarders {
    // Distinct, non-overlapping strong functions at their own entry addresses.
    functions: BTreeMap<u64, (Identity, bool)>,
    jumps: BTreeMap<u64, u64>,
    ibt: bool,
}

impl Forwarders {
    pub(super) fn collect(objects: &[Elf<'_>], image: &Elf<'_>, locations: &Locations) -> Result<Self, Error> {
        let mut candidates = BTreeMap::new();
        for (file, obj) in objects.iter().enumerate() {
            for (sym, identity) in bald_validate_history::forward::candidates(file, obj) {
                let Some(loc) = locations.get(&(file, sym.section)) else { continue };
                let Some(pc) = loc.address.checked_add(sym.value) else { continue };
                let moved = match image.sections[loc.output].name {
                    b".text" => false,
                    b".bald.text" => true,
                    _ => continue,
                };
                candidates.entry(pc).and_modify(|v| *v = None).or_insert(Some((identity, moved)));
            }
        }
        let functions = candidates.into_iter().filter_map(|(pc, c)| Some((pc, c?))).collect();
        let ibt = bald_validate_elf::properties::ibt(image).map_err(|e| Error::Contradiction(e.to_string()))?;
        Ok(Self { functions, jumps: BTreeMap::new(), ibt })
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
            let code = if self.ibt {
                bytes[i..]
                    .strip_prefix(&[0xf3, 0x0f, 0x1e, 0xfa])
                    .ok_or_else(|| Error::Contradiction("missing forwarding ENDBR64".into()))?
            } else {
                &bytes[i..]
            };
            let [0xe9, a, b, c, d, ..] = code else {
                return Err(Error::Contradiction("unexplained bytes in re-placed code".into()));
            };
            let Some(old) = previous else {
                return Err(Error::Unsupported("forwarding jump requires prior image".into()));
            };
            let overflow = || Error::Contradiction("forwarding jump overflow".into());
            let site = pc.checked_add(i as u64).ok_or_else(overflow)?;
            let valid = checked_jump(
                site,
                self.ibt,
                [*a, *b, *c, *d],
                old.jumps.get(&site).copied(),
                |pc| old.functions.get(&pc).map(|(name, _)| name),
                |pc| self.functions.get(&pc).map(|(name, moved)| (name, *moved)),
            );
            let invalid = || Error::Contradiction(format!("invalid forwarding jump at {site:#x}"));
            let target = valid.map_err(|why| match why {
                JumpError::Overflow => overflow(),
                JumpError::WrongBody => invalid(),
            })?;
            if self.jumps.insert(site, target).is_some() {
                return Err(invalid());
            }
            i += if self.ibt { 9 } else { 5 };
        }
        Ok(())
    }

    /// Each retired function can contain one jump at its old entry, followed
    /// only by traps. The caller has already verified the slot bounds and
    /// the trap fill. Check both endpoints using the same rules as for
    /// static links, before permitting any caller to retain its old field.
    pub fn collected(
        objects: &[Elf<'_>],
        image: &Elf<'_>,
        locations: &Locations,
        jumps: &[(u64, &Identity, &[u8])],
    ) -> Result<Self, Error> {
        if jumps.is_empty() {
            return Ok(Self::default());
        }
        let mut old = Self::default();
        let mut current = Self::collect(objects, image, locations)?;
        for &(pc, name, code) in jumps {
            old.functions.insert(pc, (name.clone(), false));
            current.record(pc, code, Some(&old))?;
        }
        Ok(current)
    }

    /// Each pair has a verified old entry, near jump and same-name current body.
    pub fn entries(&self) -> impl Iterator<Item = (u64, u64, &[u8])> {
        self.jumps.iter().flat_map(|(&site, &body)| {
            self.functions[&body].0.exports().iter().map(move |name| (site, body, name.as_slice()))
        })
    }

    pub fn needs_decode(&self, base: u64) -> bool {
        !self.jumps.is_empty() && self.functions.contains_key(&base)
    }

    /// The caller decodes both versions of the whole calling function.
    /// A PLT32 direct call/jump may still lead to an old entry provided
    /// that jump takes it to exactly the selected definition. Every other
    /// field, including function addresses, needs the canonical address.
    pub fn route(&self, direct: &BTreeMap<u64, u64>, r: &Rela, canonical: u64) -> u64 {
        route(r, canonical, |off| direct.get(&off).copied(), |pc| self.jumps.get(&pc).copied())
    }
}

#[test]
fn jumps_require_history_identity_and_direct_call_fields() {
    let pc = 0x1000;
    let dest = 0x2000;
    let direct = BTreeMap::from([(1, pc)]);
    let old = Forwarders {
        functions: BTreeMap::from([(pc, (Identity::Global(vec![b"a".to_vec()]), false))]),
        ..Forwarders::default()
    };
    let mut current = Forwarders {
        functions: BTreeMap::from([(dest, (Identity::Global(vec![b"b".to_vec()]), true))]),
        ..Forwarders::default()
    };
    let code = [0xe9, 0xfb, 0x0f, 0, 0, 0xcc];
    assert!(matches!(current.record(pc, &code, None), Err(Error::Unsupported(_))));
    assert!(matches!(current.record(pc, &code, Some(&old)), Err(Error::Contradiction(_))));
    current.functions.insert(dest, (Identity::Global(vec![b"a".to_vec()]), true));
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

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn a_forwarded_call_preserves_the_original_name() {
    // At an arbitrary step the previous verified site names a live body
    // directly or through its one recorded jump. The new displacement
    // and current body's name and address are independent.
    let site: u64 = kani::any();
    let previous: Option<u64> = kani::any();
    let original: [u8; 2] = kani::any();
    let body: u64 = kani::any();
    let name: [u8; 2] = kani::any();
    let moved: bool = kani::any();
    let present: bool = kani::any();
    let rel: i32 = kani::any();
    let old_body = match previous {
        Some(pc) => pc,
        None => site,
    };
    let ibt: bool = kani::any();
    let approved = checked_jump(
        site,
        ibt,
        rel.to_le_bytes(),
        previous,
        |pc| (present && pc == old_body).then_some(&original),
        |pc| (pc == body).then_some((&name, moved)),
    )
    .ok();
    let next = i128::from(site) + if ibt { 9 } else { 5 };
    let valid = next <= i128::from(u64::MAX) && next + i128::from(rel) == i128::from(body);
    let same_body = valid && present && moved && name == original;
    assert!(approved == same_body.then_some(body));

    let call = Rela { section: 1, offset: kani::any(), kind: kani::any(), symbol: 1, addend: kani::any() };
    let dest: u64 = kani::any();
    let direct = |off| (off == 1).then_some(site);
    let routed = route(&call, dest, direct, |pc| if pc == site { approved } else { None });
    let allowed = call.kind == 4 && call.addend == -4 && call.offset == 1 && same_body && body == dest;
    assert!(routed == if allowed { site } else { dest });
    kani::cover!(previous.is_none() && allowed && site != body, "first forwarding jump");
    kani::cover!(previous.is_some_and(|p| p != body) && allowed && rel < -5, "retargeted backward call");
    kani::cover!(present && moved && valid && name != original && approved.is_none(), "same site, new identity");
}
