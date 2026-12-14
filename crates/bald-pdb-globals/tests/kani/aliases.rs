use super::PublicSymbol;

// Restrict the projection to well-formed PSI with a zero-length hash and
// two S_PUB32 records, each with a one-byte name. Decode little-endian
// fields directly, leaving format errors and diagnostics outside the model.
type Result<T> = std::result::Result<T, ()>;

macro_rules! ensure {
    ($condition:expr, $message:literal) => {
        assert!($condition);
    };
}

fn u16_at(record: &[u8], at: usize) -> Result<u16> {
    Ok(u16::from_le_bytes(record[at..at + 2].try_into().unwrap()))
}

fn u32_at(record: &[u8], at: usize) -> Result<u32> {
    Ok(u32::from_le_bytes(record[at..at + 4].try_into().unwrap()))
}

fn public_map(psi: &[u8]) -> Result<&[[u8; 4]]> {
    assert!(u32_at(psi, 0)? == 0 && u32_at(psi, 4)? == 8);
    Ok(psi[28..].as_chunks::<4>().0)
}

fn record_at(global: &[u8], offset: u32) -> Result<&[u8]> {
    let at = offset as usize;
    Ok(&global[at..at + 2 + usize::from(u16_at(global, at)?)])
}

fn name(record: &[u8], at: usize) -> Result<&[u8]> {
    assert!(record[at] != 0 && record[at + 1] == 0);
    Ok(&record[at..at + 1])
}

// One alias requests exactly one lookup key. Model its hash table by a
// single slot, retaining the production keys, comparisons and value updates.
mod rustc_hash {
    pub struct FxHashMap<K, V>((K, V));

    impl<K, V> FromIterator<(K, V)> for FxHashMap<K, V> {
        fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
            let mut iter = iter.into_iter();
            let entry = iter.next().unwrap();
            assert!(iter.next().is_none());
            Self(entry)
        }
    }

    impl<K: Eq, V> FxHashMap<K, V> {
        pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
            (key == &self.0.0).then_some(&mut self.0.1)
        }
    }

    impl<K: Eq, V> std::ops::Index<&K> for FxHashMap<K, V> {
        type Output = V;
        fn index(&self, key: &K) -> &V {
            assert!(key == &self.0.0);
            &self.0.1
        }
    }
}

include!("../../src/globals/aliases.rs");

fn key(name: &[u8]) -> u128 {
    assert!(name.len() == 1);
    u128::from(name[0])
}

fn encode(bytes: &mut [u8], name: u8, section: u16, offset: u32, flag: bool) {
    bytes[0] = 14;
    bytes[2] = 14;
    bytes[3] = 17;
    bytes[4] = if flag { 2 } else { 0 };
    bytes[8..12].copy_from_slice(&offset.to_le_bytes());
    bytes[12..14].copy_from_slice(&section.to_le_bytes());
    bytes[14] = name;
}

#[kani::proof]
#[kani::unwind(5)]
fn alias_inherits_the_exact_edited_or_retained_provider() {
    let mut psi = [0u8; 36];
    psi[4] = 8;
    psi[32] = 16;
    let mut global = [0u8; 32];
    // A non-provider comes first, before or at the requested address.
    // The target may be there or later, including another section.
    let section: u16 = kani::any();
    let offset: u32 = kani::any();
    let old_section: u16 = kani::any();
    let old_offset: u32 = kani::any();
    kani::assume(section != 0 && (section < old_section || (section == old_section && offset <= old_offset)));
    let retained: bool = kani::any();
    let first = if kani::any() { offset.saturating_sub(1) } else { offset };
    encode(&mut global[..16], b'x', section, first, !retained);
    encode(&mut global[16..], b't', old_section, old_offset, retained);
    let target: bool = kani::any();
    let edited = PublicSymbol {
        name: if target { b"t" } else { b"x" },
        section: kani::any(),
        offset: kani::any(),
        function: kani::any(),
    };
    let hit = target && edited.section == section && edited.offset == offset;
    let prior = old_section == section && old_offset == offset;
    let fallback: bool = kani::any();
    let expected = if hit {
        edited.function
    } else if prior {
        retained
    } else {
        fallback
    };
    // A preceding edited definition at the same address must neither
    // satisfy the alias nor prevent a later exact match.
    let mut publics = Vec::with_capacity(3);
    publics.push(PublicSymbol { name: b"z", section, offset, function: kani::any() });
    publics.push(edited);
    let alias = PublicSymbol { name: b"a", section, offset, function: fallback };
    let aliases = PublicAliases { symbols: vec![(alias, key(b"t"))], name_key: key };
    assert!(aliases.append(&mut publics, &psi, &global).is_ok());
    assert!(publics.len() == 3);
    let result = &publics[2];
    assert!(result.name == b"a" && result.section == section && result.offset == offset);
    assert!(result.function == expected);
    kani::cover!(hit && prior && retained && !expected, "patched data replaces retained function");
    kani::cover!(hit && prior && !retained && expected, "patched function replaces retained data");
    kani::cover!(
        !target && publics[1].section == section && publics[1].offset == offset && expected,
        "same address, different name"
    );
    kani::cover!(!hit && first == offset && prior && retained, "retained provider follows co-located data");
    kani::cover!(!hit && !prior && retained && !fallback, "provider present only at the wrong address");
}
