use super::IMAGE_SCN_CNT_CODE;
use bald_pe_incr_suffix_order::Runs;

// Observe publication at the suffix-run insertion boundary. There are no
// competing spans. Apply the actual code-vs-COMDAT and namespace policy,
// and keep the one eligible span directly instead of allocating run storage.
mod bald_pe_incr_suffix_order {
    #[derive(Default)]
    pub struct Runs(pub Option<(u32, u32, u64, u64)>);

    pub fn place(
        runs: &mut Runs,
        owner: u32,
        out: u32,
        (name, flags): (&[u8], u32),
        off: u64,
        end: u64,
    ) -> Result<(), String> {
        if let Some(parts) = ::bald_pe_incr_suffix_order::ordered(name, flags) {
            assert!(parts.namespace().bytes() == b".x");
            assert!(parts.suffix().bytes() == b"m");
            runs.0 = Some((owner, out, off, end));
        }
        Ok(())
    }
}

include!("../../src/publish.rs");
use bald_pe_write_plan::{Disposition, Placement};

// A single namespace across two shards. Store its only possible key
// directly, verifying that the production lookup always supplies it.
#[derive(Default)]
struct FxHashMap<K, V>(Option<(K, V)>);

struct Entry<'a, K, V>(&'a mut Option<(K, V)>, K);

impl<K: Eq, V> FxHashMap<K, V> {
    fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        assert!(self.0.as_ref().is_none_or(|(old, _)| *old == key));
        Entry(&mut self.0, key)
    }
}

impl<K, V> IntoIterator for FxHashMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::option::IntoIter<(K, V)>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<K, V> Entry<'_, K, V> {
    fn and_modify(self, change: impl FnOnce(&mut V)) -> Self {
        if let Some((_, value)) = self.0 {
            change(value);
        }
        self
    }

    fn or_insert(self, value: V) {
        self.0.get_or_insert((self.1, value));
    }
}

struct Header {
    characteristics: u32,
}

struct CoffObject<'a> {
    name: &'a [u8],
    sections: [Header; 1],
}

impl CoffObject<'_> {
    fn section_name_at(&self, index: usize) -> &[u8] {
        assert!(index == 0);
        self.name
    }
}

include!("../../../bald-pe-incr-record/src/registries.rs");

#[kani::proof]
#[kani::unwind(6)]
fn private_code_stays_in_suffix_order_after_replacement() {
    let code: bool = kani::any();
    let keep: bool = kani::any();
    let comdat: bool = kani::any();
    let flags =
        if code { IMAGE_SCN_CNT_CODE } else { 0x40 } | if comdat { bald_coff_types::IMAGE_SCN_LNK_COMDAT } else { 0 };
    let old = CoffObject { name: b".x$a", sections: [Header { characteristics: flags }] };
    let retained = CoffObject { name: b".x$m", sections: [Header { characteristics: flags }] };
    let mut a = Registries::default();
    let mut b = Registries::default();
    let disposition = if keep { Disposition::Retained } else { Disposition::Discarded };
    a.note(&old, &[Placement { disposition, ..Placement::default() }]);
    b.note(&retained, &[Placement::default()]);
    let groups = if kani::any() { a.merge(b) } else { b.merge(a) }.repeated();

    // A retained contribution of a changed object. No owner outside
    // this patch constrains its new slot. Later placements must see it.
    let owner: u32 = kani::any();
    let out: u32 = kani::any();
    let start: u64 = kani::any();
    let size: u64 = kani::any();
    kani::assume(size > 0 && size <= u64::MAX - start);
    let mut runs = Runs::default();
    let published = publish_suffix(&mut runs, &groups, owner, out, (retained.name, flags), start, size);
    assert!(published.is_ok());
    let table = !code && keep;
    let expected = (!table && !(code && comdat)).then_some((owner, out, start, start + size));
    assert!(runs.0 == expected);
    assert!(groups.len() == usize::from(table));
    kani::cover!(code && !comdat && keep, "two private code sections");
    kani::cover!(code && !comdat && !keep, "one private code section deleted");
    kani::cover!(code && comdat, "COMDAT code moves independently");
    kani::cover!(table && !comdat, "data reflow owns a repeated registry");
    kani::cover!(!code && !keep, "discarded data is not a participant");
}
