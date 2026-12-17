use super::{OutputSectionId, S_REGULAR, S_THREAD_LOCAL_ZEROFILL, S_ZEROFILL};
use bald_macho_core::SectionExtent;
type NameId = usize;

// Borrow literal names rather than allocating strings. If an existing
// output is missed the extra entry alone violates the contract, regardless
// of what the empty section would be called.
struct OutSec {
    segname: &'static str,
    sectname: &'static str,
    addr: u64,
    extent: SectionExtent,
    zerofill: bool,
}
fn output_section(_: &str, _: &str, _: u32, _: u32, _: u64) -> OutSec {
    OutSec { segname: "", sectname: "", addr: 0, extent: 0.into(), zerofill: false }
}

// An existing section must never be appended to. Keep the original
// pair in a fixed array and count any attempt to grow the list.
// Check each length before resolving either address.
struct Vec<T> {
    pair: [T; 2],
    added: usize,
}
impl<T> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.pair
    }
}
impl<T> Vec<T> {
    fn push(&mut self, _: T) {
        self.added += 1;
    }
    fn len(&self) -> usize {
        self.pair.len() + self.added
    }
}

// One section rename and one segment rename, with the lookup result
// determined by equality of the actual keys. No hash table allocation.
mod bald_macho_section_renames {
    use ::bald_macho_section_renames::const_data;

    #[derive(Default)]
    pub struct Map<K, V>(pub Option<(K, V)>);

    impl<K: PartialEq, V> Map<K, V> {
        fn is_empty(&self) -> bool {
            self.0.is_none()
        }

        fn get<Q: ?Sized + PartialEq>(&self, key: &Q) -> Option<&V>
        where
            K: std::borrow::Borrow<Q>,
        {
            self.0.as_ref().filter(|(k, _)| k.borrow() == key).map(|(_, v)| v)
        }
    }

    pub struct Header {
        pub data_const: Option<bool>,
        pub data_const_default: bool,
    }
    type Pair<'a> = (&'a str, &'a str);
    pub struct Routing<'a> {
        pub header: Header,
        pub sections: Map<Pair<'a>, Pair<'a>>,
        pub segments: Map<&'a str, &'a str>,
    }

    include!("../../../bald-macho-section-renames/src/rules.rs");
}

// Separate type so the same binding and resolution code can use
// the one-entry routing maps above.
struct SectionBoundary {
    name: NameId,
    section: OutputSectionId,
    end: bool,
}
include!("../../src/bind.rs");

#[kani::proof]
#[kani::unwind(14)]
fn routed_section_bounds_bracket_the_same_output() {
    use bald_macho_section_renames::{Header, Map, Routing};
    let data_const: Option<bool> = kani::any();
    let data_const_default = kani::any();
    let rename_section: bool = kani::any();
    let rename_segment: bool = kani::any();
    let routing = Routing {
        header: Header { data_const, data_const_default },
        sections: Map(rename_section.then_some((("__DATA", "__const"), ("__OTHER", "__dst")))),
        segments: Map(rename_segment.then_some(("__DATA_CONST", "__FINAL"))),
    };
    assert!(routing.segment("__DATA_CONST") == if rename_segment { "__FINAL" } else { "__DATA_CONST" });
    assert!(routing.segment("__DATA") == "__DATA");
    let raw = "__const";
    let implicit = !rename_section && data_const.unwrap_or(data_const_default);
    let (seg, sect) = if rename_section {
        ("__OTHER", "__dst")
    } else if implicit {
        (if rename_segment { "__FINAL" } else { "__DATA_CONST" }, "__const")
    } else {
        ("__DATA", raw)
    };
    let addr: u64 = kani::any();
    let size: u64 = kani::any();
    kani::assume(size <= u64::MAX - addr);
    let target = OutSec { segname: seg, sectname: sect, addr, extent: size.into(), zerofill: false };
    // A near match may share either component, in either position.
    let same_segment: bool = kani::any();
    let (segname, sectname) = if same_segment { (seg, "__alt") } else { ("__ALT", sect) };
    let decoy = OutSec { segname, sectname, addr: 0, extent: 0.into(), zerofill: false };
    let first: bool = kani::any();
    let pair = if first { [target, decoy] } else { [decoy, target] };
    let mut output = Vec { pair, added: 0 };

    let left = 0;
    let right = 1;
    let start = SectionBoundary::bind(left, "__DATA", raw, false, &mut output, &routing);
    assert!(output.len() == 2);
    let end = SectionBoundary::bind(right, "__DATA", raw, true, &mut output, &routing);
    assert!(output.len() == 2);
    assert!(start.name == left && end.name == right);
    assert!(start.section.index() == usize::from(!first) && start.section == end.section);
    assert!(start.address(&output) == addr);
    assert!(end.address(&output) == addr + size);
    kani::cover!(!first && same_segment && rename_section, "same segment before a renamed section");
    kani::cover!(first && implicit, "routed section precedes decoy");
    kani::cover!(implicit && !rename_segment && size > 0, "automatic move");
    kani::cover!(implicit && rename_segment && size > 0, "move followed by segment rename");
    kani::cover!(rename_section && data_const == Some(true) && size > 0, "rename overrides move");
    kani::cover!(rename_section && rename_segment, "two active rules");
    kani::cover!(!rename_section && !implicit && size == 0, "unchanged empty section");
}
