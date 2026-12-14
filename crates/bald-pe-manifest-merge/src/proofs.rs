use super::{ASSEMBLY, REPEATED, SINGLE};

include!("rules.rs");

// Both parsed trees have a single path with a single attribute at the
// leaf. Store that shape on the stack. Each parent receives at most
// one child, so an append is observable via the count and its contents
// are never read by the merge. Only an unrelated namespace should append.
#[derive(Default, PartialEq)]
struct Name(&'static str);
impl Name {
    fn as_str(&self) -> &str {
        self.0
    }
}
#[derive(Default)]
struct Element<'a> {
    namespace: &'static str,
    name: Name,
    text: Option<&'static str>,
    attributes: Attributes,
    children: Children<'a>,
}

type Attribute = (&'static str, u8);
#[derive(Default)]
struct Attributes(Option<Attribute>);
impl Attributes {
    fn iter(&self) -> std::option::Iter<'_, Attribute> {
        self.0.iter()
    }
    fn contains(&self, item: &Attribute) -> bool {
        self.0.as_ref() == Some(item)
    }
    fn len(&self) -> usize {
        usize::from(self.0.is_some())
    }
    fn push(&mut self, item: Attribute) {
        assert!(self.0.is_none());
        self.0 = Some(item);
    }
}
impl IntoIterator for Attributes {
    type Item = Attribute;
    type IntoIter = std::option::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}
#[derive(Default)]
struct Children<'a> {
    first: Option<&'a mut Element<'a>>,
    appended: bool,
}
impl<'a> Children<'a> {
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn len(&self) -> usize {
        usize::from(self.first.is_some()) + usize::from(self.appended)
    }
    fn iter(&self) -> std::option::IntoIter<&Element<'a>> {
        assert!(!self.appended);
        self.first.as_deref().into_iter()
    }
    fn iter_mut(&mut self) -> std::option::IntoIter<&mut Element<'a>> {
        assert!(!self.appended);
        self.first.as_deref_mut().into_iter()
    }
    fn push(&mut self, _: Element<'_>) {
        assert!(!self.appended);
        self.appended = true;
    }
}
impl<'a, 'b> IntoIterator for &'b Children<'a> {
    type Item = &'b Element<'a>;
    type IntoIter = std::option::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<'a> IntoIterator for Children<'a> {
    type Item = Element<'a>;
    type IntoIter = std::option::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        assert!(!self.appended);
        self.first.map(std::mem::take).into_iter()
    }
}

const FOREIGN: &str = "urn:other";
const VERSIONS: [&str; 3] =
    ["urn:schemas-microsoft-com:asm.v1", "urn:schemas-microsoft-com:asm.v2", "urn:schemas-microsoft-com:asm.v3"];
macro_rules! node {
    ($ns:expr, $name:literal, $child:expr) => {
        Element {
            name: Name($name),
            namespace: $ns,
            children: Children { first: Some(&mut $child), appended: false },
            ..Element::default()
        }
    };
}
// Contract the two empty security/requestedPrivileges wrappers between
// trustInfo and its level. They inherit the same namespace and use the
// same singleton dispatch. Check these preconditions in the proof.
macro_rules! trust {
    ($ns:expr,$level:expr) => {
        node!(
            VERSIONS[0],
            "assembly",
            node!(
                $ns,
                "trustInfo",
                Element {
                    name: Name("requestedExecutionLevel"),
                    namespace: $ns,
                    attributes: Attributes(Some(("level", $level))),
                    ..Element::default()
                }
            )
        )
    };
}

// Verify at compile time that length and endpoint bytes distinguish all
// names and URIs used here. Avoid unrolling a 32-byte comparison at
// each level of the recursive XML walk.
const _: () = {
    let groups: &[&[&str]] = &[
        SINGLE,
        REPEATED,
        ASSEMBLY_VERSIONS,
        &VERSIONS,
        &[FOREIGN],
        &["assembly", "trustInfo", "security", "requestedPrivileges", "requestedExecutionLevel", "level"],
    ];
    let mut i = 0;
    while i < groups.len() {
        let mut a = 0;
        while a < groups[i].len() {
            let left = groups[i][a].as_bytes();
            assert!(!left.is_empty());
            let mut j = 0;
            while j < groups.len() {
                let mut b = 0;
                while b < groups[j].len() {
                    let right = groups[j][b].as_bytes();
                    if left.len() == right.len()
                        && left[0] == right[0]
                        && left[left.len() - 1] == right[right.len() - 1]
                    {
                        let mut k = 0;
                        while k < left.len() {
                            assert!(left[k] == right[k]);
                            k += 1;
                        }
                    }
                    b += 1;
                }
                j += 1;
            }
            a += 1;
        }
        i += 1;
    }
};
#[allow(dead_code, reason = "called by kani::stub")]
fn exact_bytes<T: PartialEq<U>, U>(a: &[T], b: &[U]) -> bool {
    a.len() == b.len() && a[0] == b[0] && a[a.len() - 1] == b[b.len() - 1]
}

#[kani::proof]
#[kani::unwind(9)]
#[kani::stub(<[u8] as std::prelude::v1::PartialEq<[u8]>>::eq, exact_bytes)]
fn schema_versions_share_one_execution_level() {
    let a = kani::any_where(|n: &usize| *n < 3);
    let b = kani::any_where(|n: &usize| *n < 3);
    // Execution level values need only support equality.
    let (x, y) = (kani::any::<u8>(), kani::any::<u8>());
    let mut into = trust!(VERSIONS[a], x);
    let unrelated: bool = kani::any();
    let namespace = if unrelated { FOREIGN } else { VERSIONS[b] };
    let from = trust!(namespace, y);
    assert!(SINGLE.contains(&"security") && SINGLE.contains(&"requestedPrivileges"));
    let accepted = merge_into(&mut into, from).is_some();
    if unrelated {
        assert!(accepted && into.children.appended);
    } else {
        assert!(accepted == (x == y));
    }
    if accepted {
        let mut parent = &into;
        for name in ["trustInfo", "requestedExecutionLevel"] {
            assert!(parent.children.len() == 1 + usize::from(unrelated && name == "trustInfo"));
            parent = parent.children.first.as_deref().unwrap();
            assert!(parent.name.0 == name && parent.namespace == VERSIONS[a]);
        }
        assert!(parent.attributes.len() == 1);
        assert!(parent.attributes.0 == Some(("level", x)));
    }
    kani::cover!(a == 2 && b == 1 && !accepted, "v2 conflicts with v3");
    kani::cover!(unrelated && x != y, "foreign namespace is not an assembly conflict");
    kani::cover!(!unrelated && a == 2 && b == 0 && accepted, "v1 folds into v3");
    kani::cover!(a == b && !accepted, "same version conflict");
    kani::cover!(!unrelated && a == 0 && b == 2 && accepted, "reverse order");
}
