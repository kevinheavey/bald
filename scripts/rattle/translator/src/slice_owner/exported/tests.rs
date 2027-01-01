mod differential;
mod pattern_core;
mod public_driver;
mod records;
mod standalone;
mod storage;
use super::*;
use crate::graph;

#[test]
#[ignore = "requires locked byte string dependency and its test metadata"]
fn locked_exported_views() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let key = "bstr@1.13.1";
    let graph = graph::load(repo, &[key.into()], false, &["--release".into()])?;
    let id = graph::root_key(&graph, key)?;
    let p = &graph[&id];
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    crate::emit::copy(&p.src, &src)?;
    let r = Resolver::new(&graph)?;
    r.supply_tests(&id, p)?;
    let rows = r.discover(&id, p, &src)?;
    // Alter only the compiler observations. A changed dispatch must
    // disable exactly the affected kind of key, with no source changes.
    let observed = r.byte_strings(&id, p, &src, false, "::bstr::BStr")?;
    assert_eq!(observed.matches("debug_scalar\t").count(), 2);
    let mismatched = observed.replacen("debug_scalar\t", "debug_scalar\t0.", 1);
    let Err(error) = inventory(&src, &mismatched) else { bail!("accepted different Rust Unicode version") };
    assert_eq!(error.to_string(), "different Rust Unicode version");
    for (arm, changed) in [
        ("Borrowed:replace(to_owned)", "Borrowed:replace(clone)"),
        ("Owned:move", "Owned:clone"),
        ("Owned:borrow.to_owned", "Owned:clone"),
        ("Owned+Owned:borrow.clone_into", "Owned+Owned:clone_from"),
        ("other:replace(clone)", "other:clone_into"),
        ("default:replace(clone)", "default:clone_into"),
    ] {
        let altered = observed.replacen(arm, changed, 1);
        let Err(error) = inventory(&src, &altered) else { bail!("accepted changed Cow dispatch") };
        assert_eq!(error.to_string(), "unverified Cow materialization");
    }
    for (bad, hash, order) in [
        ("core::cmp::PartialOrd::partial_cmp<[u8]>", true, false),
        ("core::option::Option::unwrap,core::cmp::PartialOrd::partial_cmp", true, false),
        ("core::hash::Hash::hash", false, true),
    ] {
        let (evidence, inv) = inventory(&src, &observed.replace(bad, "other::dispatch"))?;
        let keys = inv.vector.queries(&evidence.sites.methods["access"].0, &inv)?;
        assert_eq!((keys.query_key.is_some(), keys.ordered_key.is_some()), (hash, order));
    }
    let (_, inv) = inventory(&src, &observed)?;
    let edit = super::super::apply(&src, &id, p, &r, &rows)?.context("no public slice transformation")?;
    ensure!(edit["rule"] == "public byte slice carriers", "missing transformation");
    let details = &edit["details"];
    assert_eq!(details["comparisons"], 43);
    assert_eq!(details["exact_slice_copies"], 3);
    assert_eq!(details["debug_scalars"]["sites"], 2);
    assert_eq!(details["debug_scalars"]["unicode"], escapes::version());
    assert_eq!(details["cow_materialization"].as_object().unwrap().len(), 4);
    let copies = fs::read_to_string(src.join("impls.rs"))?;
    for input in ["s", "s.as_bytes()", "s.bytes"] {
        assert!(copies.contains(&format!("::from({input}).into_vec()")));
    }
    for test in [false, true] {
        let after = r.byte_strings(&id, p, &src, test, "::bstr::BStr")?;
        assert_eq!(after.lines().filter(|s| s.starts_with("checked_copy\t")).count(), 3);
        let hidden = after.replacen("checked_copy\t", "missing\t", 1);
        assert!(vector::verify_copies(&src, &inv, &hidden).is_err());
    }
    let comparisons = ["PartialEq", "PartialOrd"]
        .into_iter()
        .flat_map(|tr| ["[u8]", "str"].map(|other| format!("bstr::bstring::BString|core::cmp::{tr}|{other}")))
        .collect::<Vec<_>>();
    assert_eq!(details["owner_comparisons"], json!(comparisons));
    assert_eq!(details["owner_traits"], json!(["core::default::Default", "core::fmt::Debug", "core::fmt::Display"]));
    assert_eq!(details["direct_traits"], 59);
    let generated = fs::read_to_string(src.join("impls.rs"))?;
    assert_eq!(generated.matches("(@__bald_bytes $lhs:ty").count(), 5);
    assert_eq!(generated.matches("let __bald_loan = ").count(), 2);
    assert_eq!(generated.matches("PartialOrd::partial_cmp(&self.as_bytes(), &other.as_bytes())").count(), 2);
    let forwarding = details["support"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .filter(|s| s.starts_with("core::convert::AsRef::") || s.starts_with("core::convert::AsMut::"))
        .collect::<Vec<_>>();
    assert_eq!(forwarding, ["core::convert::AsMut::[u8]", "core::convert::AsRef::[u8]", "core::convert::AsRef::str"]);
    assert_eq!(details["query_key"], "bstr::bstring::BString");
    assert_eq!(details["ordered_key"], details["query_key"]);
    assert_eq!(details["boxed_bytes"], true);
    assert_eq!(details["cow"], true);
    for kind in ["Shared", "Unique", "Owned"] {
        assert_eq!(details["layouts"][kind], json!([16, 8]));
    }
    Ok(())
}

const API: &str = r#"
#[repr(transparent)]
pub struct Packet { pub(crate) data: [u8] }
impl Packet {
    pub fn read(input: &[u8])->&Self { unsafe { &*(input as *const [u8] as *const Self) } }
    pub fn edit(input: &mut [u8])->&mut Self { unsafe { &mut *(input as *mut [u8] as *mut Self) } }
    pub fn wrap(bytes:Box<[u8]>)->Box<Self>{unsafe{Box::from_raw(Box::into_raw(bytes) as *mut Self)}}
    pub fn unpack(packet:Box<Self>)->Box<[u8]>{unsafe{Box::from_raw(Box::into_raw(packet) as *mut [u8])}}
    pub fn raw(&self)->&[u8]{&self.data}
}
"#;
const BUFFER: &str = r#"
#[repr(transparent)]
pub struct Buffer { data: Vec<u8> }
impl Buffer {
    pub fn make(data:Vec<u8>)->Buffer { Buffer {data} }
    pub fn take(self)->Vec<u8> { self.data }
}
impl std::borrow::Borrow<Packet> for Buffer {
    fn borrow(&self)->&Packet { Packet::read(&self.data) }
}
impl ToOwned for Packet {
    type Owned=Buffer;
    fn to_owned(&self)->Buffer { Buffer::from(self) }
}
impl From<&Packet> for Buffer {
    fn from(v:&Packet)->Self{ Buffer::make(v.raw().to_vec()) }
}
"#;
const COMPARE: &str = r#"
macro_rules! compare {
    ($lhs:ty, $rhs:ty) => {
        impl<'a> PartialEq<$rhs> for $lhs {
            #[inline]
            fn eq(&self, other: &$rhs) -> bool {
                let other: &[u8] = other.as_ref();
                PartialEq::eq(self.raw(), other)
            }
        }
        impl<'a> PartialEq<$lhs> for $rhs {
            #[inline]
            fn eq(&self, other: &$lhs) -> bool {
                let this: &[u8] = self.as_ref();
                PartialEq::eq(this, other.raw())
            }
        }
    };
}
compare!(Packet, [u8]);
compare!(Packet, &'a [u8]);
"#;

const INPUT: &str = r#"
impl AsRef<[u8]> for Packet {
    fn as_ref(&self)->&[u8] { self.raw() }
}
pub fn search<'a,T:?Sized+AsRef<[u8]>>(input:&'a T)->&'a [u8] {input.as_ref()}
"#;

fn package(root: &Path, api: &str, owner: &str, compare: &str) -> Result<Package> {
    let src = root.join("source");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), format!("mod bytes; pub use bytes::Packet;\n{owner}\n{compare}"))?;
    fs::write(src.join("bytes.rs"), api)?;
    Ok(Package {
        src,
        edition: "2021".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Package::default()
    })
}

#[test]
fn checked_packet_roundtrip_and_renamed_client() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let owner = "type Octets = [u8];
        impl AsRef<Packet> for Octets {fn as_ref(&self)->&Packet{Packet::read(self)}}
        impl Buffer {pub fn raw(&self)->&[u8]{&self.data}}
        impl core::ops::Deref for Packet {
            type Target=[u8];
            fn deref(&self)->&[u8]{&self.data}
        }";
    let pairs = "compare!(Buffer, [u8]); compare!(Buffer, &'a [u8]);
        compare!(Buffer, str); compare!(Buffer, &'a str);
        compare!(Packet, str); compare!(Packet, &'a str);";
    let p = package(tmp.path(), API, &format!("{BUFFER}{INPUT}{owner}"), &format!("{COMPARE}{pairs}"))?;
    let dir = tmp.path().join("client");
    fs::create_dir(&dir)?;
    let input = r#"
        pub mod handles;
        pub mod constructors;
        use renamed::{Packet,Buffer};
        use std::boxed::Box as Parcel;
        pub fn read<'a>(input:&'a [u8])->&'a Packet { Packet::read(input) }
        pub fn copy(input:&[u8])->Buffer { Packet::read(input).to_owned() }
        pub fn copy_place(input:&Packet)->Buffer { (*input).to_owned() }
        pub fn lend<T: std::borrow::Borrow<Packet>>(value:&T)->&Packet {
            <T as std::borrow::Borrow<Packet>>::borrow(value)
        }
        pub fn loans(input:&[Buffer])->Vec<&Packet> {
            input.iter().map(std::borrow::Borrow::<Packet>::borrow).collect()
        }
        pub fn see<T: AsRef<Packet>>(value:&T)->&Packet { value.as_ref() }
        pub fn pass(input:&[u8])->bool { see(&&input).raw() == input }
        pub fn direct(value:&Buffer, bytes:&[u8]) -> bool {
            *value == *bytes && bytes.eq(value) && PartialEq::eq(value,bytes)
        }
        pub fn compare_text(value:&Buffer, input:&Packet, mut text:String) -> bool {
            let first = value == text.as_mut_str();
            let second = text.as_mut_str() == input;
            first && second
        }
        pub struct Other(String);
        impl Other {
            fn as_mut_str(&mut self)->&mut str { self.0.as_mut_str() }
        }
        pub fn unrelated(mut other:Other, mut text:String)->bool {
            other.as_mut_str() == text.as_mut_str()
        }
        macro_rules! condition { ($p:expr) => { ($p, stringify!($p)) }; }
        pub fn inspect(input:&Packet) -> (bool, &'static str) {
            condition!(!input.is_empty() && !input.contains(&0))
        }
        pub fn read_field<'a>(field:&&'a Packet)->&'a Packet { field }
        pub fn storage(input:&[u8])->&[u8] { renamed::search(Packet::read(input)) }
        pub fn explicit(input:&[u8])->&[u8] { renamed::search::<Packet>(Packet::read(input)) }
        pub fn twice(input:&mut [u8])->usize {
            let first=renamed::search(input).len();
            let second=renamed::search::<[u8]>(input).len();
            input.reverse();
            first+second
        }
        pub fn copied(input:Option<&Packet>)->Option<Buffer> { input.map(Packet::to_owned) }
        pub fn copied_via_trait(input:Option<&Packet>)->Option<Buffer> { input.map(ToOwned::to_owned) }
        pub fn ordinary<'a>(input:&&'a Packet)->&'a Packet { ToOwned::to_owned(input) }
        pub fn transfer(input:Box<[u8]>)->Box<[u8]> {
            let parcel:Parcel<Packet>=Packet::wrap(input);
            Packet::unpack(parcel)
        }
"#;
    fs::write(dir.join("lib.rs"), input)?;
    fs::write(
        dir.join("handles.rs"),
        r#"
        #![deny(unused_imports, unused_parens)]
        use renamed::{Packet, Buffer};
        pub fn select<'a>(x: &Option<&'a Packet>, y: &'a Packet, _: &Buffer) -> &'a Packet {
            match x { Some(word) => word, None => y }
        }
    "#,
    )?;
    fs::write(
        dir.join("constructors.rs"),
        r#"
        use renamed::{Buffer, Packet};
        pub fn bytes(_: &Packet, _: &Buffer) {}
        #[cfg(test)] pub fn read(v:&[u8]) -> &Packet { Packet::read(v) }
    "#,
    )?;
    let q = Package {
        src: dir.clone(),
        edition: p.edition.clone(),
        profile: p.profile.clone(),
        deps: BTreeSet::from(["wire".into()]),
        aliases: BTreeMap::from([("wire".into(), "renamed".into())]),
        ..Package::default()
    };
    let g = graph::Graph::from([("wire".into(), p), ("reader".into(), q)]);
    let r = Resolver::new(&g)?;
    let (label, edits) = crate::emit::generate(tmp.path(), "wire", &g["wire"], &BTreeMap::new(), &r)?;
    let report = edits.iter().find(|e| e["rule"] == "public byte slice carriers").context("missing slice rule")?;
    assert_eq!(report["details"]["comparisons"], 8);
    assert_eq!(report["details"]["exact_slice_copies"], 1);
    let support = report["details"]["support"].as_array().unwrap();
    assert!(support.contains(&json!("core::convert::AsRef::[u8]")));
    assert!(!support.contains(&json!("core::convert::AsRef::str")));
    assert!(!support.contains(&json!("core::convert::AsMut::[u8]")));
    assert_eq!(
        report["details"]["owner_comparisons"],
        json!(["wire::Buffer|core::cmp::PartialEq|[u8]", "wire::Buffer|core::cmp::PartialEq|str"])
    );
    let inputs = edits.iter().find(|e| e["rule"] == "borrowed byte inputs").context("missing byte inputs")?;
    assert_eq!(inputs["shared_carrier"], "crate::__BaldSharedPacket");
    let labels = BTreeMap::from([("wire".into(), label)]);
    let (client, changes) = crate::emit::generate(tmp.path(), "reader", &g["reader"], &labels, &r)?;
    ensure!(changes.iter().any(|e| e["rule"] == "borrowed byte string consumers"), "missing view consumer");
    let file = tmp.path().join(client.trim_start_matches("//")).join("src/lib.rs");
    let handles = fs::read_to_string(file.with_file_name("handles.rs"))?;
    assert!(handles.contains("use renamed::{        Buffer};"), "{handles}");
    assert!(handles.contains("Some(word) => *(word),"), "{handles}");
    let constructors = fs::read_to_string(file.with_file_name("constructors.rs"))?;
    assert!(constructors.contains("use renamed::{Buffer, Packet};"));
    let result = fs::read_to_string(file)?;
    assert!(result.contains("use renamed::{Packet,Buffer};"));
    assert!(result.contains("::renamed::__BaldSharedPacket<'a>"));
    assert!(result.contains("::renamed::__BaldOwnedPacket"));
    assert!(result.contains("T: ::renamed::__bald_borrows::__BaldBorrowPacket"));
    assert!(result.contains("<T as ::renamed::__bald_borrows::__BaldBorrowPacket>::borrow(value)"));
    assert!(result.contains("map(::renamed::__bald_borrows::__BaldBorrowPacket::borrow)"));
    assert_eq!(result.matches("input.map(::renamed::__BaldSharedPacket::to_owned)").count(), 2);
    assert!(result.contains("ToOwned::to_owned(input)"));
    assert!(result.contains("((input)).to_owned()"));
    assert!(result.contains("*value == &(*bytes) && (&(bytes)).eq(value) && PartialEq::eq(value,&(bytes))"));
    assert_eq!(result.matches("::renamed::__BaldTextPacket::__bald_str(&mut (text))").count(), 2);
    assert!(result.contains("other.as_mut_str() == text.as_mut_str()"));
    assert!(result.contains("condition!(!input.is_empty() && !input.contains(&0))"));
    assert!(result.contains("renamed::search::<::renamed::__BaldSharedPacket<'_>>"));
    assert!(result.contains("renamed::search::<&[u8]>"));
    assert_eq!(result.matches("(&*(input))").count(), 2);
    assert_eq!(fs::read_to_string(dir.join("lib.rs"))?, input);
    let fake = tmp.path().join("fake");
    fs::create_dir(&fake)?;
    // Only an actual reference to this transparent slice can be
    // observed through the carrier. Raw pointers need not be valid.
    fs::write(
        fake.join("lib.rs"),
        r#"
        use renamed::Packet;
        use core::ptr::eq as same;
        fn align_of_val(_: &Packet) -> usize { 99 }
        pub fn inspect(a:&Packet, b:&mut Packet) -> (bool, bool, usize, usize, usize) {
            (same(a,b), core::ptr::addr_eq(a,b), core::mem::size_of_val(a),
             core::mem::align_of_val(b), align_of_val(a))
        }
        pub fn sized(a:&&Packet) -> usize { core::mem::size_of_val(a) }
        pub fn raw(a:*const Packet,b:*const Packet)->bool { same(a,b) }
        pub fn pointer(a:&Packet,b:*const Packet)->bool { core::ptr::addr_eq(a,b) }
    "#,
    )?;
    let rows = r.byte_strings("reader", &g["reader"], &fake, false, "client")?;
    let selected = rows.lines().filter(|s| s.starts_with("observe\t")).collect::<Vec<_>>();
    assert_eq!(selected.len(), 4, "{rows}");
    for callee in ["core::mem::size_of_val", "core::mem::align_of_val", "core::ptr::eq", "core::ptr::addr_eq"] {
        assert_eq!(selected.iter().filter(|s| s.ends_with(callee)).count(), 1, "{rows}");
    }
    let mut pointer = consumer::Plan::default();
    pointer.add(&fake, &rows, "wire::bytes::Packet", &vector::Queries::default())?;
    let err = pointer.rewrite(&fake, "wire::bytes::Packet", Some("renamed")).unwrap_err();
    assert!(err.to_string().contains("unsupported explicit unsized byte type"), "{err}");
    for (source, expected, other) in [
        (
            r#"
        use renamed::Packet;
        #[cfg(not(test))] use core::mem::size_of_val as measure;
        #[cfg(test)] fn measure(_: &Packet) -> usize { 99 }
        pub fn selected(a: &mut Packet) -> usize { measure(a) }
    "#,
            "observe\t",
            "ordinary_call\t",
        ),
        (
            r#"
        use renamed::Packet;
        use std::borrow::Cow;
        #[cfg(not(test))] use std::borrow::Cow::Borrowed as KEEP;
        #[cfg(test)] const KEEP: fn(&Packet) -> Cow<'_, Packet> = |v| Cow::Owned(v.to_owned());
        pub fn selected(v: &Packet) -> Cow<'_, Packet> { KEEP(v) }
    "#,
            "cow_item\twire::bytes::Packet",
            "cow_item\t-",
        ),
    ] {
        fs::write(fake.join("lib.rs"), source)?;
        let library = r.byte_strings("reader", &g["reader"], &fake, false, "client")?;
        let tests = r.byte_strings("reader", &g["reader"], &fake, true, "client")?;
        assert!(library.contains(expected) && tests.contains(other));
        for (a, b) in [(&library, &tests), (&tests, &library)] {
            let mut plan = consumer::Plan::default();
            let keys = vector::Queries::default();
            plan.add(&fake, a, "wire::bytes::Packet", &keys)?;
            let err = plan.add(&fake, b, "wire::bytes::Packet", &keys).unwrap_err();
            assert!(err.to_string().contains("differs across configurations"), "{err}");
        }
    }
    fs::write(
        fake.join("lib.rs"),
        r#"
        use renamed::Packet;
        pub struct Box<T:?Sized>(pub T);
        pub fn inspect(_: &Box<Packet>) {}
    "#,
    )?;
    let rows = r.byte_strings("reader", &g["reader"], &fake, false, "client")?;
    let err =
        consumer::Plan::default().add(&fake, &rows, "wire::bytes::Packet", &vector::Queries::default()).unwrap_err();
    ensure!(err.to_string().contains("unsupported byte wrapper"), "incorrect rejection {err:#}");
    let opaque = r#"
        use renamed::Buffer;
        macro_rules! assert_eq {
            ($a:expr,$b:expr) => { ($a == $b, stringify!($b)) };
        }
        pub fn check(a:&Buffer, b:&[u8]) -> (bool, &'static str) { assert_eq!(*a,*b) }
    "#;
    fs::write(fake.join("lib.rs"), opaque)?;
    let rows = r.byte_strings("reader", &g["reader"], &fake, false, "client")?;
    let keys = serde_json::from_value(report["details"].clone())?;
    let mut plan = consumer::Plan::default();
    plan.add(&fake, &rows, "wire::bytes::Packet", &keys)?;
    let err = plan.rewrite(&fake, "wire::bytes::Packet", Some("renamed")).unwrap_err();
    ensure!(err.to_string().contains("opaque macro"), "incorrect rejection {err:#}");
    assert_eq!(fs::read_to_string(fake.join("lib.rs"))?, opaque);
    // Even a custom Deref with the same target may have side effects.
    // Never replace it with the box or Cow reborrow.
    let external = r#"
        use renamed::{Packet,Buffer};
        pub struct Handle(Vec<u8>);
        impl core::ops::Deref for Handle {
            type Target = Packet;
            fn deref(&self) -> &Packet { Packet::read(&self.0) }
        }
        pub fn copy(input: Handle) -> Buffer { (*input).to_owned() }
    "#;
    fs::write(fake.join("lib.rs"), external)?;
    let rows = r.byte_strings("reader", &g["reader"], &fake, false, "client")?;
    ensure!(rows.contains("\tunsupported_view_place\n"), "unchecked custom dereference");
    let mut plan = consumer::Plan::default();
    plan.add(&fake, &rows, "wire::bytes::Packet", &keys)?;
    ensure!(plan.rewrite(&fake, "wire::bytes::Packet", Some("renamed")).is_err(), "accepted custom dereference");
    assert_eq!(fs::read_to_string(fake.join("lib.rs"))?, external);
    // A single capture can be used as both a method receiver and a
    // function argument. The latter still requires a conversion.
    let mixed = r#"
        use renamed::Packet;
        fn any(_: &[u8]) -> bool { true }
        macro_rules! both { ($p:expr) => { ($p.is_empty(), any($p), stringify!($p)) }; }
        pub fn check(input:&Packet) -> (bool, bool, &'static str) { both!(input) }
    "#;
    fs::write(fake.join("lib.rs"), mixed)?;
    let rows = r.byte_strings("reader", &g["reader"], &fake, false, "client")?;
    let mut plan = consumer::Plan::default();
    plan.add(&fake, &rows, "wire::bytes::Packet", &keys)?;
    let err = plan.rewrite(&fake, "wire::bytes::Packet", Some("renamed")).unwrap_err();
    ensure!(err.to_string().contains("opaque macro"), "incorrect rejection {err:#}");
    assert_eq!(fs::read_to_string(fake.join("lib.rs"))?, mixed);
    let unrelated = r#"
        use renamed::Packet;
        pub trait Borrow<T:?Sized> { fn borrow(&self) -> &T; }
        pub fn check<T:Borrow<Packet>>(value:&T)->&Packet { value.borrow() }
    "#;
    fs::write(fake.join("lib.rs"), unrelated)?;
    let rows = r.byte_strings("reader", &g["reader"], &fake, false, "client")?;
    assert!(!rows.contains("borrow_trait\t"));
    let mut plan = consumer::Plan::default();
    plan.add(&fake, &rows, "wire::bytes::Packet", &keys)?;
    let err = plan.rewrite(&fake, "wire::bytes::Packet", Some("renamed")).unwrap_err();
    ensure!(err.to_string().contains("unsupported explicit unsized byte type"), "incorrect rejection {err:#}");
    assert_eq!(fs::read_to_string(fake.join("lib.rs"))?, unrelated);
    Ok(())
}

#[test]
fn project_shared_view_in_nested_test_dependency() -> Result<()> {
    use std::process::Command;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let helper = r#"pub fn read(x:&[u8])->&wire::Packet { wire::Packet::read(x) }
    const RESOURCE:&[u8] = include_bytes!("../../resource.bin");"#;
    fs::write(root.join("resource.bin"), [255, 0])?;
    fs::write(root.join("Cargo.toml"), "[workspace]\nresolver='3'\nmembers=['reader','fixture','helper','wire']\n")?;
    let original = package(root, API, &format!("{BUFFER}{INPUT}"), COMPARE)?;
    for (name, imports, body) in [
        (
            "reader",
            "[dependencies]\nwire={path='../wire'}\n[dev-dependencies]\nfixture={path='../fixture'}",
            r#"pub fn len(value:&wire::Packet)->usize {value.raw().len()}
        #[test] fn test() {assert_eq!(len(fixture::read(b"hello")),5)}"#,
        ),
        ("fixture", "[dependencies]\nhelper={path='../helper'}", "pub use helper::read;"),
        ("helper", "[dependencies]\nwire={path='../wire'}", helper),
        ("wire", "", ""),
    ] {
        let dir = root.join(name);
        if name == "wire" {
            fs::create_dir(&dir)?;
            crate::emit::copy(&original.src, &dir.join("src"))?;
        } else {
            fs::create_dir_all(dir.join("src"))?;
            fs::write(dir.join("src/lib.rs"), body)?;
        }
        fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname='{name}'\nversion='0.1.0'\nedition='2021'\n{imports}\n"),
        )?;
    }
    ensure!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
    let mut g = graph::load(root, &["reader".into()], false, &["--release".into()])?;
    let needed = graph::closure(&g, &["reader".into()])?;
    g.retain(|id, _| needed.contains(id));
    assert_eq!(g["reader"].deps, BTreeSet::from(["wire".into()]));
    let r = Resolver::new(&g)?;
    ensure!(r.supply_tests("reader", &g["reader"])?);
    let (label, _) = crate::emit::generate(root, "wire", &g["wire"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("wire".into(), label)]);
    let (_, edits) = crate::emit::generate(root, "reader", &g["reader"], &labels, &r)?;
    let edit = edits.iter().find(|e| e["rule"] == "borrowed byte string consumers").context("no view consumer")?;
    let helpers = &edit["details"]["test_helpers"];
    assert_eq!(helpers.as_object().unwrap().len(), 1);
    assert_eq!(helpers["helper"]["files"][0]["file"], "lib.rs");
    assert_ne!(helpers["helper"]["original"], helpers["helper"]["after"]);
    assert_eq!(fs::read_to_string(root.join("helper/src/lib.rs"))?, helper);
    // The original metadata must remain usable after the overlay.
    r.check_lints("reader", &g["reader"], &g["reader"].src, true)?;
    let err = r
        .byte_test_helpers("reader", &g["reader"], &g["reader"].src, |src, _, _| {
            fs::write(src.join("lib.rs"), "")?;
            Ok(vec![])
        })
        .unwrap_err();
    ensure!(err.to_string().contains("unrecorded test helper changes"), "{err:#}");
    Ok(())
}

#[test]
fn refuse_incompatible_cow_match() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let file = tmp.path().join("lib.rs");
    for (projection, arms) in [
        ("cow_match", "Cow::Owned(ref o)=>{}, Cow::Borrowed(b)=>{}"),
        ("cow_match", "Cow::Owned(_)=>{}, Cow::Borrowed(b)=>{}"),
        ("cow_match", "Cow::Owned(o) if o.is_empty()=>{}, Cow::Borrowed(b)=>{}, _=>{}"),
        ("cow_ref_match", "Cow::Owned(_)=>None, Cow::Borrowed(b)=>Some(b)"),
        ("cow_mut_match", "Cow::Owned(_)=>{}, Cow::Borrowed(b)=>*b=other"),
        ("cow_mut_match", "Cow::Owned(_)=>{}, Cow::Borrowed(b)=>save_address(b)"),
    ] {
        let expr = format!("match v {{ {arms} }}");
        let prefix = "fn client(){";
        let input = format!("{prefix}{expr}}}");
        fs::write(&file, &input)?;
        let path = file.display();
        let rows = format!(
            "project\twire::Packet\t{path}:{}\t{path}:{}\t{projection}\ncomplete\n",
            prefix.len(),
            prefix.len() + expr.len()
        );
        let mut plan = consumer::Plan::default();
        plan.add(tmp.path(), &rows, "wire::Packet", &vector::Queries::default())?;
        let error = plan.rewrite(tmp.path(), "wire::Packet", Some("wire")).unwrap_err();
        ensure!(
            error.to_string().contains(&format!("unsupported byte projection {projection}")),
            "unexpected failure {error:#}"
        );
        assert_eq!(fs::read_to_string(&file)?, input);
    }
    Ok(())
}

#[test]
fn reject_changed_delegation_storage_and_visibility() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let reject = |api: &str, owner: &str, compare: &str, want: &str| -> Result<()> {
        let p = package(tmp.path(), api, owner, compare)?;
        let src = tmp.path().join("stage");
        if src.exists() {
            fs::remove_dir_all(&src)?;
        }
        crate::emit::copy(&p.src, &src)?;
        let rows = r.discover("wire", &p, &src)?;
        let e = super::super::apply(&src, "wire", &p, &r, &rows).unwrap_err();
        ensure!(format!("{e:#}").contains(want), "expected {want}, received {e:#}");
        Ok(())
    };
    reject(
        API,
        BUFFER,
        &COMPARE.replace("PartialEq::eq(this, other.raw())", "!PartialEq::eq(this, other.raw())"),
        "unsupported comparison delegation",
    )?;
    reject(API, &BUFFER.replace("Buffer {data}", "Buffer {data:data.clone()}"), COMPARE, "nontrivial byte vector")?;
    // A syntactically identical conversion must not bypass a custom
    // method in the test configuration, even if both return Vec<u8>.
    reject(
        API,
        BUFFER,
        &format!(
            "{COMPARE}{}",
            r#"
        #[cfg(not(test))] fn selected(s:&str) -> &[u8] { s.as_bytes() }
        #[cfg(test)] struct Other;
        #[cfg(test)] impl Other { fn to_vec(&self) -> Vec<u8> { vec![99] } }
        #[cfg(test)] fn selected(_: &str) -> Other { Other }
        impl From<&str> for Buffer {
            fn from(s:&str) -> Self { Buffer::make(selected(s).to_vec()) }
        }
        "#
        ),
        "byte owner copies vary under cfg(test)",
    )?;
    reject(
        API,
        &format!(
            "{BUFFER} impl Buffer {{ fn mutable(v:&mut Vec<u8>)->&mut Buffer {{ v.clear();unsafe {{ &mut *(v as *mut Vec<u8> as *mut Buffer) }} }} }}"
        ),
        COMPARE,
        "nontrivial byte vector mutable",
    )?;
    reject(
        API,
        &format!(
            "{BUFFER} impl Buffer {{ fn shared(v:&Vec<u8>)->&Buffer {{assert!(!v.is_empty()); unsafe {{ &*(v as *const Vec<u8> as *const Buffer) }} }} }}"
        ),
        COMPARE,
        "nontrivial byte vector shared",
    )?;
    reject(
        API,
        &BUFFER.replace("type Owned=Buffer;", "type Owned=Buffer;fn clone_into(&self,t:&mut Buffer){t.data.clear()}"),
        COMPARE,
        "unexpected ToOwned members",
    )?;
    reject(
        API,
        &format!("{BUFFER}\nimpl AsMut<[u8]> for Packet {{fn as_mut(&mut self)->&mut [u8]{{&mut self.data[1..]}}}}"),
        COMPARE,
        "non-forwarding mutable slice accessor",
    )?;
    reject(
        API,
        &format!(
            "{BUFFER}\nimpl std::ops::Index<usize> for Packet {{
            type Output=u8;
            fn index(&self, i:usize)->&u8 {{ &self.raw()[i+1] }}
        }}"
        ),
        COMPARE,
        "non-forwarding scalar index",
    )?;
    reject(
        API,
        &format!("{BUFFER}{}", INPUT.replace("self.raw()", "&self.raw()[1..]")),
        COMPARE,
        "non-forwarding slice accessor",
    )?;
    reject(
        API,
        &format!("{BUFFER}\nimpl Drop for Buffer {{fn drop(&mut self){{}}}}")
            .replace("{ self.data }", "{ self.data.clone() }"),
        COMPARE,
        "unsupported byte vector owner",
    )?;
    reject(
        API,
        &format!(
            "{BUFFER}\n#[cfg(test)] impl std::fmt::Display for Packet {{fn fmt(&self,_:&mut std::fmt::Formatter<'_>)->std::fmt::Result {{ Ok(()) }} }}"
        ),
        COMPARE,
        "vary under cfg(test)",
    )?;
    reject(API, &format!("{BUFFER}\npub extern \"C\" fn observe(_: &Packet) {{}}"), COMPARE, "foreign interface")?;
    reject(
        API,
        &format!("{BUFFER}\nimpl Buffer {{ fn from(v:&Packet)->Buffer {{ Buffer::make(vec![0]) }} }}"),
        COMPARE,
        "non-forwarding owned conversion",
    )?;
    reject(
        API,
        &format!(
            "{BUFFER}\nimpl std::ops::Deref for Packet {{ type Target=[u8]; fn deref(&self)->&[u8]{{ &self.data[1..] }} }}"
        ),
        COMPARE,
        "nontrivial byte Deref",
    )?;
    reject(
        API,
        &format!(
            "{BUFFER}
            impl std::ops::Deref for Packet {{ type Target=[u8]; fn deref(&self)->&[u8]{{ &self.data }} }}
            impl std::ops::DerefMut for Packet {{ fn deref_mut(&mut self)->&mut [u8]{{ &mut self.data[1..] }} }}"
        ),
        COMPARE,
        "nontrivial byte DerefMut",
    )?;
    reject(
        API,
        &format!("{BUFFER}\nimpl AsRef<[u8]> for Packet {{ fn as_ref(&self)->&[u8]{{ &self.data[..1] }} }}"),
        COMPARE,
        "non-forwarding slice accessor",
    )?;
    reject(
        API,
        BUFFER,
        &format!(
            "{COMPARE}\nstruct Other; impl AsRef<[u8]> for Other {{fn as_ref(&self)->&[u8]{{ &[] }} }} compare!(Packet,Other);"
        ),
        "unsupported byte comparison types",
    )?;
    Ok(())
}

#[test]
fn owner_comparisons_require_the_same_type_trait_and_operand() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path();
    let file = src.join("lib.rs");
    let original = "fn equal(a:Buffer, b:&[u8])->bool {a == *b}";
    fs::write(&file, original)?;
    let start = original.find("*b").unwrap();
    let mark = |identity: &str, role: &str| {
        format!(
            "vector_cmp\t{identity}\t{}:{start}\t{}:{}\t{role}\ncomplete\n",
            file.display(),
            file.display(),
            start + 2
        )
    };
    let supported = "wire::Buffer|core::cmp::PartialEq|[u8]";
    let keys = vector::Queries { owner_comparisons: BTreeSet::from([supported.to_owned()]), ..Default::default() };
    for unrelated in [
        "other::Buffer|core::cmp::PartialEq|[u8]",
        "wire::Buffer|core::cmp::PartialOrd|[u8]",
        "wire::Buffer|core::cmp::PartialEq|str",
    ] {
        let mut plan = consumer::Plan::default();
        plan.add(src, &mark(unrelated, "compared_borrow"), "wire::Packet", &keys)?;
        assert!(plan.rewrite(src, "wire::Packet", None)?.is_empty());
    }
    let mut plan = consumer::Plan::default();
    assert!(plan.add(src, &mark(supported, "into_unique_bytes"), "wire::Packet", &keys).is_err());
    plan.add(src, &mark(supported, "compared_borrow"), "wire::Packet", &keys)?;
    assert!(plan.add(src, &mark(supported, "compared_place"), "wire::Packet", &keys).is_err());
    assert_eq!(plan.rewrite(src, "wire::Packet", None)?.len(), 1);
    assert_eq!(fs::read_to_string(&file)?, original.replace("*b", "&(*b)"));
    Ok(())
}

#[test]
fn keep_array_reference_in_unique_view_comparisons() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let file = dir.path().join("lib.rs");
    for (op, method) in [
        ("==", "PartialEq::eq"),
        ("!=", "PartialEq::ne"),
        ("<", "PartialOrd::lt"),
        ("<=", "PartialOrd::le"),
        (">", "PartialOrd::gt"),
        (">=", "PartialOrd::ge"),
        ("+", ""),
    ] {
        let expression = format!("left(){op}right()");
        let text = format!("fn cmp()->bool{{{expression}}}");
        let lo = text.find(&expression).unwrap();
        let hi = lo + expression.len();
        fs::write(&file, &text)?;
        let mut plan = consumer::Plan::default();
        let mark = format!("project\twire::Packet\t{0}:{lo}\t{0}:{hi}\tarray_comparison\ncomplete\n", file.display());
        plan.add(dir.path(), &mark, "wire::Packet", &Default::default())?;
        let result = plan.rewrite(dir.path(), "wire::Packet", None);
        if method.is_empty() {
            assert!(result.is_err());
            assert_eq!(fs::read_to_string(&file)?, text);
        } else {
            assert_eq!(result?.len(), 1);
            let call = format!("::core::cmp::{method}(&(left()), &(right()))");
            assert_eq!(fs::read_to_string(&file)?, text.replace(&expression, &call));
        }
    }
    Ok(())
}

#[test]
fn text_receiver_must_be_the_same_in_both_configurations() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let file = dir.path().join("lib.rs");
    let source = "fn test(mut s:String, p:&Packet)->bool{p == s.as_mut_str()}";
    fs::write(&file, source)?;
    let start = source.find("s.as_mut_str()").unwrap();
    let end = start + "s.as_mut_str()".len();
    let mark = |what: &str| format!("text_cmp\t{what}\t{0}:{start}\t{0}:{end}\ncomplete\n", file.display());
    for (a, b) in [("-", "wire::Packet"), ("wire::Packet", "-")] {
        let mut plan = consumer::Plan::default();
        let keys = vector::Queries::default();
        plan.add(dir.path(), &mark(a), "wire::Packet", &keys)?;
        let err = plan.add(dir.path(), &mark(b), "wire::Packet", &keys).unwrap_err();
        ensure!(err.to_string().contains("differs across configurations"), "{err:#}");
        assert_eq!(fs::read_to_string(&file)?, source);
    }
    Ok(())
}

#[test]
fn only_an_empty_literal_adjusted_to_a_byte_slice_can_use_default() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    let file = src.join("lib.rs");
    let original = r#"
        const C: &[u8] = b"".as_slice();
        const fn constant() -> &'static [u8] { &[] }
        struct Other;
        impl Other { fn as_slice(&self) -> &[u8] { b"nonempty" } }
        fn borrow(array: &[u8; 0], bytes: &[u8]) {
            let _: &[u8; 0] = b"";
            let _: &[u16] = &[];
            let _: &[u8] = array.as_slice();
            let _: &[u8] = Other.as_slice();
            let _: &[u8] = &bytes[1..1];
            let _: &[u8] = b"";
            let _: &[u8] = br"".as_slice();
            let _: &[u8] = &[];
            let _: &[u8] = (&[]).as_slice();
        }
    "#;
    fs::write(&file, original)?;
    let p = Package {
        src: src.clone(),
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Package::default()
    };
    let graph = graph::Graph::from([("reader".into(), p)]);
    let r = Resolver::new(&graph)?;
    let mut plan = consumer::Plan::default();
    for test in [false, true] {
        let rows = r.byte_strings("reader", &graph["reader"], &src, test, "client")?;
        for kind in ["byte_literal", "array_literal", "byte_literal_slice", "array_literal_slice"] {
            assert_eq!(rows.matches(&format!("empty_slice\t{kind}\t")).count(), 1, "{rows}");
        }
        plan.add(&src, &rows, "wire::Packet", &Default::default())?;
        let stale = rows.replace("empty_slice\tbyte_literal\t", "empty_slice\t-\t");
        for pair in [[&rows, &stale], [&stale, &rows]] {
            let mut changed = consumer::Plan::default();
            changed.add(&src, pair[0], "wire::Packet", &Default::default())?;
            let error = changed.add(&src, pair[1], "wire::Packet", &Default::default()).unwrap_err();
            ensure!(error.to_string().contains("differs across configurations"), "{error:#}");
        }
    }
    // No actual byte carrier edits in this file.
    assert!(plan.rewrite(&src, "wire::Packet", None)?.is_empty());
    assert_eq!(fs::read_to_string(file)?, original);
    Ok(())
}

#[test]
fn explicit_byte_calls_require_the_standard_dispatch() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    let file = src.join("lib.rs");
    let original = r#"
        use core::ops::{Index,IndexMut};
        fn count<T:?Sized+AsRef<[u8]>>(v:&T)->usize {v.as_ref().len()+1}
        fn layout<T:?Sized+AsRef<[u8]>>(v:&T)->usize {core::mem::size_of_val(v)}
        fn metadata<T:?Sized+AsRef<[u8]>>(v:&T)->usize {v.as_ref().len()+core::any::type_name::<T>().len()}
        fn escape<T:?Sized+AsRef<[u8]>>(v:&T)->&T {v}
        struct Other;
        impl Other {
            fn index(&self,_:core::ops::RangeFull)->&[u8]{b"other"}
        }
        fn test(data:&[u8], other:&Other, words:&[u16], dest:&mut [u8;2])->usize {
            let pair = data.index(1..3);
            IndexMut::index_mut(dest, ..).copy_from_slice(pair);
            let a=other.index(..);
            let b=words.index(..);
            count::<[u8]>(data) + layout::<[u8]>(data) + metadata::<[u8]>(data)
                + escape::<[u8]>(data).len() + a.len() + b.len()
        }
    "#;
    fs::write(&file, original)?;
    let p = Package {
        src: src.clone(),
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Package::default()
    };
    let graph = graph::Graph::from([("reader".into(), p)]);
    let r = Resolver::new(&graph)?;
    let mut plan = consumer::Plan::default();
    for test in [false, true] {
        let rows = r.byte_strings("reader", &graph["reader"], &src, test, "client")?;
        plan.add(&src, &rows, "wire::Packet", &Default::default())?;
    }
    assert_eq!(plan.rewrite(&src, "wire::Packet", None)?.len(), 1);
    let expected = original
        .replace("data.index(1..3)", "(&(*(data))[1..3])")
        .replace("IndexMut::index_mut(dest, ..)", "(&mut (*(dest))[..])")
        .replace("count::<[u8]>(data)", "count::<&[u8]>(&(data))");
    assert_eq!(fs::read_to_string(file)?, expected);
    r.byte_strings("reader", &graph["reader"], &src, false, "client")?;
    Ok(())
}

#[test]
fn guard_explicit_byte_calls_in_both_configurations() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let file = dir.path().join("lib.rs");
    let place = file.display();
    let original = "fn call(s:&[u8])->usize{View::read::<[u8]>(s,s)}";
    fs::write(&file, original)?;
    let lo = original.find("View").unwrap();
    let hi = original.find("(s,s)").unwrap();
    let row = |tag: &str| format!("{tag}\t{place}:{lo}\t{place}:{hi}\ncomplete\n");
    // The receiver alone needs qualification even for an unmodified
    // method. A conflicting import must veto it in either configuration.
    for other in ["-", "dep::View::read", "wire::Other::read"] {
        let mut plan = consumer::Plan::default();
        plan.add(dir.path(), &row("input_self\twire::View::read"), "wire::Packet", &Default::default())?;
        let err = plan
            .add(dir.path(), &row(&format!("input_self\t{other}")), "wire::Packet", &Default::default())
            .unwrap_err();
        ensure!(err.to_string().contains("differs across configurations"), "{err:#}");
    }
    let mut plan = consumer::Plan::default();
    plan.add(dir.path(), &row("input_self\tdep::View::read"), "wire::Packet", &Default::default())?;
    assert!(plan.rewrite(dir.path(), "wire::Packet", None)?.is_empty());
    let mut plan = consumer::Plan::with_inputs(BTreeMap::from([("wire::View::read".into(), 1)]));
    plan.add(dir.path(), &row("input_self\twire::View::read"), "wire::Packet", &Default::default())?;
    let err = plan.add(dir.path(), &row("input_self\t-"), "wire::Packet", &Default::default()).unwrap_err();
    ensure!(err.to_string().contains("differs across configurations"), "{err:#}");
    let mut plan = consumer::Plan::with_inputs(BTreeMap::from([("wire::View::read".into(), 1)]));
    plan.add(dir.path(), &row("input_self\twire::View::read"), "wire::Packet", &Default::default())?;
    assert_eq!(plan.rewrite(dir.path(), "wire::Packet", None)?.len(), 1);
    assert_eq!(fs::read_to_string(&file)?, original.replace("View::", "<[u8] as View>::"));
    for role in ["os_bytes", "byte_input", "byte_subslice", "byte_subslice_mut"] {
        let mut plan = consumer::Plan::default();
        plan.add(dir.path(), &row(&format!("byte_call\t{role}")), "wire::Packet", &Default::default())?;
        let err = plan.add(dir.path(), &row("ordinary_call\t-"), "wire::Packet", &Default::default()).unwrap_err();
        ensure!(err.to_string().contains("differs across configurations"), "{err:#}");
    }
    Ok(())
}

#[test]
fn reject_unverified_lookup_key_or_operation() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path();
    let file = src.join("lib.rs");
    fs::write(&file, "x")?;
    let path = file.display();
    let row = |collection: &str, method: &str, key: &str| {
        format!("lookup\twire::Packet\t{path}:0\t{path}:1\t{collection}::{method}\t{key}\ncomplete\n")
    };
    let hash = "std::collections::hash::map::HashMap";
    let tree = "alloc::collections::btree::map::BTreeMap";
    let name = "wire::Buffer";
    let keys = vector::Queries { query_key: Some(name.into()), ..Default::default() };
    for (container, method, key) in [
        (hash, "get", "wire::Spare"),
        (hash, "insert", name),
        (hash, "get", "alloc::boxed::Box"),
        (hash, "split_off", name),
        (tree, "get", name),
        (tree, "index", "alloc::boxed::Box"),
    ] {
        let err = consumer::Plan::default().add(src, &row(container, method, key), "wire::Packet", &keys).unwrap_err();
        ensure!(err.to_string().contains("unverified byte collection lookup"), "unexpected error {err:#}");
    }
    let mut plan = consumer::Plan::default();
    plan.add(src, &row(hash, "get", name), "wire::Packet", &keys)?;
    let err = plan.add(src, &row(hash, "get", "shared"), "wire::Packet", &keys).unwrap_err();
    ensure!(err.to_string().contains("differs across configurations"), "unexpected error {err:#}");
    let sorted = vector::Queries { ordered_key: Some(name.into()), ..Default::default() };
    let mut plan = consumer::Plan::default();
    plan.add(src, &row(tree, "split_off", name), "wire::Packet", &sorted)?;
    ensure!(plan.add(src, &row(hash, "get", name), "wire::Packet", &sorted).is_err());
    Ok(())
}
