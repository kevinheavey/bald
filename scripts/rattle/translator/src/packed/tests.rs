use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

mod ids;
mod unions;

const INPUT: &str = r#"
#[repr(C,packed)]
#[derive(Clone,Copy,Debug)]
pub struct Header {
    pub tag: u8,
    pub word: u32,
    pub count: i64,
    pub bytes: [u8;3],
}
pub const fn make(word:u32,count:i64)->Header {
    Header { tag:5,word,count,bytes:[7,8,9] }
}
pub struct Aligned { pub word:u32 }
pub fn untouched(x:Aligned)->u32{x.word}
pub type Count = u64;
#[repr(C)]
#[derive(Clone,Copy,Debug)]
pub struct Device { pub ids:[i32;2] }
#[repr(C,packed(4))]
#[derive(Clone,Copy,Debug)]
pub struct Counters {
    pub first: u8,
    pub count: Count,
    pub device: Device,
    pub spare: [u32;2],
    pub last: u8,
}
#[repr(packed(2),C)]
#[derive(Clone,Copy)]
pub struct Short { pub start:u8, pub count:Count }
#[repr(C, packed(4))]
#[derive(Clone,Copy)]
pub struct Natural { pub a:u8, pub b:u16 }
#[cfg(test)] mod tests {
    use super::*;
    #[test] fn controls() {
        let mut a=make(0xabcd, -42);
        a.word=a.word+1;
        assert_eq!({a.word},0xabce);
        assert_eq!(format!("{a:?}"), "Header { tag: 5, word: 43982, count: -42, bytes: [7, 8, 9] }");
    }
}
"#;

const USER: &str = r#"
use header::Header as H;
pub fn counts(c:&mut header::Counters) -> header::Short {
    c.count += c.spare[1] as u64;
    header::Short { start:c.first, count:c.count }
}
pub fn amend(a:&mut H,n:u32)->H {
    a.word=a.word.wrapping_add(n);
    a.word ^= u32::MAX;
    a.word ^= u32::MAX;
    H { word:a.word, count:a.count-1, ..*a }
}
pub fn order(a:&mut H) -> u32 {
    a.word += { a.word=12; a.word };
    a.word <<= 2u8;
    a.word
}
pub fn indexed(a:&mut [H;2], i:&mut usize) -> u32 {
    a[{ *i+=1; *i }].word += { *i=0; a[1].word=37; a[1].word };
    a[1].word
}
pub fn slice(a:&mut [H], i:usize) {
    a[i].count >>= 1u8;
    a[i].word ^= a[0].word;
}
"#;

const CLIENT: &str = r#"
fn main() {
    use header::{Header,make};
    assert_eq!(core::mem::size_of::<Header>(),16);
    assert_eq!(core::mem::align_of::<Header>(),1);
    const _: () = assert!(core::mem::offset_of!(Header,count) == 5);
    let mut a=make(u32::MAX,-9);
    let b=user::amend(&mut a,2);
    let n=b.word;
    let c=Header {word:n, count: a.count, ..b};
    assert_eq!({c.word},1);
    assert_eq!({b.count},-10);
    assert_eq!(user::order(&mut a),96);
    let mut pair = [make(5,1),make(8,-11)];
    let mut i = 10;
    assert_eq!(user::indexed(&mut pair,&mut i),74);
    assert_eq!(i,1);
    user::slice(&mut pair,1);
    assert_eq!({pair[1].word},79);
    assert_eq!({pair[1].count},-6);
    assert_eq!({pair[0].word},5);
    use header::{Counters,Device,Short,Natural};
    assert_eq!(core::mem::size_of::<Counters>(),32);
    assert_eq!(core::mem::align_of::<Counters>(),4);
    const COUNT:usize=core::mem::offset_of!(Counters, count);
    const DEVICE:usize=core::mem::offset_of!(Counters, device);
    const SPARE:usize=core::mem::offset_of!(Counters, spare);
    const LAST:usize=core::mem::offset_of!(Counters, last);
    assert_eq!(COUNT,4);
    assert_eq!(DEVICE,12);
    assert_eq!(SPARE,20);
    assert_eq!(LAST,28);
    assert_eq!(core::mem::align_of::<Natural>(),2);
    assert_eq!(core::mem::size_of::<Short>(),10);
    assert_eq!(core::mem::align_of::<Short>(),2);
    let count=0x9876_5432_ffff_fffe;
    let mut counters=Counters{ first:1, count, device:Device {ids:[-4,9]}, spare:[1,7], last:2 };
    let updated = user::counts(&mut counters);
    assert_eq!({updated.count},0x9876_5433_0000_0005);
    assert_eq!(counters.device.ids[0],-4);
    assert_eq!(updated.start,1);
    println!("{:?}",c);
}
"#;

fn source(root: &Path, id: &str, code: &str) -> Result<Package> {
    let src = root.join(id);
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    Ok(Package { src, edition: "2024".into(), ..Default::default() })
}

fn build<'a>(root: &Path, graph: &'a Graph) -> Result<(Resolver<'a>, BTreeMap<String, String>)> {
    let r = Resolver::new(graph)?;
    let mut labels = BTreeMap::new();
    for name in ["header", "user"] {
        let (label, _) = emit::generate(root, name, &graph[name], &labels, &r)?;
        labels.insert(name.to_owned(), label);
    }
    Ok((r, labels))
}

struct Sample {
    header: &'static str,
    user: &'static str,
    client: &'static str,
    expected: &'static [u8],
    checks: &'static [&'static str],
}

const INTEGERS: Sample = Sample {
    header: INPUT,
    user: USER,
    client: CLIENT,
    expected: b"Header { tag: 5, word: 1, count: -9, bytes: [7, 8, 9] }\n",
    checks: &[
        "untouched(x:Aligned)->u32{x.word}",
        "offset_of!(Header, word) == 1",
        "offset_of!(Header, count) == 5",
        "offset_of!(Counters, device) == 12",
        "pub count: crate::__BaldWireU64Align4",
        "pub count:crate::__BaldWireU64Align2",
        "pub b:u16",
    ],
};

fn checked(root: &Path, strict: bool, sample: &Sample) -> Result<()> {
    let d = tempfile::tempdir()?;
    let scratch = d.path();
    let mut user = source(scratch, "user", sample.user)?;
    user.deps.insert("header".into());
    let graph = Graph::from([("header".into(), source(scratch, "header", sample.header)?), ("user".into(), user)]);
    let (r, labels) = build(root, &graph)?;
    let folder = |n: &str| root.join(labels[n].trim_start_matches("//"));
    assert_eq!(fs::read(folder("user").join("packed.json"))?, fs::read(folder("header").join("packed.json"))?);
    let code = fs::read_to_string(folder("header").join("src/lib.rs"))?;
    for pattern in sample.checks {
        ensure!(code.contains(pattern), "missing {pattern}");
    }
    let binary = scratch.join("runner");
    for staged in [false, true] {
        let mut args = vec![];
        let search = format!("dependency={}", scratch.display());
        for id in labels.keys() {
            let src = if staged { folder(id).join("src") } else { graph[id].src.clone() };
            let lib = scratch.join(format!("lib{id}.rlib"));
            let mut cmd = Command::new("rustc");
            cmd.args(["--edition=2024", "-Dwarnings", "--crate-name", id, "-L", &search]);
            for a in &args {
                cmd.arg("--extern").arg(a);
            }
            ensure!(cmd.arg("--crate-type=lib").arg(src.join("lib.rs")).arg("-o").arg(&lib).status()?.success());
            args.push(format!("{id}={}", lib.display()));
            if id == "header" {
                ensure!(
                    Command::new("rustc")
                        .args(["--edition=2024", "-Dwarnings", "--test"])
                        .arg(src.join("lib.rs"))
                        .arg("-o")
                        .arg(&binary)
                        .status()?
                        .success()
                );
                ensure!(Command::new(&binary).status()?.success());
            }
        }
        let main = scratch.join(format!("main{staged}"));
        fs::create_dir(&main)?;
        fs::write(main.join("main.rs"), sample.client)?;
        if staged {
            let libs = labels.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect::<Vec<_>>();
            let report = crate::forward::client(root, &libs, &args, &search, &main, &r)?;
            assert!(report.packed.is_some());
        }
        let mut cmd = Command::new("rustc");
        cmd.args(["--edition=2024", "-Dwarnings", "-L", &search]);
        for a in &args {
            cmd.arg("--extern").arg(a);
        }
        ensure!(cmd.arg(main.join("main.rs")).arg("-o").arg(&binary).status()?.success());
        let out = Command::new(&binary).output()?;
        ensure!(out.status.success());
        assert_eq!(out.stdout, sample.expected);
    }
    if strict {
        let main = scratch.join("main.rs");
        fs::write(&main, sample.client)?;
        let units = labels.iter().map(|(n, k)| (n.clone(), &graph[n], k.as_str())).collect::<Vec<_>>();
        let options = crate::compare::Options { application: Some(scratch.to_owned()), ..Default::default() };
        crate::compare::run_units(root, &units, &main, options, scratch, &r)?;
    }
    Ok(())
}

#[test]
fn preserves_fields_across_consumers() -> Result<()> {
    checked(tempfile::tempdir()?.path(), false, &INTEGERS)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn rattle_integer_records() -> Result<()> {
    checked(&crate::staging::workspace()?.0, true, &INTEGERS)
}

#[test]
fn rejects_raw_addresses_patterns_abi_and_unsupported_layouts() -> Result<()> {
    for (body, reason) in [
        ("pub fn addr(h:&Header)->*const u32{&raw const h.word}", "packed address"),
        ("pub fn destruct(Header{word,..}:Header)->u32{word}", "packed pattern"),
        ("pub fn change(h:&mut Vec<Header>){h[0].word+=1;}", "packed update"),
        ("pub fn indirect_index(h:&mut [Box<Header>]){h[0].word+=1;}", "packed update"),
        ("pub fn indirect(h:&mut Box<Header>){h.word+=1;}", "packed update"),
        ("pub extern \"C\" fn export(h:Header)->u8{h.tag}", "foreign ABI"),
        ("#[repr(C)] pub struct Outer{pub h:Header} unsafe extern \"C\" {pub fn input(o:Outer);}", "foreign ABI"),
        ("#[repr(C,packed)] pub struct Generic<T>{x:T}", "unsupported packed layout"),
        ("#[repr(C,packed)] pub struct Bool{a:bool}", "unsupported packed layout"),
        ("#[repr(C,packed(4))] pub struct Ptr{a:*mut u8}", "unsupported packed layout"),
        ("#[repr(C,packed(2))] pub struct Array{a:[u64;2]}", "unsupported packed layout"),
        ("#[repr(C,packed(4))] pub struct Wide{a:u128}", "unsupported packed integer"),
        ("#[repr(C,packed)] pub struct Nested{a:Device}", "unsupported packed layout"),
        ("pub fn __bald_load_integer(){}", "helper name collision"),
        (
            "#[cfg(not(test))] type Active = Header;
          #[cfg(test)] type Active = Aligned;
          pub fn use_field(x:Active)->u32{x.word}",
            "packed and ordinary field",
        ),
    ] {
        let d = tempfile::tempdir()?;
        let graph = Graph::from([("header".into(), source(d.path(), "header", &format!("{INPUT}\n{body}"))?)]);
        let r = Resolver::new(&graph)?;
        let error = emit::generate(d.path(), "header", &graph["header"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{error:#}").contains(reason), "expected {reason} for {body}, got {error:#}");
        assert!(!d.path().join("bald_translated").exists());
    }
    Ok(())
}
