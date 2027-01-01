use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

mod counts;
mod defaults;
mod extend;
mod impl_parameters;
mod locked;
mod references;

fn client(root: &Path, label: &str, id: &str, lib: &Path, src: &Path, r: &Resolver<'_>) -> Result<Option<Value>> {
    let args = [format!("{id}={}", lib.display())];
    let search = format!("dependency={}", lib.parent().unwrap().display());
    Ok(super::client(root, &[(id, label)], &args, &search, src, r)?.dispatch)
}

// The sequences produced by next and fold are identical. Only the
// independent side effect can tell whether a call went through next.
const SOURCE: &str = r#"
use core::{cell::Cell,iter::Iterator as Steps};
pub struct Meter<'a>(pub &'a Cell<usize>,pub bool);
impl Steps for Meter<'_> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.0.set(self.0.get() + 10);
        if self.1 {None} else { self.1=true; Some(41) }
    }
    fn fold<B,F:FnMut(B,u32)->B>(self, init:B,mut f:F)->B {
        self.0.set(self.0.get()+1);
        if self.1 {init} else {f(init,41)}
    }
}
pub struct Pair(pub u8);
impl Steps for Pair {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        match self.0 {
            0=>{ self.0=1; Some(255) }
            1=>{ self.0=2; Some(2) }
            _=>None,
        }
    }
    fn fold<B,F:FnMut(B,u8)->B>(self, mut init:B,mut f:F)->B {
        if self.0 == 0 { init=f(init,255); }
        if self.0 <= 1 { init=f(init,2); }
        init
    }
}
pub fn generic<T:Steps<Item=u32>>(it:T) -> u32 { it.fold(1,|a,b|a+b) }
pub struct Unrelated;
pub trait Other {
    fn fold(self, x:u32)->u32;
}
impl Other for Unrelated {fn fold(self,x:u32)->u32 {x+100}}
pub fn other() -> u32 { Unrelated.fold(3) }
"#;

const DRIVER: &str = r#"
use counts::{Meter, generic, other};
use core::{cell::Cell, iter::Iterator as Steps};
fn add(a:u32,b:u32)->u32{a+b}
struct Weighted(u32);
impl core::iter::Sum<Weighted> for u32 {
    fn sum<I:Iterator<Item=Weighted>>(terms:I)->Self {
        let mut total=100;
        for value in terms { total+=value.0*2; }
        total
    }
}
struct Stamp<'a>(&'a Cell<u64>,u64);
fn tick(c:&Cell<u64>, digit:u64){ c.set(c.get()*10+digit) }
impl Drop for Stamp<'_> {
    fn drop(&mut self) { tick(self.0,self.1) }
}
fn mapped_effects() {
    let n=Cell::new(0usize);
    let log=Cell::new(0u64);
    let c=&log;
    let value={tick(c,1);Meter(&n,false)}
        .map({tick(c,2); let s=Stamp(c,1); move |x|{let _guard=&s; tick(c,6); x+1}})
        .map({tick(c,3); let s=Stamp(c,0); move |x|{let _guard=&s; tick(c,7); x+1}})
        .fold({tick(c,4);1},{tick(c,5);let s=Stamp(c,9);move |a,x|{let _guard=&s;tick(c,8);a+x}});
    assert_eq!(value,44);
    assert_eq!(n.get(),1);
    assert_eq!(log.get(),12345678901);
    let wrapped=counts::Pair(0).map(|v|v).sum::<u8>();
    assert_eq!(wrapped,1);
    let empty:i16=counts::Pair(2).map(i16::from).sum();
    assert_eq!(empty,0);
    let custom=Meter(&n,false).map(Weighted).sum::<u32>();
    assert_eq!(custom,182);
    assert_eq!(n.get(),21);
}
type Accumulate<'a> = fn(Meter<'a>,u32,fn(u32,u32)->u32)->u32;
mod nested {
    pub mod inside {
        #![allow(dead_code)]
        // The caller already has unrelated traits of the same names.
        trait ForwardIterator {}
        trait MapFold {}
        use counts::Meter;
        pub fn check() {
            let c = core::cell::Cell::new(0);
            let make = || Meter(&c, false);
            let a = <Meter<'_> as ::core::iter::Iterator>::fold(make(), 1, super::super::add);
            let b = make().fold(1, super::super::add);
            let d = Meter::fold(make(), 1, super::super::add);
            let e = make().map(|x| x + 1).sum::<u32>();
            assert_eq!(a+b+d+e, 168);
            assert_eq!(c.get(), 4);
        }
    }
}
fn main() {
    nested::inside::check();
    let c=Cell::new(0usize);
    let make=|| Meter(&c,false);
    let via_pointer:Accumulate<'_> = Steps::fold;
    let a = make().fold(1,add);
    let b = <Meter<'_> as Steps>::fold(make(),1,add);
    let d = Steps::fold(make(),1,add);
    let e = Meter::fold(make(),1,add);
    let f = via_pointer(make(),1,add);
    let g = generic(make());
    assert_eq!(a+b+d+e+f+g,252);
    assert_eq!(other(),103);
    let h = make().map(|v| v + 1).fold(0, add);
    let i = make().map(|v| v + 2).map(|v| v - 1).sum::<u32>();
    let j: u32 = make().map::<u32,_>(|v| v + 1).sum();
    assert_eq!(h+i+j,126);
    assert_eq!(c.get(),9);
    fn hidden(m: Meter<'_>) -> impl Iterator<Item=u32> + '_ { m }
    assert_eq!(hidden(make()).fold(1, add),42);
    assert_eq!(c.get(),10);
    mapped_effects();
    println!("{} {}",a,c.get());
}
"#;

fn fixture(dir: &Path, source: &str) -> Result<Package> {
    let src = dir.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Package { src, edition: "2024".into(), ..Default::default() })
}

fn independent(root: &Path, rattle: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let mut graph = Graph::new();
    let order = vec!["first_iter".to_string(), "second_iter".into(), "both_iter".into()];
    for (n, value) in order.iter().zip([3, 7]) {
        let source = format!(
            r#"
use core::cell::Cell;
pub struct Meter<'a>(pub &'a Cell<usize>);
impl Iterator for Meter<'_> {{
    type Item=usize;
    fn next(&mut self)->Option<usize> {{ self.0.set(100); None }}
    fn fold<B,F:FnMut(B,usize)->B>(self,init:B,_f:F)->B {{ self.0.set({value}); init }}
}}
pub fn consume(input: impl Iterator<Item=usize>) -> usize {{
    input.fold(42, |a,b|a+b)
}}
"#
        );
        graph.insert(n.clone(), fixture(&tmp.path().join(n), &source)?);
    }
    let mut both = fixture(
        &tmp.path().join("both_iter"),
        r#"
use core::cell::Cell;
fn count<I:Iterator<Item=usize>>(it:I)->usize { it.fold(42,|x,y|x+y) }
fn relay(it:impl Iterator<Item=usize>)->usize { first_iter::consume(it) }
fn external<I:Iterator<Item=usize>>(iter:I)->usize { relay(iter) }
pub fn unchanged(iter:impl Iterator<Item=usize>)->usize { iter.count() }
fn named(a:&[usize])->impl Iterator<Item=usize> + Clone + '_ { a.iter().map(|&v|v*3) }
struct Entry(Option<usize>);
impl Entry {
    fn item(&self)->Option<usize>{self.0}
}
fn filtered(a:&[Entry])->impl Iterator<Item=usize> + '_ { a.iter().filter_map(Entry::item) }
fn unrelated(a:&[usize])->impl Iterator<Item=usize> + '_ { a.iter().copied() }
fn demand<'a>(visit:bool,names:impl Iterator<Item=&'a [u8]>)->usize {
    let mut bytes=0;
    if visit {
        names.for_each(|n|bytes+=n.len());
    }
    bytes
}
fn lazy_sources() {
    // A forwarding bound must not evaluate a closure at construction.
    let skipped=core::iter::from_fn(||->Option<&[u8]>{panic!("unexpected read")});
    assert_eq!(demand(false,skipped),0);
    let words:[&[u8];3]=[b"x",b"",b"four"];
    let mut read=0;
    let input=core::iter::from_fn(||{
        read+=1;
        if read>3 {None} else {Some(words[read-1])}
    });
    assert_eq!(demand(true,input),5);
    assert_eq!(read,4);
    let mut calls=0;
    let numbers=core::iter::from_fn(||{
        calls+=1;
        match calls {1=>Some(7),2=>Some(11),3=>None,_=>panic!("read past first None")}
    });
    assert_eq!(external(numbers),60);
    assert_eq!(calls,3);
}
pub fn run()->(usize,usize,usize){
    lazy_sources();
    let a=Cell::new(0);
    let b=Cell::new(0);
    let x=count(first_iter::Meter(&a));
    let y=external(second_iter::Meter(&b));
    let z=external([1,2,3].iter().copied());
    let w=external(core::iter::empty());
    let v=[1usize,2,3];
    assert_eq!(external(named(&v)),60);
    let fields=[Entry(None),Entry(Some(9)),Entry(None),Entry(Some(4))];
    assert_eq!(external(filtered(&fields)),55);
    assert_eq!(external(filtered(&[])),42);
    assert_eq!(unrelated(&v).count(),3);
    (a.get(),b.get(),x+y+z+w)
}
"#,
    )?;
    both.deps.extend(order[..2].iter().cloned());
    graph.insert(order[2].clone(), both);
    let resolver = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    for name in &order {
        let (label, _) = emit::generate(root, name, &graph[name], &labels, &resolver)?;
        labels.insert(name.clone(), label);
    }
    let dir = |i: usize| root.join(labels[&order[i]].trim_start_matches("//"));
    let helper = dependency(root, &dir(0))?.context("missing support library")?;
    assert_eq!(dependency(root, &dir(1))?.unwrap(), helper);
    assert_eq!(dependency(root, &dir(2))?, None);
    let record: Registry = serde_json::from_slice(&fs::read(dir(2).join("dispatch.json"))?)?;
    assert_eq!(record["Iterator"].origin, NAME);
    assert!(record["Iterator"].types.keys().any(|name| name.starts_with("first_iter:")));
    assert!(record["Iterator"].types.keys().any(|name| name.starts_with("second_iter:")));
    let source = fs::read_to_string(dir(2).join("src/lib.rs"))?;
    assert!(source.contains("relay(it:impl crate::__bald_dispatch::ForwardIterator + Iterator"));
    assert!(source.contains("external<I:crate::__bald_dispatch::ForwardIterator + Iterator"));
    assert!(source.contains("unchanged(iter:impl Iterator<Item=usize>)"));
    assert!(source.contains("named(a:&[usize])->impl crate::__bald_dispatch::ForwardIterator + Iterator"));
    assert!(source.contains("filtered(a:&[Entry])->impl crate::__bald_dispatch::ForwardIterator + Iterator"));
    assert!(source.contains("a.iter().filter_map(Entry::item)"));
    assert!(source.contains("unrelated(a:&[usize])->impl Iterator<Item=usize>"));
    assert!(record["Iterator"].parameters.iter().any(|name| name.starts_with("first_iter:")));
    if rattle {
        let (_, tools) = crate::staging::workspace()?;
        crate::probe::run(root, &tools, &graph, &order, &labels, tmp.path())?;
        let units = order.iter().map(|n| (n.clone(), &graph[n], labels[n].as_str())).collect::<Vec<_>>();
        let driver = tmp.path().join("main.rs");
        fs::write(
            &driver,
            "fn main(){ let (a,b,x)=both_iter::run(); assert_eq!(a,3); assert_eq!(b,7); assert_eq!(x,174); println!(\"{a} {b} {x}\"); }",
        )?;
        crate::compare::run_units(root, &units, &driver, Default::default(), tmp.path(), &resolver)?;
        let result: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
        let calls = result["dispatch"]["concrete"].as_object().context("missing concrete counts")?;
        assert_eq!(calls.len(), 2);
        for name in &order[..2] {
            assert!(calls.iter().any(|(key, count)| key.starts_with(&format!("{name}:"))
                && key.ends_with(" Iterator::fold")
                && count == 1));
        }
    } else {
        fs::write(root.join(helper.trim_start_matches("//")).join("src/lib.rs"), "")?;
        assert!(dependency(root, &dir(0)).is_err() && dependency(root, &dir(1)).is_err());
    }
    Ok(())
}

#[test]
fn filter_map_forwarding_is_limited_to_slice_iterators() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let check = |receiver: &str| -> Result<_> {
        let source = format!(
            r#"{}
pub struct Meter;
impl Iterator for Meter {{
    type Item=u32;
    fn next(&mut self)->Option<u32> {{None}}
    fn fold<B,F:FnMut(B,u32)->B>(self,_init:B,_f:F)->B {{panic!("specialized")}}
}}
impl DoubleEndedIterator for Meter {{
    fn next_back(&mut self)->Option<u32>{{None}}
}}
fn check<T:ForwardIterator+ForwardDoubleEndedIterator>(_v:T){{}}
fn f(values:&[u32]){{check({receiver})}}
"#,
            support(true)
        );
        fs::write(dir.join("lib.rs"), source)?;
        Ok(Command::new("rustc")
            .current_dir(dir)
            .args(["--edition", "2024", "--crate-type", "lib", "--emit=metadata", "lib.rs"])
            .output()?)
    };
    let shared = check("values.iter().filter_map(|&x|Some(x))")?;
    ensure!(shared.status.success(), "{}", String::from_utf8_lossy(&shared.stderr));
    let custom = check("Meter.filter_map(Some)")?;
    let err = String::from_utf8_lossy(&custom.stderr);
    ensure!(
        !custom.status.success()
            && err.contains("FilterMap<Meter")
            && err.contains("ForwardIterator")
            && err.contains("ForwardDoubleEndedIterator"),
        "{err}"
    );
    Ok(())
}

#[test]
fn two_independent_providers_share_the_same_trait() -> Result<()> {
    independent(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn two_providers_in_a_generic_caller() -> Result<()> {
    independent(&crate::staging::workspace()?.0, true)
}
fn rust(root: &Path, library: &Path, src: &Path) -> Result<PathBuf> {
    run_rust(root, library, src, b"42 10\n")
}
fn run_rust(root: &Path, library: &Path, src: &Path, expected: &[u8]) -> Result<PathBuf> {
    // The independent rustc execution uses the same Flatten declaration
    // as the host metadata check. The staged test uses the target spelling.
    let input = library.join("lib.rs");
    let lib = root.join("libcounts.rlib");
    let rustc = || {
        let mut c = Command::new("rustc");
        c.args(["--edition=2024", "-O"]);
        c
    };
    let mut build = rustc();
    if library.with_file_name(MANIFEST).exists() {
        let helper = root.join(format!("lib{NAME}.rlib"));
        let source = root.join(format!("{NAME}.rs"));
        fs::write(&source, support(true))?;
        ensure!(
            rustc()
                .args(["--crate-name", NAME, "--crate-type=lib"])
                .arg(&source)
                .arg("-o")
                .arg(&helper)
                .status()?
                .success()
        );
        build.arg("--extern").arg(format!("{NAME}={}", helper.display()));
    }
    ensure!(
        build.args(["--crate-name=counts", "--crate-type=lib"]).arg(input).arg("-o").arg(&lib).status()?.success(),
        "fixture library"
    );
    let bin = root.join("call");
    ensure!(
        rustc()
            .arg("--extern")
            .arg(format!("counts={}", lib.display()))
            .arg("-L")
            .arg(format!("dependency={}", root.display()))
            .arg(src.join("main.rs"))
            .arg("-o")
            .arg(&bin)
            .status()?
            .success(),
        "fixture client"
    );
    let run = Command::new(bin).output()?;
    ensure!(
        run.status.success() && run.stdout == expected,
        "override marker lost: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    Ok(lib)
}

#[test]
fn qualified_alias_function_item_generic_and_unrelated_method() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = fixture(root, SOURCE)?;
    let (label, _) = emit::generate(root, "counts", &p, &BTreeMap::new(), &r)?;
    let library = root.join(label.trim_start_matches("//")).join("src");
    let src = root.join("client");
    fs::create_dir(&src)?;
    fs::write(src.join("main.rs"), DRIVER)?;
    let lib = rust(root, &p.src, &src)?;
    let result = client(root, &label, "counts", &lib, &src, &r)?.unwrap();
    assert!(result["concrete"].as_object().is_some_and(|m| m.len() == 2));
    let rewritten = fs::read_to_string(src.join("main.rs"))?;
    assert_eq!(rewritten.matches(".wrapping_add(b)").count(), 5);
    assert_eq!(rewritten.matches("use crate::__bald_dispatch::MapFold as _;").count(), 2);
    assert!(rewritten.contains("pub(crate) struct MapSource"));
    assert!(rewritten.contains("pub(crate) struct Mapped"));
    assert!(rewritten.contains("__bald_finish(0u8"));
    assert!(rewritten.contains(".map(Weighted).sum::<u32>()"));
    assert!(rewritten.contains("hidden(m: Meter<'_>) -> impl crate::__bald_dispatch::ForwardIterator + Iterator"));
    assert!(fs::read_to_string(library.join("lib.rs"))?.contains("Unrelated.fold(3)"));
    rust(root, &library, &src)?;
    Ok(())
}

#[test]
fn nested_impl_and_generic_bound_use_the_resolved_companion() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = fixture(root, "mod outer;")?;
    fs::write(
        p.src.join("outer.rs"),
        r#"
        pub mod nested {
            pub trait ForwardClone {}
            pub struct Wrapper<T>(pub T);
            impl<T: Clone> Clone for Wrapper<T> {
                fn clone(&self) -> Self { Self(self.0.clone()) }
                fn clone_from(&mut self, other: &Self) { self.0.clone_from(&other.0); }
            }
            pub fn copy(a: &mut Wrapper<u8>, b: &Wrapper<u8>) { a.clone_from(b); }
        }
    "#,
    )?;
    let (label, _) = emit::generate(root, "wrapper", &p, &BTreeMap::new(), &r)?;
    let code = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/outer.rs"))?;
    assert!(
        code.contains("impl<T: crate::__bald_dispatch::ForwardClone + Clone> crate::__bald_dispatch::ForwardClone")
    );
    assert!(code.contains("use crate::__bald_dispatch::ForwardClone as _;"));
    assert!(code.contains("impl<T: Clone> Clone for Wrapper"));
    Ok(())
}

#[test]
fn rejects_fallback_in_adapter_and_opaque_call() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = fixture(root, SOURCE)?;
    let (label, _) = emit::generate(root, "counts", &p, &BTreeMap::new(), &r)?;
    let src = root.join("client");
    fs::create_dir(&src)?;
    fs::write(src.join("main.rs"), DRIVER)?;
    let lib = rust(root, &p.src, &src)?;
    for (code, expected) in [
        (
            "fn via<X:IntoIterator<Item=u32>>(x:X)->u32{x.into_iter().fold(1,|a,b|a+b)}",
            "unforwarded call to Iterator::fold",
        ),
        (
            "fn via(m:Meter<'_>)->u32 { fn hidden(m:Meter<'_>)->impl Iterator<Item=u32>+'_ {m.map(|n| n+1)} counts::generic(hidden(m)) }",
            "ForwardIterator",
        ),
        (
            "struct Custom(u32); impl core::iter::Sum<Custom> for u32 { fn sum<I:Iterator<Item=Custom>>(it:I)->Self{it.fold(100,|a,b|a+b.0)} } fn via(m:Meter<'_>)->u32 {m.map(Custom).sum::<u32>()}",
            "impl has stricter requirements than trait",
        ),
        (
            "struct NotStd<'a>(Meter<'a>); impl<'a> NotStd<'a>{fn map(self, f:fn(u32)->u32)->impl Iterator<Item=u32>+'a{self.0.map(f)}} fn via(m:Meter<'_>)->u32 {NotStd(m).map(|x| x + 1).fold(0,|a,b|a+b)}",
            "unforwarded call to Iterator::fold",
        ),
        ("fn via(m:Meter<'_>)->u32 { m.filter(|_|true).fold(1,|a,b|a+b) }", "unforwarded call to Iterator::fold"),
    ] {
        fs::write(
            src.join("main.rs"),
            format!(
                "use counts::Meter; use core::cell::Cell;{code}fn main(){{println!(\"{{}}\",via(Meter(&Cell::new(0),false)))}}"
            ),
        )?;
        let err = client(root, &label, "counts", &lib, &src, &r).unwrap_err();
        ensure!(format!("{err:#}").contains(expected), "unexpected failure: {err:#}");
    }
    Ok(())
}

#[test]
fn repeated_or_ambiguous_binding_is_rejected() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("lib.rs");
    fs::write(&src, "fn fold(){}")?;
    let at = format!("{}:3", src.display());
    let mut plan = Plan::default();
    plan.declare(root, &format!("forward_impl\t{at}\t{at}\ttype\tIterator\tfold\tdef"))?;
    let call = format!("forward_use\t{at}\tdot\tIterator\tfold\ttype\tdef\t{at}\t{at}");
    assert!(plan.uses(root, &format!("forward_binding\t{at}\ttrait\nforward_binding\t{at}\tother\n{call}")).is_err());
    assert!(plan.uses(root, &call).is_err());
    assert!(plan.concrete("", false).is_err());
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn qualified_client_and_counter() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let p = fixture(tmp.path(), SOURCE)?;
    let (label, _) = emit::generate(&root, "counts", &p, &BTreeMap::new(), &r)?;
    let driver = tmp.path().join("client.rs");
    fs::write(&driver, DRIVER)?;
    crate::compare::run_units(&root, &[("counts".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)
}

#[test]
fn unread_platform_file_needs_complete_dispatch_inventories() -> Result<()> {
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let temp = tempfile::tempdir()?;
    let p = fixture(temp.path(), "#[cfg(windows)] mod alternate;")?;
    let alt = "pub fn position(caller: u32) -> u32 { caller + line!() }";
    fs::write(p.src.join("alternate.rs"), alt)?;
    let dest = temp.path().join("new");
    emit::copy(&p.src, &dest)?;
    let inventory = || -> Result<_> {
        [false, true].map(|test| resolver.forward("fixture", &p, &dest, test)).into_iter().collect::<Result<Vec<_>>>()
    };
    let before = inventory()?;
    let check = |old: &[String], new: &[String], discovery: Option<(&str, Option<&str>)>| {
        crate::script::check_dispatch_locations(&p.src, &dest, old, new, discovery, None)
    };
    let both = Some((before[0].as_str(), Some(before[1].as_str())));
    assert_eq!(check(&before, &before, both)?.1, ["alternate.rs"]);
    assert!(check(&before[..1], &before[..1], None).is_err());
    assert!(check(&before, &before, Some((&before[0], None))).is_err());
    let after = [before[0].clone(), before[1].replace("inputs-complete", "")];
    assert!(check(&before, &after, both).is_err());
    let part = [before[0].clone(), format!("{}\ninputs-complete", before[1])];
    assert!(check(&part, &before, None).is_err());
    fs::write(dest.join("alternate.rs"), format!("{alt}\n"))?;
    assert!(check(&before, &before, both).is_err());
    fs::write(dest.join("alternate.rs"), alt)?;
    for actual in [
        "mod alternate;",
        "#[cfg(test)] mod alternate;",
        "#[cfg(not(test))] mod alternate;",
        "const _: &[u8] = include_bytes!(\"alternate.rs\");",
    ] {
        fs::write(dest.join("lib.rs"), actual)?;
        let new = inventory()?;
        assert!(check(&before, &new, both).is_err(), "{actual}");
        assert!(check(&new, &new, None).is_err(), "{actual}");
        assert!(check(&before, &before, Some((&new[0], Some(&new[1])))).is_err(), "{actual}");
    }
    Ok(())
}

#[test]
fn record_an_unchanged_unread_module_during_dispatch() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let dir = tempfile::tempdir()?;
    let p = fixture(dir.path(), &format!("{SOURCE}\n#[cfg(windows)] mod alternate;"))?;
    fs::write(p.src.join("alternate.rs"), "pub fn local(caller: u32) -> u32 { caller }")?;
    let (_, changes) = emit::generate(dir.path(), "counts", &p, &BTreeMap::new(), &r)?;
    let dispatch = changes.iter().find(|v| v["rule"] == "resolved method forwarding").unwrap();
    assert_eq!(dispatch["unread_location_files"], json!(["alternate.rs"]));
    Ok(())
}

#[test]
fn location_declarations_need_an_unchanged_body_and_no_changed_calls() -> Result<()> {
    check_caller("#[track_caller]", 2)?;
    check_caller("#[cfg_attr(test, track_caller)]", 1)
}

fn check_caller(attribute: &str, references: usize) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let p = fixture(temp.path(), "mod library; use library::run as alias; fn f() { alias() }")?;
    fs::write(p.src.join("library.rs"), format!("{attribute}pub fn run(){{}}"))?;
    let dest = temp.path().join("new");
    emit::copy(&p.src, &dest)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let inventory = || -> Result<_> {
        [false, true].map(|test| r.forward("fixture", &p, &dest, test)).into_iter().collect::<Result<Vec<_>>>()
    };
    let before = inventory()?;
    let check = || crate::script::check_forward_locations(&p.src, &dest, &before[0], Some(&before[1]), &inventory()?);
    assert!(check()? >= references);
    check()?;
    fs::write(dest.join("lib.rs"), "mod library; use library::run as alias; fn f() { alias() }\nmod extra{}")?;
    check()?;
    fs::write(dest.join("lib.rs"), "mod library; use library::run as alias; fn f() {\n alias() }")?;
    assert!(check().unwrap_err().to_string().contains("track_caller"));
    fs::write(dest.join("lib.rs"), "mod library; use library::run as alias; fn f() {   alias() }")?;
    assert!(check().unwrap_err().to_string().contains("track_caller"));
    fs::write(
        dest.join("lib.rs"),
        "mod library; use library::run as alias; fn f() { alias() }\nfn run(){} fn g(){run()}",
    )?;
    check()?;
    fs::write(dest.join("lib.rs"), "mod library; fn f() {\n library::run() }")?;
    assert!(check().is_err());
    fs::copy(p.src.join("lib.rs"), dest.join("lib.rs"))?;
    fs::write(dest.join("library.rs"), format!("{attribute}pub fn run(){{panic!()}}"))?;
    assert!(check().is_err());
    Ok(())
}

#[test]
fn unavailable_dev_dependency_is_limited_to_the_original_test_graph() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let mut p = fixture(tmp.path(), &format!("{SOURCE}\n#[cfg(test)]use missing_fixture::cases;"))?;
    let generate = |p: &Package| emit::generate(tmp.path(), "counts", p, &BTreeMap::new(), &r);
    assert!(generate(&p).is_err());
    p.dev_names.insert("missing_fixture".into());
    let (_, changes) = generate(&p)?;
    let report = changes.iter().find(|v| v["rule"] == "resolved method forwarding").unwrap();
    assert_eq!(report["missing_test_dependencies"], json!(["missing_fixture"]));
    p.test = true;
    assert!(generate(&p).is_err());
    Ok(())
}

// A one-name call to a translated script selector uses array::IntoIter.
// Check the remaining sequence after both kinds of short-circuit.
#[test]
#[ignore = "requires strict stock Rattle and a Rust executable comparison"]
fn arrays_of_borrowed_names() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let p = fixture(
        tmp.path(),
        r#"
// A pair of local overrides enables method forwarding for generic callers.
pub struct Empty;
impl Iterator for Empty {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { None }
    fn all<P: FnMut(u8)->bool>(&mut self, _f:P) -> bool { true }
}
impl DoubleEndedIterator for Empty {
    fn next_back(&mut self) -> Option<u8> { None }
    fn rfind<P: FnMut(&u8)->bool>(&mut self, _f:P) -> Option<u8> { None }
}
pub fn names<'a>(mut it: impl Iterator<Item=&'a [u8]>) -> (bool,usize) {
    let ok = it.all(|s| s.starts_with(b"."));
    (ok, it.next().map_or(0, |s| s.len()))
}
pub fn suffix<'a>(mut it:impl DoubleEndedIterator<Item=&'a [u8]>) -> usize {
    let _ = it.rfind(|s| s.ends_with(b"b"));
    it.next_back().map_or(0,|s| s.len())
}
"#,
    )?;
    let graph = Graph::from([("bucket".into(), p)]);
    let r = Resolver::new(&graph)?;
    let p = &graph["bucket"];
    let (label, _) = emit::generate(&root, "bucket", p, &BTreeMap::new(), &r)?;
    let stage = root.join(label.trim_start_matches("//"));
    let code = fs::read_to_string(stage.join("src/lib.rs"))?;
    ensure!(code.contains("it.__bald_all(") && code.contains("it.__bald_rfind("), "missing iterator forwarding");
    let main = tmp.path().join("main.rs");
    fs::write(
        &main,
        r#"
fn main(){
    let good:&[u8]=b".a";
    let bad:&[u8]=b"\xffb";
    let tail:&[u8]=b".end";
    assert!(bucket::names([good].into_iter()).0);
    assert!(!bucket::names([bad].into_iter()).0);
    let empty:[&[u8];0]=[];
    assert!(bucket::names(empty.into_iter()).0);
    let (ok,n)=bucket::names([good,bad,tail].into_iter());
    assert!(!ok);
    assert_eq!(n,4);
    let m=bucket::suffix([good,bad,tail].into_iter());
    assert_eq!(m,2);
    println!("{n} {m}");
}
"#,
    )?;
    crate::compare::run_units(&root, &[("bucket".into(), p, &label)], &main, Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing array client")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict array verdict"
    );
    Ok(())
}
