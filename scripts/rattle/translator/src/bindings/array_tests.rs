use super::tests::package;
use super::*;

#[test]
fn integer_array_bodies_preserve_the_record_and_operations() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let provider = package(
        root,
        "api",
        r#"
        mod table {
            unsafe extern "C"{pub fn getpid()->i32;}
            #[repr(C)]#[derive(Clone,Copy)]pub struct Block{data:[u16;4]}
            #[repr(C)]#[derive(Clone,Copy)]pub struct Other{data:[u16;4]}
            #[inline] pub fn mark(p:&mut Block, i:usize){
                let width=core::mem::size_of_val(&p.data[0])*8;
                let (word,bit)=(i/width,i%width);
                p.data[word]|=1<<bit;
            }
            pub fn clear(p:&mut Block){p.data.fill(0);}
            pub unsafe extern "C" fn check(i:usize,p:*const Block)->bool{
                ((*p).data[i/16] & (1<<(i%16)))!=0
            }
            pub fn unrelated(p:&Block)->u16{p.data[0]}
            pub fn captured(p:&Block)->u16{unrelated(p)+p.data[1]}
            pub fn twice(p:&Block,q:&Other)->u16{p.data[0]+q.data[1]}
            pub fn pinned(p:&'static Block)->u16{p.data[3]}
            pub fn branch(p:&Block)->u16{if p.data[0]==0{p.data[1]}else{1}}
            pub fn generic<const N:usize>(p:&Block)->u16{p.data[N]}
            mod shadow{
                use super::Block;
                fn size_of_val(_: &u16)->usize{8}
                pub fn size(p:&Block)->usize{size_of_val(&p.data[0])}
            }
            pub use shadow::size;
        }
        pub use table::*;
    "#,
        true,
    )?;
    let mut graph = Graph::from([("platform_bits".into(), provider)]);
    let client = r#"
        use platform_bits::*;
        pub fn run(p:&mut Block,i:usize)->bool{
            unsafe{getpid();}
            clear(p);
            mark(p,i);
            unsafe{check(i,p)}
        }
    "#;
    graph.insert("client".into(), package(root, "client", client, false)?);
    for (name, body) in [
        ("escape", "mark as usize"),
        ("generic", "generic::<2>(p) as usize"),
        ("captured", "captured(p) as usize"),
        ("branch", "branch(p) as usize"),
        ("shadow", "size(p)"),
        ("twice", "twice(p,q) as usize"),
        ("static_arg", "pinned(p) as usize"),
    ] {
        let source =
            format!("use platform_bits::*; pub fn f(p:&'static Block,q:&Other)->usize{{unsafe{{getpid();}} {body}}}");
        graph.insert(name.into(), package(root, name, &source, false)?);
    }
    let r = Resolver::new(&graph)?;
    let p = project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?
        .context("missing array projection")?;
    assert_eq!(p.allowed, BTreeSet::from(["client".into()]), "{:?}", p.refused);
    assert_eq!(p.refused.len(), 7);
    assert_eq!(p.stage, PARTIAL);
    let items = &p.report["bindings"]["declarations"];
    assert_eq!(items.as_object().unwrap().len(), 5);
    assert_eq!(items["mark"]["inline"]["abi"], "Rust");
    assert_eq!(items["mark"]["inline"]["record"], "Block");
    assert_eq!(items["mark"]["inline"]["argument"], 0);
    assert_eq!(items["Block"]["layout"]["private_fields"], json!(["data"]));
    assert_eq!(items["check"]["inline"]["unsafe"], true);
    assert_eq!(items["check"]["inline"]["argument"], 1);
    assert_eq!(items["check"]["inline"]["pointer_assertions"], true);
    assert_eq!(items["mark"]["inline"]["pointer_assertions"], false);
    assert!(items["unrelated"].is_null());
    let source = fs::read_to_string(root.join(p.label.trim_start_matches("//")).join("src/lib.rs"))?;
    for (old, new) in [
        ("16usize", "8usize"),
        ("data: [u16; 4]", "pub data: [u16; 4]"),
        ("|=", "^="),
        ("1u16 <<", "2u16 <<"),
        (".fill(0u16)", ".fill(1u16)"),
        ("*const crate::Block", "&crate::Block"),
        ("unsafe extern \"C\" fn check", "unsafe fn check"),
        ("#[inline]", ""),
    ] {
        let bad = source.replace(old, new);
        assert_ne!(source, bad, "{old} in {source}");
        let changed = root.join("changed.rs");
        fs::write(&changed, bad)?;
        let lib = root.join("libchanged.rmeta");
        r.binding_metadata("platform_bits", &changed, &lib)?;
        let err = r.check_bindings("client", &graph["client"], "platform_bits", &lib, false, View::Rust).unwrap_err();
        assert!(format!("{err:#}").contains("resolved declarations changed"), "{err:#}");
    }
    let changed = root.join("nostd.rs");
    fs::write(&changed, format!("#![no_std]\n{source}"))?;
    let lib = root.join("libnostd.rmeta");
    r.binding_metadata("platform_bits", &changed, &lib)?;
    let err = r.check_bindings("client", &graph["client"], "platform_bits", &lib, false, View::Rust).unwrap_err();
    assert!(format!("{err:#}").contains("resolved declarations changed"), "{err:#}");
    Ok(())
}
