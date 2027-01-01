//! Cross-crate mutable output calls, with the same closure shape as an
//! independent frame processor. No codec or method name is significant.
use super::*;
use crate::{
    compare::fixture::{native_c_client, rust_graph_client},
    emit,
    graph::Graph,
};

const PROVIDER: &str = r#"
pub type Outcome = Result<usize, usize>;
pub unsafe trait Region {
    unsafe fn fill<F:FnOnce(&mut [u8],usize)->Outcome>(&mut self, f:F)->Outcome;
}
unsafe impl Region for [u8] {
    unsafe fn fill<F:FnOnce(&mut [u8],usize)->Outcome>(&mut self, f:F)->Outcome {
        let n = self.len();
        f(self,n)
    }
}
pub struct Fixed(pub [u8;3]);
unsafe impl Region for Fixed {
    unsafe fn fill<F:FnOnce(&mut [u8],usize)->Outcome>(&mut self, f:F)->Outcome { f(&mut self.0,3) }
}
fn step(out:&mut [u8],n:usize,input:&[u8],level:i32)->Outcome {
    if input.len()>n{return Err(n)}
    for i in 0..input.len() {out[i]=input[i]^level as u8;}
    Ok(input.len())
}
pub fn unpack<D:Region+?Sized>(dst:&mut D,input:&[u8])->Outcome {
    unsafe { dst.fill(|out,n| step(out,n,input,0)) }
}
pub fn pack<D:?Sized+Region>(dst:&mut D,input:&[u8],level:i32)->Outcome {
    unsafe { dst.fill(|out,n| step(out,n,input,level)) }
}
pub fn wrong<D:?Sized+Region>(dst:&mut D,input:&[u8])->Outcome {
    unsafe { dst.fill(|out,n| step(out,n,input,1))?; }
    Ok(0)
}
pub fn by_value<D:?Sized+Region>(dst:&mut D,input:&[u8])->Option<usize> {
    unsafe { dst.fill(|out,n| step(out,n,input,0)).ok() }
}
pub fn sized<D:Region>(dst:&mut D,input:&[u8])->Outcome {
    unsafe { dst.fill(|out,n| step(out,n,input,0)) }
}
"#;
const USER: &str = r#"
pub fn check() {
    let mut fixed=frame::Fixed([0;3]);
    let mut array=[0u8;5];
    let slice=&mut array[..];
    let sum=frame::pack(&mut *slice, &[1,2,3], 7);
    assert_eq!(sum,Ok(3));
    assert_eq!(slice,&[6,5,4,0,0]);
    let read=|b:&mut [u8], src:&[u8]| frame::unpack(&mut *b, src);
    assert_eq!(read(&mut *slice, &[2,3]), Ok(2));
    assert_eq!(read(&mut slice[1..2], &[5,6]), Err(1));
    assert_eq!(slice,&[2,3,4,0,0]);
    assert_eq!(frame::unpack(&mut fixed, slice),Err(3));
    let other=frame::unpack(&mut fixed, &slice[..3]);
    assert_eq!(other,Ok(3));
    assert_eq!(fixed.0,[2,3,4]);
}
"#;

fn run(root: &Path, native: bool) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let mut graph = Graph::new();
    for (name, contents) in [("frame", PROVIDER), ("consumer", USER)] {
        let src = temp.path().join(name).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), contents)?;
        graph.insert(name.into(), Package { src, edition: "2024".into(), ..Default::default() });
    }
    graph.get_mut("consumer").unwrap().deps.insert("frame".to_owned());
    let r = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "frame", &graph["frame"], &BTreeMap::new(), &r)?;
    let exports = edits.iter().find(|e| e["rule"] == "public byte sink delegates").context("missing byte outputs")?;
    let copies = exports["copies"].as_array().unwrap();
    let names = copies.iter().map(|c| c["source"].as_str().unwrap()).collect::<Vec<_>>();
    assert_eq!(names, ["unpack", "pack"]);
    let provider = root.join(label.trim_start_matches("//"));
    let labels = BTreeMap::from([("frame".to_owned(), label)]);
    let (client, edits) = emit::generate(root, "consumer", &graph["consumer"], &labels, &r)?;
    let uses = edits.iter().find(|e| e["rule"] == "imported byte sink calls").context("missing imports")?;
    let calls = uses["sites"].as_array().unwrap();
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0]["owner"], "::check");
    assert!(calls[1]["owner"].as_str().unwrap().contains("{closure"));
    let actual = root.join(client.trim_start_matches("//"));
    let transformed = fs::read_to_string(actual.join("src/lib.rs"))?;
    assert_eq!(transformed.matches("frame::__rattle_sink_").count(), 2);
    assert_eq!(transformed.matches("frame::unpack(&mut fixed,").count(), 2);
    assert_eq!(fs::read_to_string(graph["frame"].src.join("lib.rs"))?, PROVIDER);
    assert_eq!(fs::read_to_string(graph["consumer"].src.join("lib.rs"))?, USER);
    let main = r#"fn main(){consumer::check();println!("frames passed");}"#;
    rust_graph_client(&graph, &r, "consumer", main, b"frames passed\n")?;
    if native {
        return native_c_client(root, &client, main, b"frames passed\n");
    }

    // Checking the enclosing function alone misses argument changes
    // inside the client's independently compiled worker closure.
    let caller = temp.path().join("caller");
    fs::create_dir(&caller)?;
    emit::copy(&actual.join("src"), &caller.join("src"))?;
    for name in ["dispatch.json", "byte_sink_calls.json"] {
        fs::copy(actual.join(name), caller.join(name))?;
    }
    let imported = &calls[1];
    let alias = imported["generated"].as_str().unwrap();
    let identity = imported["identity"].as_str().unwrap();
    let spec = format!("import,{alias},{identity},unpack");
    let owner = format!("{},{alias}", imported["owner"].as_str().unwrap());
    let inspect = |spec: &str, owner: &str| {
        r.slice_calls("consumer", &graph["consumer"], &caller.join("src"), false, spec, owner)
    };
    let before = inspect(&spec, &owner)?;
    assert!(inspect(&spec.replace(identity, &"e".repeat(32)), &owner).is_err());
    assert!(inspect(&spec, &format!("{owner},{alias}")).is_err());
    let changed = transformed.replace("&mut *b, src", "&mut *b, &src[1..]");
    assert_ne!(transformed, changed);
    fs::write(caller.join("src/lib.rs"), changed)?;
    assert_ne!(before, inspect(&spec, &owner)?);

    // Tamper with just the closure code. Comparing only signatures or
    // parent bodies would miss the difference.
    let copy = &copies[1];
    let from = copy["source"].as_str().unwrap();
    let key = copy["identity"].as_str().unwrap();
    let spec = format!("sink,{},{key},{from}", copy["generated"].as_str().unwrap());
    let src = temp.path().join("altered");
    emit::copy(&provider.join("src"), &src)?;
    let inspect = |spec: &str| r.slice_calls("frame", &graph["frame"], &src, false, spec, "");
    inspect(&spec)?;
    assert!(inspect(&spec.replace(key, &"f".repeat(32))).is_err());
    let file = src.join("lib.rs");
    let original = fs::read_to_string(&file)?;
    let altered = original.replace("input , level)", "input , level + 1)");
    assert_ne!(original, altered);
    fs::write(file, altered)?;
    assert!(inspect(&spec).is_err());
    Ok(())
}

#[test]
fn cross_crate_callbacks() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "stock Rattle executable comparison"]
fn native_callbacks() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    run(&root, true)
}
