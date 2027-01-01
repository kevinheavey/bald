use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

pub(super) const SOURCE: &str = r#"
use std::cell::UnsafeCell;
use std::sync::Once;
union Payload<L:Copy,R:Copy> {
    cold:L,
    hot:R,
}
pub struct Lazy<L:Copy,R:Copy> {
    flag:Once,
    data:UnsafeCell<Payload<L,R>>,
}
unsafe impl<L:Copy+Sync,R:Copy+Sync> Sync for Lazy<L,R>{}
impl<L:Copy,R:Copy> Lazy<L,R>{
    pub const fn new(cold:L)->Self {
        Self{flag:Once::new(),data:UnsafeCell::new(Payload{cold})}
    }
    pub fn get(&self)->Option<R>{
        self.flag.is_completed().then(||unsafe{(*self.data.get()).hot})
    }
    pub fn fill(&self,f:impl FnOnce(L)->R)->R {
        self.flag.call_once(||{
            let seed=unsafe{(*self.data.get()).cold};
            let result=f(seed);
            unsafe {(*self.data.get()).hot=result};
        });
        unsafe{(*self.data.get()).hot}
    }
}
"#;

const DRIVER: &str = r#"
use std::sync::atomic::{AtomicUsize,Ordering};
#[repr(C,align(16))]
#[derive(Clone,Copy)]
struct Padded{ first:u8, last:u64 }
fn main(){
    assert_eq!(std::mem::align_of::<Lazy<[u8;16],Padded>>(),16);
    assert_eq!(std::mem::size_of::<Lazy<[u8;16],Padded>>(),32);
    for _ in 0..12{
        let seed=[0x59u8;16];
        let cell:Lazy<[u8;16],Padded>=std::hint::black_box(Lazy::new(seed));
        let count=AtomicUsize::new(0);
        assert!(cell.get().is_none());
        std::thread::scope(|s|{
            for _ in 0..4{
                s.spawn(||{
                    let value=cell.fill(|input|{
                        assert_eq!(input,seed);
                        assert_eq!(count.fetch_add(1,Ordering::SeqCst),0);
                        Padded{first:input[3],last:input[6] as u64+1}
                    });
                    assert_eq!(value.first,0x59);
                    assert_eq!(value.last,0x5a);
                });
            }
        });
        assert_eq!(cell.get().unwrap().last,0x5a);
        assert_eq!(count.load(Ordering::SeqCst),1);
    }
    let poison:Lazy<[u8;16],Padded>=Lazy::new([4;16]);
    for _ in 0..2 {
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(||poison.fill(|_|panic!("failed")))).is_err());
        assert!(poison.get().is_none());
    }
    println!("publication and padding checked");
}
"#;
const ROW: &str = "Payload\tLazy\t16\t16\tcold\t0\t16\t1\thot\t0\t16\t16";

#[test]
fn capture_and_move_a_padded_slot() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("input/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    let wrapper = root.join("compiler");
    crate::reach::build_wrapper(&wrapper)?;
    fs::write(root.join("observe-cells"), "")?;
    let original = root.join("original.rs");
    fs::write(&original, format!("{SOURCE}\n{DRIVER}"))?;
    let reference = root.join("original");
    let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output()?;
    ensure!(sysroot.status.success(), "no sysroot");
    let result = Command::new(&wrapper)
        .env("REACH_DIR", root)
        .args([
            "rustc",
            "--crate-name",
            "slots",
            "--edition=2024",
            "--sysroot",
            std::str::from_utf8(&sysroot.stdout)?.trim(),
            "--target",
            crate::graph::TARGET,
            "-O",
        ])
        .arg(original)
        .arg("-o")
        .arg(&reference)
        .output()?;
    ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let rows = observations(root)?;
    assert_eq!(rows["slots"], BTreeSet::from([ROW.to_string()]));
    let p = Package { src, edition: "2024".into(), cell_layouts: rows["slots"].clone(), ..Default::default() };
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "slots", &p, &BTreeMap::new(), &resolver)?;
    assert!(edits.iter().any(|e| e["rule"] == "closed UnsafeCell union"));
    let package = crate::support::checked_package(root, &label, "slots")?;
    let projected = replay(&package, &json!(rows["slots"]))?;
    assert_eq!(projected, rows["slots"]);
    assert!(replay(&package, &Value::Null).is_err());
    assert!(replay(&package, &json!([ROW.replace("cold\t0\t16", "cold\t0\t8")])).is_err());
    let measured = BTreeMap::from([("slots", &projected)]);
    check_client(root, &measured)?;
    let generated = fs::read_to_string(package.join("src/lib.rs"))?;
    assert!(!generated.contains("union Payload"));
    assert_eq!(generated.matches("self.data.get()").count(), 4);
    assert!(generated.contains("self.flag.call_once(||"));
    let client = root.join("client.rs");
    fs::write(&client, format!("{generated}\n{DRIVER}"))?;
    let executable = root.join("client");
    ensure!(
        Command::new("rustc")
            .args(["--edition=2024", "-O", "-Dwarnings"])
            .arg(client)
            .arg("-o")
            .arg(&executable)
            .status()?
            .success(),
        "cannot compile projected slot"
    );
    for image in [reference, executable] {
        let result = Command::new(image).output()?;
        ensure!(result.status.success() && result.stdout == b"publication and padding checked\n", "{result:?}");
        let stderr = String::from_utf8(result.stderr)?;
        assert!(stderr.contains("failed") && stderr.contains("poisoned"), "{stderr}");
    }
    let evidence = root.join("slots.cells");
    fs::write(&evidence, format!("slots\t{}\n", ROW.replace("cold\t0\t16", "cold\t0\t8")))?;
    let err = check_client(root, &measured).unwrap_err();
    assert!(err.to_string().contains("different union layout"), "{err}");
    fs::copy(&evidence, root.join("missing.cells"))?;
    assert!(observations(root).unwrap_err().to_string().contains("without a compiler unit"));
    fs::remove_file(root.join("missing.cells"))?;
    fs::remove_file(&evidence)?;
    assert!(observations(root).unwrap_err().to_string().contains("missing union observation"));
    // A client that never calls new or get can still see a change in
    // object layout. This also exercises aliases and enclosing types.
    let nested = root.join("nested.rs");
    fs::write(
        &nested,
        format!(
            "{SOURCE}
            type Alias=Lazy<u8,u32>;
            struct Wrapper<A:Copy>(Lazy<A,u16>);
            enum Envelope<T:Copy>{{ Wrapped(Wrapper<T>), Empty }}
            fn main(){{
                let _=std::mem::size_of::<Option<[Alias; 3]>>();
                let _=std::mem::size_of::<Option<[Envelope<u64>; 3]>>();
            }}"
        ),
    )?;
    fs::remove_file(root.join("slots.reach"))?;
    let result = Command::new(&wrapper)
        .env("REACH_DIR", root)
        .args([
            "rustc",
            "--crate-name",
            "slots",
            "--edition=2024",
            "--sysroot",
            std::str::from_utf8(&sysroot.stdout)?.trim(),
            "--target",
            crate::graph::TARGET,
            "--emit=metadata",
        ])
        .arg(nested)
        .arg("-o")
        .arg(root.join("nested.rmeta"))
        .output()?;
    ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert_eq!(
        observations(root)?["slots"],
        BTreeSet::from([
            "Payload\tLazy\t4\t4\tcold\t0\t1\t1\thot\t0\t4\t4".to_owned(),
            "Payload\tLazy\t8\t8\tcold\t0\t8\t8\thot\t0\t2\t2".to_owned()
        ])
    );
    assert!(check_client(root, &measured).unwrap_err().to_string().contains("different union layout"));
    Ok(())
}

#[test]
fn reject_ambiguous_or_nonzero_field_offsets() -> Result<()> {
    for invalid in [
        ROW.replace("16", "8192"),
        ROW.replace("cold\t0", "cold\t1"),
        ROW.replace("hot\t0", "hot\t1"),
        ROW.replace("16\t16\tcold", "8\t16\tcold"),
        ROW.replace("hot\t0\t16\t16", "hot\t0\t16\t3"),
    ] {
        assert!(Layout::read(&BTreeSet::from([invalid])).is_err());
    }
    assert!(Layout::read(&BTreeSet::from([ROW.to_owned(), ROW.replace("cold\t0\t16", "cold\t0\t8")])).is_err());
    Ok(())
}

#[test]
fn reject_indirect_pointers_and_changed_declarations() -> Result<()> {
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    for code in [
        SOURCE.replace("data:UnsafeCell<", "pub data:UnsafeCell<"),
        SOURCE.replace("use std::cell", "type Other = Payload<u32,u64>;\nuse std::cell"),
        SOURCE.replace("use std::cell", "type Other = r#Payload<u32,u64>;\nuse std::cell"),
        SOURCE.replace("let seed=unsafe", "let _escape = self.data.get(); let seed=unsafe"),
        SOURCE.replace("let seed=unsafe", "let Self{data,..}=self; let _=data.get(); let seed=unsafe"),
        SOURCE.replace("union Payload", "#[repr(C)] union Payload"),
        SOURCE.replace("self.data.get()).cold", "self.data.get().wrapping_add(0)).cold"),
        SOURCE.replace("Payload{cold}", "Payload{cold:cold}"),
        SOURCE.replace("use std::cell", "pub fn __rt_first(){}\nuse std::cell"),
    ] {
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("input/src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), &code)?;
        let p = Package {
            src,
            edition: "2024".into(),
            cell_layouts: BTreeSet::from([ROW.to_owned()]),
            ..Default::default()
        };
        let error = apply(&p.src, "slots", &p, &resolver).unwrap_err();
        let msg = format!("{error:#}");
        assert!(
            [
                "plain two-parameter",
                "unsupported union access",
                "expected seed construction",
                "name collision",
                "private UnsafeCell field",
                "unexpected use of the union"
            ]
            .iter()
            .any(|s| msg.contains(s)),
            "{msg}"
        );
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, code);
    }
    Ok(())
}
