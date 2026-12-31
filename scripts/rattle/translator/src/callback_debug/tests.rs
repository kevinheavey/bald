use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const INPUT: &str = r#"
pub type Handler = Option<unsafe extern "C" fn(i32)>;
#[repr(C)]
#[derive(Debug, Copy, Clone)]
pub struct Action {
    pub handler: Handler,
    pub flags: u32,
    pub restore: Option<unsafe extern "C" fn()>,
}
"#;

fn generate(root: &Path, text: &str) -> Result<(String, Vec<Value>)> {
    let src = root.join("source");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    let p = Package { src, edition: "2021".into(), ..Default::default() };
    let graph = Graph::from([("signals".into(), p)]);
    let r = Resolver::new(&graph)?;
    let (label, report) = emit::generate(root, "signals", &graph["signals"], &BTreeMap::new(), &r)?;
    let staged = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    Ok((fs::read_to_string(staged)?, report))
}

#[test]
fn formatting_keeps_addresses_order_and_option() -> Result<()> {
    let d = tempfile::tempdir()?;
    let (output, report) = generate(d.path(), INPUT)?;
    let record = report
        .iter()
        .find(|change| change["rule"] == "Debug for optional C function pointers")
        .context("missing callback debug report")?;
    assert_eq!(record["records"][0]["fields"].as_object().unwrap().len(), 2);
    assert!(output.contains("pub handler: Handler,"));
    assert!(output.contains("pub restore: Option<unsafe extern \"C\" fn()>,"));
    let file = d.path().join("main.rs");
    let code = r#"
unsafe extern "C" fn invoke(v:i32){assert_eq!(v,17);}
unsafe extern "C" fn resume(){}
fn main() {
    for handler in [None, Some(invoke as unsafe extern "C" fn(i32))] {
        for restore in [None, Some(resume as unsafe extern "C" fn())] {
            let a=original::Action{handler,flags:27,restore};
            let b=translated::Action{handler,flags:27,restore};
            assert_eq!(format!("{a:?}"),format!("{b:?}"));
            assert_eq!(format!("{a:#?}"),format!("{b:#?}"));
            if let Some(call)=b.handler {unsafe{call(17)}}
        }
    }
}
"#;
    fs::write(&file, format!("mod original{{{INPUT}}}\nmod translated{{{output}}}\n{code}"))?;
    let exe = d.path().join("check");
    ensure!(
        Command::new("rustc").args(["--edition=2021", "-Dwarnings"]).arg(file).arg("-o").arg(&exe).status()?.success()
    );
    ensure!(Command::new(exe).status()?.success());
    Ok(())
}

#[test]
fn unrelated_debug_implementations_stay_put() -> Result<()> {
    let text = r#"
#[repr(C)]
#[derive(Debug)]
pub struct Callback { pub f:Option<fn()> }
#[repr(C)]
pub struct Custom { pub g:Option<unsafe extern "C" fn()> }
impl core::fmt::Debug for Custom {
    fn fmt(&self, f:&mut core::fmt::Formatter<'_>)->core::fmt::Result{ f.write_str("hidden") }
}
"#;
    let d = tempfile::tempdir()?;
    let (out, _) = generate(d.path(), text)?;
    assert!(out.contains(text));
    assert!(!out.contains("transmute"));
    Ok(())
}

#[test]
fn changed_callback_type_and_hidden_derive_fail() -> Result<()> {
    for (input, reason) in [
        (
            INPUT.replacen(
                "pub type Handler",
                r#"#[cfg(test)] pub type Handler=Option<unsafe extern "C" fn(u32)>;
#[cfg(not(test))] pub type Handler"#,
                1,
            ),
            "callback Debug differs",
        ),
        (
            INPUT.replace(
                "#[derive(Debug, Copy, Clone)]",
                r#"#[cfg_attr(target_pointer_width="64", derive(Debug, Copy, Clone))]"#,
            ),
            "unsupported callback attribute",
        ),
    ] {
        let d = tempfile::tempdir()?;
        let error = generate(d.path(), &input).unwrap_err();
        ensure!(format!("{error:#}").contains(reason), "expected {reason}, got {error:#}");
        ensure!(!d.path().join("bald_translated").exists());
    }
    Ok(())
}
