use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const INPUT: &str = r#"
#![deny(warnings)]
macro_rules! keep { ($value:expr)=>{ $value } }
type Entry = (&'static str, &'static str, u32);
#[inline(never)]
fn select<const MODE:bool>(arg:u32)->Entry{
    let (name, tag, width) = const { if MODE { ("left", "L", 7) } else { ("right", "R", 15) } };
    (keep!(name), tag, arg.wrapping_add(width))
}
pub fn indirect<const MODE:bool>(v:Result<u32,u32>)->Result<u32,Entry>{
    v.map_err(select::<MODE>)
}
pub fn direct()->fn(u32)->Entry { select::<true> }
pub fn reverse()->fn(u32)->Entry { select::<false> }
"#;
const CLIENT: &str = r#"
fn main(){
    for x in [0u32,1,2,0x80000000,u32::MAX] {
        let a=("left","L",x.wrapping_add(7));
        let b=("right","R",x.wrapping_add(15));
        assert_eq!(flags::direct()(x),a);
        assert_eq!(flags::reverse()(x),b);
        assert_eq!(flags::indirect::<true>(Err(x)),Err(a));
        assert_eq!(flags::indirect::<false>(Err(x)),Err(b));
        assert_eq!(flags::indirect::<false>(Ok(x)),Ok(x));
        println!("{} {}",a.2,b.2);
    }
}
"#;

fn graph(dir: &Path, input: &str) -> Result<Graph> {
    let src = dir.join("flags");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), input)?;
    Ok(Graph::from([(
        "flags".into(),
        Package { src, edition: "2024".into(), profile: json!({"debug_assertions":false}), ..Default::default() },
    )]))
}

fn run(root: &Path, strict: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = tmp.path();
    let g = graph(out, INPUT)?;
    let r = Resolver::new(&g)?;
    let p = &g["flags"];
    let (label, changes) = emit::generate(root, "flags", p, &BTreeMap::new(), &r)?;
    let record = changes.iter().find(|v| v["rule"] == "Boolean literal choices").context("missing choice")?;
    assert_eq!(record["edits"][0]["types"], json!(["(&str, &str, u32)", "(&str, &str, u32)"]));
    let file = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    assert_eq!(fs::read_to_string(&file)?, INPUT.replace("= const {", "=       {"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    if strict {
        let client = out.join("main.rs");
        fs::write(&client, CLIENT)?;
        crate::compare::run_units(root, &[("flags".into(), p, &label)], &client, Default::default(), out, &r)?;
        let report: Value = serde_json::from_slice(&fs::read(out.join("comparison.json"))?)?;
        let target = report["client_label"].as_str().context("missing client label")?;
        let binary = root.join("bazel-bin").join(target.trim_start_matches("//")).join("driver_compare");
        check_code(&binary, out)?;
    }
    Ok(())
}

// The executable also contains a generic body that branches. Check
// every specialized copy, then count the executed ones to make sure
// both function-pointer and Result::map_err calls used those copies.
fn check_code(binary: &Path, out: &Path) -> Result<()> {
    let dump = Command::new("objdump").args(["-dC", "--no-show-raw-insn"]).arg(binary).output()?;
    ensure!(dump.status.success(), "disassembling literal choices");
    let text = String::from_utf8(dump.stdout)?;
    let mut widths = BTreeMap::new();
    for block in text.split("\n\n") {
        let mut lines = block.lines();
        let Some((_, target)) = lines.next().and_then(|s| s.split_once(" <")) else { continue };
        let Some(name) = target.strip_suffix(">:").filter(|s| s.starts_with("flags::select#")) else { continue };
        let mut amount = None;
        let mut returned = false;
        for line in lines {
            let (_, asm) = line.split_once(':').context("missing instruction")?;
            let mut words = asm.split_ascii_whitespace();
            match words.next() {
                Some("ret") => {
                    returned = true;
                    break;
                }
                Some("lea" | "mov") => {}
                Some("add") if amount.is_none() => {
                    let value = words.next().and_then(|args| args.split_once(',')).context("missing immediate")?.0;
                    ensure!(matches!(value, "$0x7" | "$0xf"), "unexpected literal {value}");
                    amount = Some(value);
                }
                _ => anyhow::bail!("unexpected instruction in a specialized choice {asm}"),
            }
        }
        ensure!(returned, "missing return");
        let k = amount.context("missing constant width")?;
        ensure!(widths.insert(name, k).is_none_or(|prev| prev == k), "conflicting copies");
    }
    let mut values = widths.values().copied().collect::<Vec<_>>();
    values.sort();
    ensure!(values == ["$0x7", "$0xf"], "missing specialized code {widths:?}");
    let path = out.join("choices.log");
    let trace = Command::new("qemu-x86_64")
        .args(["-cpu", "max", "-d", "in_asm,exec,nochain", "-D"])
        .arg(&path)
        .arg(binary)
        .output()?;
    ensure!(
        trace.status.success()
            && trace.stderr.is_empty()
            && trace.stdout == b"7 15\n8 16\n9 17\n2147483655 2147483663\n6 14\n",
        "unexpected traced result"
    );
    let log = fs::read_to_string(path)?;
    let mut counts = BTreeMap::new();
    for line in log.lines().filter(|l| l.starts_with("Trace ")) {
        let Some((_, symbol)) = line.rsplit_once("] ") else { continue };
        if symbol.starts_with("flags::select") {
            ensure!(widths.contains_key(symbol), "observed generic dispatch in {symbol}");
            *counts.entry(symbol).or_insert(0) += 1;
        }
    }
    ensure!(counts.len() == 2 && counts.values().all(|&n| n == 10), "unexpected choice counts {counts:?}");
    Ok(())
}

#[test]
fn preserves_indirect_calls_macro_locations_and_numeric_types() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires staged Rattle, Bazel, GNU objdump and qemu-x86_64"]
fn strict_literal_choices() -> Result<()> {
    run(&crate::staging::workspace()?.0, true)
}

#[test]
fn never_moves_evaluation_or_reinterprets_a_macro() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let file = tmp.path().join("lib.rs");
    let probe = |expr: &str| -> Result<bool> {
        fs::write(&file, format!("fn value<const B:bool>(){{let _={expr};}}"))?;
        Ok(!plan(std::slice::from_ref(&file))?.is_empty())
    };
    assert!(probe("const {if B {1} else {2}}")?);
    assert!(probe("const {if B {(true, ('a', b'b'))} else {(false, ('c', b'd'))}}")?);
    for expr in [
        "const {if B {fatal()} else {2}}",
        "const {if B {panic!()} else {2}}",
        "const {if B {1/0} else {2}}",
        "const {if B {X} else {Y}}",
        "const {if B {&[3]} else {&[2]}}",
        "const {if B {let x=1;x} else {2}}",
        "const {if !B {1} else {2}}",
        "const {if OTHER {true} else {false}}",
        "const {if B {#[cfg(a)] 1} else {2}}",
        "m!(const {if B {1} else {2}})",
    ] {
        assert!(!probe(expr)?, "{expr}");
    }
    Ok(())
}

#[test]
fn expansion_and_configuration_disagreements_stop_generation() -> Result<()> {
    let old = tokens("const {if B {1} else {2}}; call();")?;
    let check = |text: &str| checked_expansion(&old, &tokens(text)?, BTreeMap::from([("B", 1)]));
    check("{if B {1} else {2}}; call();")?;
    assert!(check("{if B {1} else {3}}; call();").is_err());
    assert!(check("{if B {1} else {2}}; other();").is_err());
    assert!(check("const {if B {1} else {2}}; call();").is_err());
    let tmp = tempfile::tempdir()?;
    let g = graph(
        tmp.path(),
        r#"
        fn pick<const B:bool>() -> bool {
            #[cfg(test)] const B:bool=false;
            let x=const { if B { true } else { false } };
            x
        }
        pub fn go()->bool{pick::<true>()}
    "#,
    )?;
    let p = &g["flags"];
    let r = Resolver::new(&g)?;
    let file = p.src.join("lib.rs");
    let err = apply(&p.src, std::slice::from_ref(&file), "flags", p, &r).unwrap_err();
    ensure!(format!("{err:#}").contains("shadowed"), "{err:#}");
    Ok(())
}
