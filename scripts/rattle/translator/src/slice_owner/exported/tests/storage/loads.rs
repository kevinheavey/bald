//! Check the actual optimized x86-64 verdict. This is a code generation
//! regression test, separate from the theorem and the value comparisons.
use anyhow::{Result, ensure};
use std::{collections::BTreeSet, path::Path, process::Command};

fn pair(text: &str) -> bool {
    let mut seen = BTreeSet::new();
    let mut paired = false;
    let mut tails = false;
    let mut mask = false;
    for line in text.lines() {
        tails |= line.contains("BYTE PTR [");
        mask |= line.contains("and ") && line.ends_with(",0x7");
        let Some((_, operand)) = line.split_once(",QWORD PTR [") else { continue };
        let Some((address, _)) = operand.split_once(']') else { continue };
        if !address.contains('*') {
            continue;
        }
        let (base, displacement) = if let Some((reg, dist)) = address.split_once("+0x") {
            let Ok(n) = i32::from_str_radix(dist, 16) else { continue };
            (reg, n)
        } else if let Some((reg, dist)) = address.split_once("-0x") {
            let Ok(n) = i32::from_str_radix(dist, 16) else { continue };
            (reg, -n)
        } else {
            (address, 0)
        };
        paired |= seen.contains(&(base, displacement - 8)) || seen.contains(&(base, displacement + 8));
        seen.insert((base, displacement));
    }
    paired && mask && tails
}

pub(super) fn check(verdict: &Path) -> Result<()> {
    for function in ["inv_memchr", "inv_memrchr"] {
        let symbol = format!("bstr::byteset::scalar::{function}");
        let asm = Command::new("objdump")
            .args(["-d", "--no-show-raw-insn", "-Mintel", &format!("--disassemble={symbol}")])
            .arg(verdict)
            .output()?;
        ensure!(asm.status.success() && asm.stderr.is_empty(), "objdump: {asm:?}");
        let text = std::str::from_utf8(&asm.stdout)?;
        ensure!(text.contains(&format!("<{symbol}>:")) && pair(text), "review generated {symbol}:\n{text}");
    }
    Ok(())
}

#[test]
fn require_adjacent_native_loads_on_the_same_base() {
    let code =
        "and    ecx,0x7\ncmp    BYTE PTR [rcx],dl\nmov r9,QWORD PTR [rcx+rax*1-0x10]\nmov r9,QWORD PTR [rcx+rax*1-0x8]";
    assert!(pair(code));
    assert!(pair(&code.replace("-0x10", "").replace("-0x8", "+0x8")));
    assert!(!pair(&code.replace("-0x8", "+0x8")));
    assert!(!pair(&code.replace("rax*1-0x8", "rdx*1-0x8")));
    assert!(!pair(&code.replace("QWORD", "BYTE")));
    assert!(!pair(&code.replace("BYTE", "QWORD")));
    assert!(!pair(&code.replace("0x7", "0x3")));
}
