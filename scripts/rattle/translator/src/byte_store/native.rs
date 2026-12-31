//! Preserve both source volatility and the width of the final x86-64
//! store. An ordinary store could compile to exactly the same bytes.
use super::*;
use crate::host_archive::{Bridge, exact_code, run};
use std::process::Command;

pub(super) const SYMBOL: &str = "bald_volatile_write_u8";
const HOST: &str = include_str!("host.rs.in");
const BINDINGS: &str = include_str!("bindings.rs.in");
const STORE: &str = "store volatile i8 %value, ptr %dst, align 1";

fn verify_llvm(ir: &str) -> Result<()> {
    let prefix = format!("define void @{SYMBOL}(");
    let mut functions = ir.lines().filter(|line| line.starts_with(&prefix));
    let head = functions.next().context("missing volatile byte store")?;
    ensure!(
        functions.next().is_none() && head.contains(" %dst, i8 noundef zeroext %value)"),
        "unexpected volatile byte ABI"
    );
    let (_, rest) = ir.split_once(head).context("missing volatile byte body")?;
    let (body, _) = rest.split_once("\n}").context("incomplete volatile byte body")?;
    ensure!(
        body.trim().lines().map(str::trim).eq(["start:", STORE, "ret void"]),
        "unexpected volatile byte store: {body}"
    );
    Ok(())
}

fn code(data: &[u8], isolated: bool) -> Result<Value> {
    // mov byte ptr [rdi], sil; ret
    exact_code(data, isolated, [(SYMBOL.into(), vec![0x40, 0x88, 0x37, 0xc3], json!({"llvm_memory":STORE}))])
}

pub(super) fn publish(root: &Path) -> Result<(String, Value)> {
    Bridge {
        name: NAME, host_crate: "byte_store_host", host: HOST, bindings: BINDINGS,
        boundary: "One volatile u8 store on x86-64 Linux. The caller remains responsible for access validity, pointer provenance, and exclusion. No atomics or synchronization."
    }.publish_checked(root, &[SYMBOL], true, |dir, full| {
        verify_llvm(&fs::read_to_string(dir.join("host.ll"))?)?;
        let expected = code(full,false)?;
        run(Command::new("llvm-objcopy").current_dir(dir).args([
            "--only-section=.text.bald_volatile_write_u8","--only-section=.note.GNU-stack","unit.o","native.o"
        ]))?;
        ensure!(code(&fs::read(dir.join("native.o"))?,true)?==expected,"changed volatile byte routine");
        Ok(expected)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_weaker_wider_or_extra_accesses() -> Result<()> {
        let ir = format!(
            "define void @{SYMBOL}(ptr %dst, i8 noundef zeroext %value) {{\nstart:\n    {STORE}\n    ret void\n}}\n"
        );
        verify_llvm(&ir)?;
        for changed in [
            ir.replace("store volatile", "store"),
            ir.replace("volatile i8", "volatile i32"),
            ir.replace("align 1", "align 2"),
            ir.replace("%value,", "0,"),
            ir.replace("zeroext", "signext"),
            ir.replace("ret void", &format!("{STORE}\nret void")),
            ir.repeat(2),
        ] {
            assert!(verify_llvm(&changed).is_err());
        }
        Ok(())
    }
}
