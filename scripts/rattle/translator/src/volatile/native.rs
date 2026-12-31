//! Preserve source-level volatility as well as the optimized transfer width.
//! On x86 the same instructions could also implement a nonvolatile copy.
use super::*;
use crate::host_archive::{Bridge, exact_code, run};
use std::process::Command;

const HOST: &str = include_str!("host.rs.in");
const BINDINGS: &str = include_str!("bindings.rs.in");
const READ: &str = "bald_volatile_pair_read";
const WRITE: &str = "bald_volatile_pair_write";

fn memory(ir: &str, name: &str) -> Result<String> {
    let prefix = format!("define void @{name}(");
    let mut functions = ir.split('\n').filter(|line| line.starts_with(&prefix));
    let header = functions.next().with_context(|| format!("missing LLVM definition for {name}"))?;
    ensure!(functions.next().is_none(), "duplicate LLVM definition for {name}");
    let (_, tail) = ir.split_once(header).context("missing LLVM body")?;
    let (body, _) = tail.split_once("\n}").context("incomplete LLVM function")?;
    let operations = body
        .lines()
        .map(str::trim)
        .filter(|line| {
            line.contains("load ")
                || line.contains("store ")
                || line.contains("getelementptr ")
                || line.contains("volatile")
                || line.contains("call ")
                || line.contains("atomic")
        })
        .collect::<Vec<_>>()
        .join("\n");
    Ok(operations)
}

fn verify_llvm(ir: &str) -> Result<[String; 2]> {
    // Pinned rustc loads a MaybeUninit pointer pair as one volatile i128.
    // Its store is split into two volatile pointer stores. A byte array
    // with the same size and alignment uses a different operation.
    let read = memory(ir, READ)?;
    let write = memory(ir, WRITE)?;
    ensure!(
        read == "\
%0 = load volatile i128, ptr %slot, align 8
store ptr %1, ptr %out, align 8
%3 = getelementptr inbounds nuw i8, ptr %out, i64 8
store ptr %2, ptr %3, align 8",
        "changed volatile pair load: {read}"
    );
    ensure!(
        write
            == "\
%_4.0 = load ptr, ptr %input, align 8
%0 = getelementptr inbounds nuw i8, ptr %input, i64 8
%_4.1 = load ptr, ptr %0, align 8
store volatile ptr %_4.0, ptr %slot, align 8
%1 = getelementptr inbounds nuw i8, ptr %slot, i64 8
store volatile ptr %_4.1, ptr %1, align 8",
        "changed volatile pair store: {write}"
    );
    Ok([read, write])
}

fn code(object: &[u8], isolated: bool, operations: &[String; 2]) -> Result<Value> {
    // Load two words from rsi, then store them to rdi, in address order.
    let expected = [0x48, 0x8b, 0x06, 0x48, 0x8b, 0x4e, 0x08, 0x48, 0x89, 0x07, 0x48, 0x89, 0x4f, 0x08, 0xc3];
    exact_code(
        object,
        isolated,
        [READ, WRITE]
            .into_iter()
            .zip(operations)
            .map(|(symbol, ir)| (symbol.into(), expected.to_vec(), json!({"llvm_memory":ir}))),
    )
}

pub(super) fn publish(root: &Path) -> Result<(String, Value)> {
    Bridge{
        name:NAME,host_crate:"volatile_host",host:HOST,bindings:BINDINGS,
        boundary:"x86-64 Linux only. Rust volatile access to MaybeUninit of two pointer words. No atomics, synchronization, race freedom or automatic axioms."
    }.publish_checked(root,&[READ,WRITE],true,|dir,full|{
        let ir = fs::read_to_string(dir.join("host.ll"))?;
        let operations = verify_llvm(&ir)?;
        let expected = code(full,false,&operations)?;
        run(Command::new("llvm-objcopy").current_dir(dir).args([
            "--only-section=.text.bald_volatile_pair_*","--only-section=.note.GNU-stack","unit.o","native.o"
        ]))?;
        ensure!(code(&fs::read(dir.join("native.o"))?,true,&operations)?==expected,"changed volatile access routines");
        Ok(expected)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    #[ignore = "requires the pinned rustc and LLVM tools"]
    fn volatile_operations_survive_extraction() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let (label, report) = publish(root)?;
        assert_eq!(publish(root)?, (label, report.clone()));
        let mut ir = String::new();
        for symbol in [READ, WRITE] {
            let ops = report["symbols"][symbol]["llvm_memory"].as_str().unwrap();
            ir.push_str(&format!("define void @{symbol}() {{\n{ops}\n}}\n"));
        }
        verify_llvm(&ir)?;
        for changed in [
            ir.replacen("load volatile", "load", 1),
            ir.replacen("store volatile", "store", 1),
            ir.replace("i128", "i64"),
            ir.replace("i64 8", "i64 4"),
            ir.replace("align 8", "align 1"),
            ir.replace("volatile ptr %_4.1", "volatile ptr %_4.0"),
        ] {
            assert!(verify_llvm(&changed).is_err());
        }
        Ok(())
    }
}
