//! Compare fold partitions and checksum all direct and indirect calls.
pub mod pe_shared;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::Rng;
use pe_shared::{Case, ENTRY, Outcome, X64};
use std::{
    collections::{BTreeMap, BTreeSet},
    process::ExitCode,
};

#[derive(serde::Serialize)]
struct Function {
    kind: &'static str,
    other: Option<usize>,
    value: u32,
    align: u32,
    meta: Option<u8>,
    object: usize,
}
impl Function {
    fn body(&self, x64: bool) -> String {
        let other = self.other.unwrap_or_default();
        let value = self.value;
        match (x64, self.kind) {
            (true, "leaf") => format!("leal {value}(%rcx), %eax\nretq\n"),
            (true, "call") => format!("subq $40, %rsp\ncallq f_{other}\naddl ${value}, %eax\naddq $40, %rsp\nretq\n"),
            (true, "load") => format!("movl c_{other}(%rip), %eax\naddl %ecx, %eax\nretq\n"),
            (false, "leaf") => format!("add w0, w0, #{value}\nret\n"),
            (false, "call") => {
                format!("stp x29, x30, [sp, #-16]!\nbl f_{other}\nadd w0, w0, #{value}\nldp x29, x30, [sp], #16\nret\n")
            }
            (false, "load") => format!("adrp x8, c_{other}\nldr w8, [x8, :lo12:c_{other}]\nadd w0, w0, w8\nret\n"),
            _ => unreachable!(),
        }
    }
}
fn generate(c: &Case<'_>, r: &mut Rng, safe: bool) -> Result<(Vec<String>, u32)> {
    let count = r.int(6, 16);
    let constants: Vec<u32> = (0..r.int(1, 4)).map(|_| r.choice(&[5, 6])).collect();
    let functions: Vec<_> = (0..count)
        .map(|i| {
            let kind = r.choice(&["leaf", "load", "call", "call"][..if i + 1 < count { 4 } else { 2 }]);
            let other = match kind {
                "call" => Some(r.int(i + 1, (count - 1).min(i + 3))),
                "load" => Some(r.below(constants.len())),
                _ => None,
            };
            Function {
                kind,
                other,
                value: r.choice(&[1, 2]),
                align: r.choice(&[4, 4, 5]),
                meta: r.choice(&[None, None, Some(0), Some(1)]),
                object: r.below(3),
            }
        })
        .collect();
    // Calls point forward. Each function adds a constant to its input.
    let mut added = vec![0; count];
    for (i, f) in functions.iter().enumerate().rev() {
        added[i] = match f.kind {
            "leaf" => f.value,
            "load" => constants[f.other.unwrap()],
            "call" => f.value + added[f.other.unwrap()],
            _ => unreachable!(),
        };
    }
    let mut sources = [String::new(), String::new(), String::new()];
    for (i, f) in functions.iter().enumerate() {
        let s = &mut sources[f.object];
        s.push_str(&format!(
            ".section .text,\"xr\",discard,f_{i}\n.p2align {}\n.globl f_{i}\nf_{i}:\n{}",
            f.align,
            f.body(c.arch == X64)
        ));
        if let Some(meta) = f.meta {
            s.push_str(&format!(".section .rdata,\"dr\",associative,f_{i}\n.byte {meta}\n"));
        }
    }
    for (i, value) in constants.iter().enumerate() {
        sources[i % 3].push_str(&format!(
            ".section .rdata,\"dr\",discard,c_{i}\n.p2align 2\n.globl c_{i}\nc_{i}:\n.long {value}\n"
        ));
    }
    let mut inputs = vec!["entry.obj".to_owned()];
    for (i, s) in sources.iter_mut().enumerate() {
        if !s.is_empty() {
            s.push_str(".addrsig\n");
            inputs.push(c.asm(&format!("part-{i}"), s)?);
        }
    }
    let k = r.int(0, 4);
    let mut taken = r.sample(&(0..count).collect::<Vec<_>>(), k);
    taken.sort_unstable();
    let mut entry = ENTRY.to_owned();
    for i in 0..count {
        entry.push_str(&format!("int f_{i}(int);\n"));
    }
    let mut table = taken.iter().map(|i| format!("f_{i}")).collect::<Vec<_>>().join(", ");
    if table.is_empty() {
        table.push('0');
    }
    entry.push_str(&format!(
        "int (*volatile table[])(int) = {{ {table} }};\nvoid mainCRTStartup(void) {{\n  unsigned sum=0;\n"
    ));
    let mut expected = 0u32;
    for (i, v) in added.iter().enumerate() {
        entry.push_str(&format!("  sum = sum * 31 + f_{i}({});\n", i + 1));
        expected = expected.wrapping_mul(31).wrapping_add(i as u32 + 1 + v);
    }
    for (slot, &i) in taken.iter().enumerate() {
        entry.push_str(&format!("  sum = sum * 31 + table[{slot}]({});\n", slot + 7));
        expected = expected.wrapping_mul(31).wrapping_add(slot as u32 + 7 + added[i]);
    }
    entry.push_str("  ExitProcess(sum);\n}\n");
    c.compile("entry", "c", &entry, &["-O1", "-faddrsig", "-fno-stack-protector", "-mno-stack-arg-probe"])?;
    inputs.push(c.kernel(&["ExitProcess"])?);
    c.manifest(serde_json::json!({"arch":c.arch,"safe":safe,"constants":constants,"functions":functions,"taken":taken,"expected":expected,"inputs":inputs}))?;
    Ok((inputs, expected))
}

fn partition(c: &Case<'_>, path: &str) -> Result<BTreeSet<BTreeSet<String>>> {
    let mut groups = BTreeMap::new();
    for (sym, addr) in c.symbols(path, r"[fc]_[0-9]+")? {
        groups.entry(addr).or_insert_with(BTreeSet::new).insert(sym);
    }
    Ok(groups.into_values().collect())
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let safe = r.chance(0.4);
    out.mode = if safe { "safeicf" } else { "icf" };
    let (inputs, expected) = generate(c, r, safe)?;
    let mut reference = BTreeSet::new();
    for (candidate, label) in [(false, "lld"), (true, "bald")] {
        out.candidate = candidate;
        for (mode, fold) in [("plain", "noicf"), ("icf", out.mode)] {
            let image = format!("{label}-{mode}.exe");
            let mut args = vec!["/opt:ref".into(), format!("/opt:{fold}")];
            args.extend_from_slice(&inputs);
            c.image(candidate, &image, &args)?;
            let (code, _) = c.execute(&image)?;
            ensure!(code == expected, "{image} exited {code}, model {expected}");
        }
        let groups = partition(c, &format!("{label}-icf.exe"))?;
        if candidate {
            ensure!(
                groups == reference,
                "only lld-link folds {:?}, only bald folds {:?}",
                &reference - &groups,
                &groups - &reference
            );
        } else {
            out.measured = usize::from(groups.iter().any(|g| g.len() > 1));
            reference = groups;
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    pe_shared::launch("icf-semantic-pe", exercise)
}
