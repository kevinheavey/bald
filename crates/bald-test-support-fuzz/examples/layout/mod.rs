//! Both script variants use the same ordered groups of aligned arrays. The
//! absolute script also models each group's start address and supplies _start.
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, FREESTANDING, RUNTIME_C, Rng, checked, finding, run, semantic};
use serde::Serialize;
use serde_json::json;
use std::fmt::Write as _;

#[derive(Serialize)]
struct Chunk {
    index: usize,
    name: String,
    section: String,
    align: usize,
    values: Vec<usize>,
}
#[derive(Serialize)]
struct Group {
    name: String,
    start: String,
    end: String,
    align: usize,
    sections: Vec<String>,
    span: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    dot: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    addr: Option<usize>,
}
fn generate(c: &Case, r: &mut Rng, absolute: bool) -> Result<()> {
    let mut chunks = Vec::new();
    let mut source = String::new();
    for index in 0..r.int(3, 7) {
        let length = r.int(1, 4);
        let align = r.choice(&[4, 4, 8, 16, 32]);
        let values: Vec<_> = (0..length).map(|_| r.int(1, 999)).collect();
        let name = format!("chunk_{index}");
        let section = format!(".fuzz{index}");
        let used = if absolute { ", used" } else { "" };
        writeln!(
            source,
            "__attribute__((section(\"{section}\"), aligned({align}){used})) int {name}[{length}] = {{ {} }};",
            values.iter().map(usize::to_string).collect::<Vec<_>>().join(", ")
        )?;
        chunks.push(Chunk { index, name, section, align, values });
    }
    c.write("chunks.c", source)?;
    let victim = (chunks.len() > 3 && r.chance(0.35)).then(|| r.pick(&chunks));
    let mut live: Vec<_> = chunks.iter().filter(|x| victim.is_none_or(|v| x.index != v.index)).collect();
    let mut checker = if absolute { format!("{RUNTIME_C}\n") } else { String::from("#include <stdint.h>\n") };
    let mut tests = String::new();
    for chunk in &live {
        writeln!(checker, "extern int {}[{}];", chunk.name, chunk.values.len())?;
        for (i, n) in chunk.values.iter().enumerate() {
            writeln!(tests, "  if ({}[{i}] != {n}) bad |= 1;", chunk.name)?;
        }
    }
    let count = r.int(1, 3.min(live.len()));
    r.shuffle(&mut live);
    let mut script = if absolute {
        String::from("ENTRY(_start)\nSECTIONS\n{\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text .text.*) }\n")
    } else {
        String::from("SECTIONS\n{\n")
    };
    let mut groups = Vec::new();
    let mut dot = 0x402000usize;
    for i in 0..count {
        let members: Vec<_> = live.iter().skip(i).step_by(count).collect();
        let strictest = members.iter().map(|m| m.align).max().unwrap();
        let choices: &[usize] = if absolute { &[1, 1, 16, 32, 4096] } else { &[1, 1, 16, 32] };
        let align = r.choice(choices).max(strictest);
        let span = members.iter().fold(0usize, |n, m| n.next_multiple_of(m.align) + 4 * m.values.len());
        let g = Group {
            name: format!(".fuzzout{i}"),
            start: format!("fuzz_start_{i}"),
            end: format!("fuzz_end_{i}"),
            align,
            sections: members.iter().map(|m| m.section.clone()).collect(),
            span,
            dot: absolute.then_some(dot),
            addr: absolute.then_some(dot.next_multiple_of(align)),
        };
        if let Some(addr) = g.addr {
            writeln!(script, "  . = {dot:#x};")?;
            dot = addr + span + r.choice(&[0x1000, 0x2000, 0x1040, 0x800]);
        }
        writeln!(script, "  {} ALIGN({align}) :\n  {{\n    {} = .;", g.name, g.start)?;
        for section in &g.sections {
            writeln!(script, "    *({section})")?;
        }
        writeln!(script, "    {} = .;\n  }}", g.end)?;
        writeln!(checker, "extern char {}[], {}[];", g.start, g.end)?;
        groups.push(g);
    }
    if absolute {
        script.push_str("  .rodata : { *(.rodata .rodata.*) }\n  .data : { *(.data .data.*) }\n  .got : { *(.got) }\n  .toc : { *(.toc) }\n  .bss : { *(.bss .bss.*) *(COMMON) }\n");
    }
    if let Some(chunk) = victim {
        writeln!(script, "  /DISCARD/ :\n  {{\n    *({})\n  }}", chunk.section)?;
    }
    script.push_str("}\n");
    if !absolute {
        script.push_str("INSERT AFTER .data;\n");
    }
    c.write("layout.ld", script)?;
    checker.push_str(if absolute { "u64 compute(void) {\n" } else { "int main(void) {\n" });
    checker.push_str("  int bad = 0;\n");
    checker.push_str(&tests);
    let diff = if absolute { "long" } else { "intptr_t" };
    let addr = if absolute { "u64" } else { "intptr_t" };
    for g in &groups {
        writeln!(checker, "  if (({diff})({} - {}) != {}) bad |= 2;", g.end, g.start, g.span)?;
    }
    for pair in groups.windows(2) {
        writeln!(checker, "  if (!(({addr}){} < ({addr}){})) bad |= 4;", pair[0].start, pair[1].start)?;
    }
    for g in &groups {
        if let Some(address) = g.addr {
            writeln!(checker, "  if ((u64){} != {address}UL) bad |= 8;", g.start)?;
        }
    }
    checker.push_str("  return bad;\n}\n");
    c.write("main.c", checker)?;
    let mut coverage = json!({"discarded":victim.is_some(),"multi_group":groups.len()>1});
    if absolute {
        coverage["page_align"] = json!(groups.iter().any(|g| g.align >= 4096));
        coverage["odd_address"] = json!(groups.iter().any(|g| g.dot.unwrap() % 4096 != 0));
    } else {
        coverage["output_align"] = json!(groups.iter().any(|g| g.align > 1));
        coverage["chunk_align"] = json!(chunks.iter().any(|m| m.align > 4));
    }
    let discarded: Vec<_> = victim.map(|v| &v.name).into_iter().collect();
    c.write(
        "manifest.json",
        serde_json::to_vec_pretty(&json!({"chunks":chunks,"groups":groups,"coverage":coverage,"discarded":discarded}))?,
    )
}
fn evaluate(c: &Case, absolute: bool, candidate: bool) -> Result<u64> {
    let name = if candidate { "bald.out" } else { "reference.out" };
    let mut cmd = c.cmd(c.target.cc());
    cmd.args(c.driver(candidate)?).args(["-O1", "-no-pie"]);
    if absolute {
        cmd.args(["-fno-pic", "-static"]).args(FREESTANDING);
    } else {
        cmd.arg("-fno-pie");
    }
    checked(cmd.args(c.target.cflags).args(["-o", name, "main.c", "chunks.c", "-Wl,-T,layout.ld"]), 30, candidate)?;
    let output = run(&mut c.program(name), 30).map_err(|e| if candidate { finding(format!("{e:#}")) } else { e })?;
    let status = output.status.code();
    let fault = if absolute {
        (status == Some(42)).then(|| <[u8; 8]>::try_from(output.stdout).ok().map(u64::from_le_bytes)).flatten()
    } else {
        status.map(|n| n as u64)
    };
    fault.ok_or_else(|| {
        if candidate {
            finding(format!("invalid {name} report ({})", output.status))
        } else {
            anyhow::anyhow!("invalid reference report ({})", output.status)
        }
    })
}
pub fn launch(absolute: bool) {
    let label = if absolute { "SECTIONS replace" } else { "SECTIONS" };
    semantic(label, &["gcc"], |c, r| {
        generate(c, r, absolute)?;
        let reference = evaluate(c, absolute, false)?;
        ensure!(c.mode != "gnu" || reference == 0, "GNU ld disagrees with layout model, fault bits {reference}");
        let actual = evaluate(c, absolute, true)?;
        if reference != actual {
            return Err(finding(format!(
                "layout fault bits: Bald {actual}, reference {reference} (1 contents, 2 span, 4 order, 8 address)"
            )));
        }
        Ok(())
    });
}
