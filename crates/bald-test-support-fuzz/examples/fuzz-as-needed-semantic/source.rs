use super::graph::{Dso, Graph};
use anyhow::Result;
use bald_test_support_fuzz::Case;
use std::fmt::Write;

const ENTRY: &str = ".text
.p2align 4
.globl _start
.type _start, @function
_start:
  call regular_probe
  mov %eax, %edi
  and $255, %edi
  mov $60, %eax
  syscall";

fn definition(i: usize, value: usize, binding: &str) -> String {
    format!(
        ".p2align 4
.{binding} root_{i}
.type root_{i}, @function
root_{i}:
  mov ${value}, %eax
  ret
.size root_{i}, .-root_{i}"
    )
}
fn common(i: usize, value: usize) -> String {
    format!(
        ".data
.p2align 3
.globl common_{i}
.type common_{i}, @object
.size common_{i}, 8
common_{i}:
  .quad {value}"
    )
}
fn library(d: &Dso) -> Result<String> {
    let i = d.index;
    let mut s = String::new();
    let roots = std::iter::once((i, d.root_value)).chain(d.aliases.iter().map(|a| (a.target, a.value)));
    for (target, value) in roots {
        writeln!(s, ".section .text.root,\"ax\",@progbits\n{}", definition(target, value, "globl"))?;
    }
    writeln!(s, "{}", common(i, d.root_value))?;
    writeln!(
        s,
        ".section .text.probe,\"ax\",@progbits
.p2align 4
.globl probe_{i}
.type probe_{i}, @function
probe_{i}:
  push %r12
  mov ${}, %r12d",
        d.probe_value
    )?;
    for (k, e) in d.edges.iter().enumerate() {
        let t = e.target;
        if e.weak {
            writeln!(
                s,
                "  .weak root_{t}
  .type root_{t}, @function
  mov root_{t}@GOTPCREL(%rip), %rax
  test %rax, %rax
  je .Lskip_{i}_{k}
  call *%rax
  add %eax, %r12d
.Lskip_{i}_{k}:"
            )?;
        } else {
            writeln!(s, "  .type root_{t}, @function\n  call root_{t}@PLT\n  add %eax, %r12d")?;
        }
    }
    write!(s, "  mov %r12d, %eax\n  pop %r12\n  ret\n.size probe_{i}, .-probe_{i}")?;
    Ok(s)
}

fn regular(g: &Graph) -> Result<String> {
    let mut s = String::from(
        ".text
.p2align 4
.globl regular_probe
.type regular_probe, @function
regular_probe:
  push %rbx
  xor %ebx, %ebx\n",
    );
    for &i in &g.strong_roots {
        writeln!(s, "  call probe_{i}@PLT\n  imul ${}, %eax\n  add %eax, %ebx", i % 7 + 1)?;
    }
    if let Some(i) = g.definition_target {
        writeln!(s, "  call root_{i}@PLT\n  add %eax, %ebx")?;
    }
    for (slot, &i) in g.weak_roots.iter().enumerate() {
        writeln!(
            s,
            "  .weak root_{i}
  mov root_{i}@GOTPCREL(%rip), %rax
  test %rax, %rax
  je .Lweak_skip_{slot}
  call *%rax
  imul ${}, %eax
  add %eax, %ebx
.Lweak_skip_{slot}:",
            i % 5 + 3
        )?;
    }
    s.push_str("  mov %ebx, %eax\n  pop %rbx\n  ret\n.size regular_probe, .-regular_probe");
    Ok(s)
}

pub fn assemble(c: &Case, g: &Graph) -> Result<()> {
    let emit = |name: &str, code: &str| c.assemble(name, &format!("{code}\n.section .note.GNU-stack,\"\",@progbits\n"));
    emit("main", ENTRY)?;
    emit("regular", &regular(g)?)?;
    for (name, target) in [("naked-reference", g.naked_target), ("duplicate-naked-reference", g.duplicate_naked_target)]
    {
        emit(name, &format!(".globl root_{target}\n.type root_{target}, @object"))?;
    }
    emit("orphan-naked-reference", ".globl orphan_naked\n.type orphan_naked, @object")?;
    emit("orphan-observer", ".globl orphan_naked\n.type orphan_naked, @function")?;
    if let Some(i) = g.definition_target {
        let def = |weak| format!(".text\n{}", definition(i, g.dsos[i].root_value, if weak { "weak" } else { "globl" }));
        emit("definition", &def(g.definition_weak))?;
        if g.weak_definition_position.is_some() {
            emit("weak-definition", &def(true))?;
        }
    }
    emit("common", &format!(".comm common_{},8,8", g.common_target))?;
    if g.common_override_position.is_some() {
        emit("common-override", &common(g.common_target, g.dsos[g.common_target].root_value))?;
    }
    for d in &g.dsos {
        emit(&format!("dso_{}", d.index), &library(d)?)?;
    }
    Ok(())
}
