use super::{Definition, Member, Plan};
use crate::partial_link::compile_entry;
use anyhow::Result;
use bald_test_support_fuzz::{Case, RUNTIME_C, Target, checked};

const STACK: &str = ".section .note.GNU-stack,\"\",@progbits\n";

impl Definition {
    fn source(&self, target: Target) -> String {
        let name = &self.name;
        let size = self.size;
        let align = self.align;
        if self.kind == "common" {
            return format!(".type {name}, @object\n.comm {name},{size},{align}\n");
        }
        let binding = if self.kind == "weak" { ".weak" } else { ".globl" };
        if self.ty == "func" {
            let body = target.asm_return(self.value);
            format!(
                r#"
.section .text.{name},"ax",@progbits
.p2align 4
{binding} {name}
.type {name}, @function
{name}:
{body}.size {name}, {size}
"#
            )
        } else {
            format!(
                r#"
.section .data.{name},"aw",@progbits
.balign {align}
{binding} {name}
.type {name}, @object
{name}:
  .quad {value}
  .zero {padding}
.size {name}, .-{name}
"#,
                value = self.value,
                padding = size - 8
            )
        }
    }
}

fn definitions(defs: &[Definition], target: Target) -> String {
    let mut source = String::new();
    for d in defs {
        source += &d.source(target);
    }
    source += STACK;
    source
}

impl Member {
    fn source(&self, target: Target) -> String {
        let i = self.index;
        let mut source = format!(".globl member_{i}_marker\n.set member_{i}_marker, {}\n", i + 1);
        source += &Definition::function(format!("trigger_{i}"), "strong", self.trigger_value).source(target);
        if !self.deps.is_empty() {
            source += &format!(".section .data.member_{i}_refs,\"aw\",@progbits\n.p2align 3\n");
            for dep in &self.deps {
                source += &format!("  .quad trigger_{dep}\n");
            }
        }
        source += &definitions(&self.defs, target);
        source
    }
}

impl Plan {
    fn entry(&self) -> String {
        let mut source = String::from(RUNTIME_C);
        // COMMON definitions can be byte-aligned.
        source += "\ntypedef u64 __attribute__((aligned(1))) unaligned_u64;\n";
        for i in 0..self.choice_count {
            source += &format!("unsigned int choice_{i}(void);\n");
        }
        for i in 0..self.data_count {
            source += &format!("extern unaligned_u64 data_{i};\n");
        }
        for i in &self.roots {
            source += &format!("unsigned int trigger_{i}(void);\n");
        }
        source += "u64 compute(void) {\n  u64 sum = 0;\n";
        for (i, w) in self.weights.choice.iter().enumerate() {
            source += &format!("  sum += (u64)choice_{i}() * {w}u;\n");
        }
        for (i, w) in self.weights.data.iter().enumerate() {
            source += &format!("  sum += data_{i} * {w}u;\n");
        }
        for (i, w) in self.roots.iter().zip(&self.weights.root) {
            source += &format!("  sum += (u64)trigger_{i}() * {w}u;\n");
        }
        source += "  return sum;\n}\n";
        // Restore the section before the compiler emits more code.
        source += r#"__asm__(".pushsection .data.weak_refs,\"aw\",@progbits\n.p2align 3\n"#;
        for i in &self.weak_only_triggers {
            source += &format!(".weak trigger_{i}\\n.quad trigger_{i}\\n");
        }
        source += ".popsection\\n\");\n";
        source
    }
    pub fn build(&self, c: &Case) -> Result<Vec<String>> {
        let mut inputs = vec!["entry.o".to_owned()];
        for (i, bundle) in self.eager.iter().enumerate() {
            c.assemble(&format!("eager-{i}"), &definitions(bundle, c.target))?;
            inputs.push(format!("eager-{i}.o"));
        }
        for m in &self.members {
            c.assemble(&format!("member-{}", m.index), &m.source(c.target))?;
        }
        compile_entry(c, &self.entry())?;
        checked(
            c.cmd(c.target.ar()).args(["rcs", "libcase.a"]).args(self.members.iter().map(|m| &m.object)),
            10,
            false,
        )?;
        inputs.push("libcase.a".into());
        Ok(inputs)
    }
}
