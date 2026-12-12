use super::model::{Plan, Symbol};
use anyhow::Result;
use bald_test_support_fuzz::{Case, checked};

fn function(name: &str, body: &str) -> String {
    format!(
        ".text\n.p2align 4\n.globl {name}\n.type {name}, @function\n{name}:\n{body}\n  ret\n.size {name}, .-{name}\n"
    )
}
fn definition(s: &Symbol, value: usize) -> String {
    let name = &s.name;
    if s.kind == "func" {
        function(name, &format!("  mov ${value}, %eax"))
    } else {
        format!(
            ".data\n.p2align 2\n.globl {name}\n.type {name}, @object\n{name}:\n  .long {value}\n.size {name}, .-{name}\n"
        )
    }
}

fn library_asm(symbols: &[Symbol]) -> String {
    let mut source = String::new();
    for s in symbols {
        source += &definition(s, s.dso_value);
        if s.visibility != "default" {
            source += &format!(".{} {}\n", s.visibility, s.name);
        }
    }
    // The probes use the library's own PLT or GOT, so they observe whether
    // the library's reference was interposed or bound locally.
    for s in symbols {
        let body = if s.kind == "func" {
            format!("  sub $8, %rsp\n  call {}@PLT\n  add $8, %rsp", s.name)
        } else {
            format!("  mov {}@GOTPCREL(%rip), %rax\n  mov (%rax), %eax", s.name)
        };
        source += &function(&s.probe(), &body);
    }
    for s in symbols.iter().filter(|s| s.address_taken) {
        source += &function(&s.address_probe(), &format!("  mov {}@GOTPCREL(%rip), %rax", s.name));
    }
    source
}

fn program_asm(symbols: &[Symbol], pie: bool) -> String {
    let mut src = String::new();
    for s in symbols.iter().filter(|s| s.role == "define") {
        src += &definition(s, s.exe_value);
    }
    src += ".text\n.p2align 4\n.globl _start\n.type _start, @function\n_start:\n  xor %ebx, %ebx\n";
    let accumulate = |s: &Symbol| format!("  imul ${}, %eax\n  add %eax, %ebx\n", s.weight());
    let data = symbols.iter().filter(|s| s.role == "reference" && s.kind == "data");
    // Observe the loader's initialization of copy relocations before writes.
    for s in data.clone() {
        if pie {
            src += &format!("  mov {}@GOTPCREL(%rip), %rax\n  mov (%rax), %eax\n", s.name);
        } else {
            src += &format!("  mov {}(%rip), %eax\n", s.name);
        }
        src += &accumulate(s);
    }
    for s in data {
        if pie {
            src += &format!("  mov {}@GOTPCREL(%rip), %rax\n  movl ${}, (%rax)\n", s.name, s.exe_written);
        } else {
            src += &format!("  movl ${}, {}(%rip)\n", s.exe_written, s.name);
        }
    }
    for s in symbols.iter().filter(|s| s.role == "reference" && s.kind == "func") {
        src += &format!("  call {}@PLT\n", s.name);
        src += &accumulate(s);
    }
    for s in symbols {
        src += &format!("  call {}@PLT\n", s.probe());
        src += &accumulate(s);
    }
    for s in symbols.iter().filter(|s| s.address_taken) {
        // An absolute reference forces the canonical PLT in non-PIEs.
        if pie {
            src += &format!("  mov {}@GOTPCREL(%rip), %r12\n", s.name);
        } else {
            src += &format!("  mov ${}, %r12d\n", s.name);
        }
        src += &format!(
            "  call {}@PLT\n  cmp %r12, %rax\n  jne 1f\n  add ${}, %ebx\n1:\n",
            s.address_probe(),
            s.weight() * 7
        );
    }
    src += "  mov %ebx, %edi\n  and $255, %edi\n  mov $60, %eax\n  syscall\n.size _start, .-_start\n";
    src
}

fn c_definition(s: &Symbol, value: usize) -> String {
    let name = &s.name;
    if s.kind == "func" {
        format!("int {name}(void) {{ return {value}; }}\n")
    } else {
        format!("int {name} = {value};\n")
    }
}

fn library_c(symbols: &[Symbol]) -> String {
    let mut src = String::new();
    for s in symbols {
        if s.visibility != "default" {
            src += &format!("__attribute__((visibility(\"{}\"))) ", s.visibility);
        }
        src += &c_definition(s, s.dso_value);
    }
    for s in symbols {
        let suffix = if s.kind == "func" { "()" } else { "" };
        src += &format!("int {}(void) {{ return {}{suffix}; }}\n", s.probe(), s.name);
    }
    for s in symbols.iter().filter(|s| s.address_taken) {
        src += &format!("void *{}(void) {{ return (void *)&{}; }}\n", s.address_probe(), s.name);
    }
    src
}

fn exit_helper(arch: &str) -> &'static str {
    match arch {
        "x86_64" => {
            r##"
static __inline__ void exit_now(int code) {
  __asm__ __volatile__("syscall" :: "a"(60), "D"(code) : "memory");
  __builtin_unreachable();
}
"##
        }
        "aarch64" => {
            r##"
static __inline__ void exit_now(int code) {
  register long x8 __asm__("x8") = 93;
  register long x0 __asm__("x0") = code;
  __asm__ __volatile__("svc #0" :: "r"(x8), "r"(x0) : "memory");
  __builtin_unreachable();
}
"##
        }
        "riscv64" => {
            r##"
static __inline__ void exit_now(int code) {
  register long a7 __asm__("a7") = 93;
  register long a0 __asm__("a0") = code;
  __asm__ __volatile__("ecall" :: "r"(a7), "r"(a0) : "memory");
  __builtin_unreachable();
}
"##
        }
        "loongarch64" => {
            r##"
static __inline__ void exit_now(int code) {
  register long a7 __asm__("$a7") = 93;
  register long a0 __asm__("$a0") = code;
  __asm__ __volatile__("syscall 0" :: "r"(a7), "r"(a0) : "memory");
  __builtin_unreachable();
}
"##
        }
        "ppc64le" => {
            r##"
static __inline__ void exit_now(int code) {
  register long r0 __asm__("r0") = 1;
  register long r3 __asm__("r3") = code;
  __asm__ __volatile__("sc" :: "r"(r0), "r"(r3) : "memory");
  __builtin_unreachable();
}
"##
        }
        _ => unreachable!(),
    }
}

fn program_c(symbols: &[Symbol], arch: &str) -> String {
    let mut src = String::new();
    for s in symbols {
        if s.role == "define" {
            src += &c_definition(s, s.exe_value);
        }
        if s.role == "reference" {
            let suffix = if s.kind == "func" { "(void)" } else { "" };
            src += &format!("extern int {}{suffix};\n", s.name);
        }
    }
    for s in symbols {
        src += &format!("extern int {}(void);\n", s.probe());
        if s.address_taken {
            src += &format!("extern void *{}(void);\n", s.address_probe());
        }
    }
    src += exit_helper(arch);
    src += "\nvoid _start(void) {\n  int total = 0;\n";
    let data = symbols.iter().filter(|s| s.role == "reference" && s.kind == "data");
    for s in data.clone() {
        src += &format!("  total += {} * {};\n", s.weight(), s.name);
    }
    for s in data {
        src += &format!("  {} = {};\n", s.name, s.exe_written);
    }
    for s in symbols.iter().filter(|s| s.role == "reference" && s.kind == "func") {
        src += &format!("  total += {} * {}();\n", s.weight(), s.name);
    }
    for s in symbols {
        src += &format!("  total += {} * {}();\n", s.weight(), s.probe());
    }
    for s in symbols.iter().filter(|s| s.address_taken) {
        src += &format!("  if ((void *)&{} == {}()) total += {};\n", s.name, s.address_probe(), s.weight() * 7);
    }
    src += "  exit_now(total & 255);\n}\n";
    src
}

pub fn build(c: &Case, p: &Plan) -> Result<()> {
    if !p.lto && p.arch == "x86_64" {
        c.assemble("provider", &library_asm(&p.symbols))?;
        return c.assemble("main", &program_asm(&p.symbols, p.pie));
    }
    for (stem, src, flag) in [
        ("provider", library_c(&p.symbols), "-fpic"),
        ("main", program_c(&p.symbols, p.arch), if p.pie { "-fpie" } else { "-fno-pie" }),
    ] {
        c.write(format!("{stem}.c"), src)?;
        let mut cc = c.cmd(c.target.cc());
        cc.args(["-O2", "-ffreestanding"]);
        if p.lto {
            cc.args(["-flto", "-fno-fat-lto-objects"]);
        }
        checked(cc.args([flag, "-c", "-o", &format!("{stem}.o"), &format!("{stem}.c")]), 10, false)?;
    }
    Ok(())
}
