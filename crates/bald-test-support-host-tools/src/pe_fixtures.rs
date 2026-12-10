//! Shared assembly for growing PE TLS callback arrays.

pub fn tls_callback_entry(arch: &str) -> String {
    let (prefix, word, slot) = if arch == "i686" { ("_", ".long", 4) } else { ("", ".quad", 8) };
    let code = if arch == "aarch64" { "mov w0,#42" } else { "mov $42,%eax" };
    format!(
        ".text\n.globl {prefix}entry\n{prefix}entry:{code}\nret\n.data\nindex:.long 0\n{word} {prefix}entry\n\
         .section .tls$AAA,\"dw\"\nstart:\n.section .tls$ZZZ,\"dw\"\nend:\n\
         .section .CRT$XLA,\"bw\"\ncallbacks:.zero {slot}\n.section .CRT$XLZ,\"bw\"\n.zero {slot}\n\
         .section .rdata$tls,\"dr\"\n.p2align 3\n.globl {prefix}_tls_used\n\
         {prefix}_tls_used:{word} start,end,index,callbacks+{slot}\n.long 0,0\n"
    )
}

pub fn tls_callback_edit(arch: &str, fill: u8, count: usize) -> String {
    let (word, slot, callback_return) = if arch == "i686" { (".long", 4, "retl $12") } else { (".quad", 8, "ret") };
    let mut source = format!(".section .tls$M,\"dw\"\n.fill {},1,{fill}\n", count.max(1));
    if count > 0 {
        source += &format!(
            ".text\ncb:{callback_return}\n.section .CRT$XLC,\"dr\"\n.rept {count}\n{word} cb\n.endr\n.data\n{}",
            format!("{word} cb\n").repeat(count)
        );
    } else {
        source += &format!(".section .CRT$XLC,\"bw\"\n.zero {slot}\n");
    }
    source
}
