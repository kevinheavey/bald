#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_base::elf_core::{TestDir, output_ok, run};
use bald_test_support_base::elf_tools::{read_at_va, sym_addr};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::bald_ld;
use bald_test_support_lld::{Flavor, reference_lld};

#[test]
fn unique_callees_survive_large_icf_pruning_and_callers_keep_exact_identity() {
    let mut t = TestDir::new();
    let mut source = String::from(
        r#"
.section .text.start,"ax",@progbits
.globl _start
_start:
 call f
 cmp $42,%eax
 jne .Lfail
 call g
 cmp $43,%eax
 jne .Lfail
 call h
 cmp $42,%eax
 jne .Lfail
 call shifted
 cmp $42,%eax
 jne .Lfail
 call plus
 cmp $43,%eax
 jne .Lfail
 call minus
 cmp $41,%eax
 jne .Lfail
 call plus_twin
 cmp $43,%eax
 jne .Lfail
 xor %edi,%edi
 jmp .Lexit
.Lfail: mov $1,%edi
.Lexit: mov $60,%eax
 syscall
"#,
    );
    // All four callers have the same length, relocation count and
    // sampled sites. Only the last call distinguishes g from f. Move
    // the second call in shifted without moving any sampled site.
    let caller = |name: &str, prefix: &str, target: &str, shifted: bool| {
        let second = if shifted { format!("nop\ncall {prefix}") } else { format!("call {prefix}\nnop") };
        format!(
            ".section .text.{name},\"ax\",@progbits\n.globl {name}\n{name}:\ncall {prefix}\n{second}\n.rept 29\ncall {prefix}\n.endr\ncall {target}\nret\n"
        )
    };
    source.push_str(&caller("f", "plus", "q1", false));
    source.push_str(&caller("g", "plus", "q2", false));
    source.push_str(&caller("shifted", "plus", "q1", true));
    for (name, value) in [("q1", 42), ("q2", 43)] {
        source.push_str(&format!(
            ".section .text.{name},\"ax\",@progbits\n.globl {name}\n{name}: mov ${value},%eax\nret\n.fill 58,1,0x90\n"
        ));
    }
    // Equal ends alone cannot distinguish the decrement from the increments.
    for (name, instruction) in [("plus", "inc"), ("minus", "dec"), ("plus_twin", "inc")] {
        source.push_str(&format!(".section .text.{name},\"ax\",@progbits\n.globl {name}\n{name}: mov $42,%eax\n.fill 27,1,0x90\n{instruction} %eax\n.fill 31,1,0x90\nret\n"));
    }
    // Exercise the real admission threshold. Give the initial sample
    // several long relocation patterns distinct from the callers above.
    for i in 0..65_536 {
        source.push_str(&format!(".section .text.unique{i},\"ax\",@progbits\n.byte 0xc3\n.long {i}\n"));
        if i < 2048 {
            source.push_str(&format!(".fill {},1,0x90\n.rept 32\ncall q1\n.endr\n", i / 16));
        } else {
            source.push_str(".fill 59,1,0x90\n");
        }
    }
    // Keep the equivalent copy in a different batch from f. The
    // symbols in its first 31 calls only agree once their targets fold.
    source.push_str(&caller("h", "plus_twin", "q1", false));
    source.push_str(".data\n.globl probes\nprobes: .quad f,g,h,q1,q2,plus,minus,plus_twin,shifted\n.section .note.GNU-stack,\"\",@progbits\n");
    let object = t.add_source("large.s", &source);
    for (name, mut command, folding) in
        [("plain", bald_ld(), false), ("folded", bald_ld(), true), ("reference", reference_lld(Flavor::LdLld), true)]
    {
        let image = t.path(name);
        command
            .args(["--threads=4", "--build-id=none", "-e", "_start"])
            .arg(if folding { "--icf=all" } else { "--icf=none" })
            .input_output(&object, &image)
            .env("BALD_CACHE", "0");
        if name != "reference" {
            command.arg("--no-fork");
        }
        output_ok(&mut command, "link large ICF prefilter regression");
        assert_eq!(run(&image).status.code(), Some(0), "{name}");
        let pointers = read_at_va(&image, sym_addr(&image, "probes"), 72);
        let pointers: Vec<_> = pointers.as_chunks::<8>().0.iter().map(|bytes| u64::from_le_bytes(*bytes)).collect();
        assert_ne!(pointers[0], pointers[1], "distinct unique callees: {name}");
        assert_ne!(pointers[0], pointers[8], "unsampled site: {name}");
        assert_ne!(pointers[3], pointers[4], "unique functions: {name}");
        assert_ne!(pointers[5], pointers[6], "sample collision: {name}");
        assert_eq!(pointers[5] == pointers[7], folding, "sampled twins: {name}");
        assert_eq!(pointers[0] == pointers[2], folding, "equivalent callers: {name}");
    }
}
