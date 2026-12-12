use super::*;
use bald_test_support_incremental::crel::append_crel;

fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}
fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}
#[test]
fn compact_relocations_match_rela_bytes_and_runtime() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let entry = t.compile(
        "entry.s",
        ".text\n.globl _start\n_start: movabs $wide,%rcx\nmov (%rcx),%rdx\n\
         lea _start(%rip),%rax\nmovabs $0x100000000,%rsi\nadd %rsi,%rax\n\
         cmp %rax,%rdx\njne fail\ncall answer\nmov %eax,%edi\njmp done\n\
         fail: mov $99,%edi\ndone: mov $60,%eax\nsyscall\n\
         .data\n.globl wide\nwide: .quad _start+0x100000000\n",
        &["-g"],
    );
    let data = t.compile(
        "answer.c",
        "static int data[] = {3, 19}; int *pointer = data + 1; int answer(void) { return *pointer; }",
        &["-g", "-fno-pic", "-ffunction-sections", "-fdata-sections"],
    );
    let baseline = t.link_ok(&["--gc-sections", "--no-fork"]);
    let expected = std::fs::read(baseline).unwrap();
    append_crel(&entry);
    append_crel(&data);
    let output = t.link_ok(&["--gc-sections", "--no-fork"]);
    assert_eq!(run(&output).status.code(), Some(19));
    assert_eq!(std::fs::read(&output).unwrap(), expected);
    // The relocation-preserving path must emit regular RELA for downstream tools.
    let partial = t.link_ok(&["-r", "--no-fork"]);
    let exe = t.path("final");
    bald_ld().args(["--no-fork", "-o"]).arg(&exe).arg(partial).checked_output();
    assert_eq!(run(&exe).status.code(), Some(19));
}

#[test]
fn deferred_debug_crel_is_not_an_empty_relocation_table() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let input = t.add_source(
        "deferred.s",
        ".text\n.globl _start\n_start: mov $42,%edi\nmov $60,%eax\nsyscall\n\
         .section .debug_refs,\"\",@progbits\n.quad _start\n",
    );
    append_crel(&input);
    let valid = t.link_ok(&["--no-fork"]);
    assert_eq!(run(&valid).status.code(), Some(42));

    let mut bytes = std::fs::read(&input).unwrap();
    let shoff = u64_at(&bytes, 40) as usize;
    let shnum = u16::from_le_bytes(bytes[60..62].try_into().unwrap()) as usize;
    let header = (0..shnum)
        .map(|index| shoff + index * 64)
        .find(|&header| u32_at(&bytes, header + 4) == bald_elf_types::SHT_CREL)
        .unwrap();
    let begin = u64_at(&bytes, header + 24) as usize;
    let len = u64_at(&bytes, header + 32) as usize;
    let mut encoded = bytes[begin..begin + len].to_vec();
    encoded.push(0); // Valid record count; complete decoding must reject this tail.
    let offset = bytes.len() as u64;
    bytes.extend_from_slice(&encoded);
    bytes[header + 24..header + 32].copy_from_slice(&offset.to_le_bytes());
    bytes[header + 32..header + 40].copy_from_slice(&(encoded.len() as u64).to_le_bytes());
    std::fs::write(&input, bytes).unwrap();
    let lld = bald_as(t.dir.path(), "ld.lld");
    for program in [bald_bfd_executable(), lld] {
        for threads in ["--threads=1", "--threads=4"] {
            let result = Command::new(&program)
                .env("BALD_CACHE", "0")
                .args(["--no-fork", threads, "-o"])
                .arg(t.path("invalid"))
                .arg(&input)
                .output()
                .unwrap();
            assert!(!result.status.success());
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(error.contains("invalid CREL relocation table"), "{error}");
            assert!(error.contains("trailing bytes"), "{error}");
        }
    }
}
