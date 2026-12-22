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

/// CREL without explicit addends carries the same fields as REL. In
/// particular omitting -4 on the PC-relative load reads the next word.
#[test]
fn implicit_crel_reads_the_target_before_applying_the_relocation() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let object = t.add_source(
        "implicit.s",
        ".text\n.globl _start,answer\n_start: mov answer(%rip),%edi\nmov $60,%eax\nsyscall\n\
         .data\nanswer: .long 42,17\n.section .debug_refs,\"\",@progbits\n.quad answer+5\n",
    );
    let baseline = std::fs::read(t.link_ok(&["--no-fork"])).unwrap();
    let mut b = std::fs::read(&object).unwrap();
    let sh = u64_at(&b, 40) as usize;
    let mut count = 0;
    let mut pc = None;
    let mut debug = None;
    for i in 1..u16::from_le_bytes(b[60..62].try_into().unwrap()) as usize {
        let header = sh + 64 * i;
        if u32_at(&b, header + 4) != bald_elf_types::SHT_RELA {
            continue;
        }
        assert_eq!(u64_at(&b, header + 32), 24);
        let table = u64_at(&b, header + 24) as usize;
        let target = sh + 64 * u32_at(&b, header + 44) as usize;
        let offset = u64_at(&b, table) as usize;
        let field = u64_at(&b, target + 24) as usize + offset;
        let symbol = u32_at(&b, table + 12);
        assert!((1..64).contains(&symbol));
        let kind = u32_at(&b, table + 8);
        let width = match (offset, kind) {
            (2, 2) => {
                pc = Some(table);
                4
            }
            (0, 1) => {
                debug = Some(target);
                8
            }
            other => panic!("unexpected relocation {other:?}"),
        };
        b.copy_within(table + 16..table + 16 + width, field);
        // Count 1, shift 1, no addends. Symbol and type both change.
        b[table..table + 4].copy_from_slice(&[9, 3 | ((offset as u8 / 2) << 2), symbol as u8, kind as u8]);
        b[header + 4..header + 8].copy_from_slice(&bald_elf_types::SHT_CREL.to_le_bytes());
        b[header + 32..header + 40].copy_from_slice(&4u64.to_le_bytes());
        for pos in [48, 56] {
            b[header + pos..header + pos + 8].copy_from_slice(&1u64.to_le_bytes());
        }
        count += 1;
    }
    assert_eq!(count, 2);
    std::fs::write(&object, &b).unwrap();
    let exe = t.link_ok(&["--no-fork"]);
    assert_eq!(run(&exe).status.code(), Some(42));
    assert_eq!(std::fs::read(exe).unwrap(), baseline);
    let partial = t.link_ok(&["-r", "--no-fork"]);
    let final_exe = t.path("final");
    bald_ld().args(["--no-fork", "-o"]).arg(&final_exe).arg(partial).checked_output();
    assert_eq!(run(&final_exe).status.code(), Some(42));
    // The addend of a compressed section is in its expanded bytes.
    let mut compressed = b.clone();
    let header = debug.unwrap();
    let start = u64_at(&b, header + 24) as usize;
    let words = &b[start..start + 8];
    let (low, high) = words.iter().fold((1u32, 0u32), |(low, high), &byte| {
        let low = (low + u32::from(byte)) % 65521;
        (low, (high + low) % 65521)
    });
    compressed.resize(b.len().next_multiple_of(8), 0);
    let at = compressed.len() as u64;
    for field in [1, 8, 1u64] {
        compressed.extend(field.to_le_bytes()); // ELFCOMPRESS_ZLIB, size, alignment
    }
    compressed.extend([0x78, 1, 1, 8, 0, 0xf7, 0xff]); // one stored block
    compressed.extend(words);
    compressed.extend((high << 16 | low).to_be_bytes());
    let size = compressed.len() as u64 - at;
    for (field, value) in [(8, bald_elf_types::SHF_COMPRESSED), (24, at), (32, size)] {
        compressed[header + field..header + field + 8].copy_from_slice(&value.to_le_bytes());
    }
    std::fs::write(&object, &compressed).unwrap();
    assert_eq!(std::fs::read(t.link_ok(&["--no-fork"])).unwrap(), baseline);
    b[pc.unwrap() + 1] = 0x7f;
    std::fs::write(object, b).unwrap();
    let (_, bad) = t.link(&["--no-fork"]);
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("REL field outside target section"));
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

/// A C++ program a newer clang assembles with CREL (`--crel`): exceptions,
/// virtual dispatch, a template COMDAT and a static initializer, linked by
/// Bald in both personalities as a PIE and through `-r`. GNU ld 2.44 cannot
/// read CREL, so the newer LLVM's LLD and the program's output are the
/// reference. From Wild's `cpp-integration/clang-crel`.
#[test]
fn clang_crel_cpp_program_links_and_runs() {
    let Some(llvm) = bald_test_support_lto::newer::NewerLlvm::find() else { return };
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let source = t.path("crel.cc");
    std::fs::write(
        &source,
        r#"#include <cstdio>
#include <stdexcept>
#include <string>
#include <vector>
struct Shape { virtual ~Shape() = default; virtual int area() const = 0; };
struct Square : Shape { int side; explicit Square(int s) : side(s) {} int area() const override { return side * side; } };
template <typename T> T twice(T value) { return value + value; }
static std::vector<std::string> lines{"start"};
int check(int value) {
  if (value < 0) throw std::runtime_error("negative " + std::to_string(value));
  return twice(value);
}
int main() {
  Square square(3);
  const Shape &shape = square;
  int caught = 0;
  try { check(-2); } catch (const std::runtime_error &error) { caught = error.what()[0] == 'n'; }
  std::printf("%s %d %d %d\n", lines[0].c_str(), shape.area(), check(4), caught);
}
"#,
    )
    .unwrap();
    let clang = llvm.tool("clang++");
    let object = t.path("crel.o");
    Command::new(&clang)
        .args(["-O1", "-fPIE", "-Wa,--crel,--allow-experimental-crel", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .checked_output();
    assert!(readelf_stdout(&["-SW"], &object).contains(".crel.text"), "no CREL sections");
    let mut linkers = vec![("ld.bfd", bald_as(t.dir.path(), "ld.bfd")), ("ld.lld", bald_as(t.dir.path(), "ld.lld"))];
    if llvm.tool("ld.lld").exists() {
        linkers.push(("LLD", llvm.tool("ld.lld")));
    }
    for (name, linker) in &linkers {
        let ld_path = format!("--ld-path={}", linker.display());
        let exe = t.path(&format!("crel-{name}"));
        Command::new(&clang).arg("-pie").arg(&ld_path).arg(&object).arg("-o").arg(&exe).checked_output();
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "start 9 8 1\n", "{name}");
        if *name != "LLD" {
            let partial = t.path(&format!("partial-{name}.o"));
            Command::new(linker).arg("-r").arg(&object).arg("-o").arg(&partial).checked_output();
            let exe = t.path(&format!("crel-r-{name}"));
            Command::new(&clang).arg("-pie").arg(&ld_path).arg(&partial).arg("-o").arg(&exe).checked_output();
            assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "start 9 8 1\n", "{name} -r");
        }
    }
}
