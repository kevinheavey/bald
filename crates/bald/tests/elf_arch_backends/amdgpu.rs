//! ROCm device links. Check addresses against the image's own layout so
//! the tests work without a GPU, an HSA loader or a particular LLD build.

use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, uncached, write_fixture};
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::Command;

fn have_amdgcn() -> bool {
    Command::new("llvm-mc")
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success() && String::from_utf8_lossy(&out.stdout).contains("amdgcn"))
}

fn assemble(dir: &Path, name: &str, body: &str) -> PathBuf {
    llvm_mc_file(dir, "amdgcn-amd-amdhsa", &["-mcpu=gfx900", "--amdhsa-code-object-version=4"], name, body)
}

fn linker(dir: &Path) -> Command {
    uncached(bald_as(dir, "ld.lld"))
}

fn kernel(image: &Image, name: &str) {
    let exported = image.symbol_records(true);
    let code = exported[name];
    let descriptor = exported[&format!("{name}.kd")];
    assert_eq!((code.kind, code.value % 256), (2, 0));
    assert_eq!((descriptor.kind, descriptor.value % 64, descriptor.size), (1, 0, 64));
    let entry = image.bytes_at(descriptor.value + 16, 8);
    assert_eq!(descriptor.value.wrapping_add(u64::from_le_bytes(entry.try_into().unwrap())), code.value);
    assert_eq!(image.section_name(code.shndx), ".text");
    assert_eq!(image.section_name(descriptor.shndx), ".rodata");
}

const KERNEL: &str = r#"
.text
.p2align 8
.protected example
.globl example
.type example,@function
example:
  s_endpgm
.size example, .-example
.rodata
.p2align 6
.amdhsa_kernel example
  .amdhsa_next_free_vgpr 1
  .amdhsa_next_free_sgpr 1
.end_amdhsa_kernel
"#;

#[test]
fn kernel_entry_and_target_id_survive_a_partial_link() {
    skip_unless!(have_amdgcn(), "skipping: needs llvm-mc with AMDGCN");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let input = assemble(dir, "kernel", KERNEL);
    let object = std::fs::read(&input).unwrap();
    let partial = dir.join("partial.o");
    linker(dir).args(["-r", "-m", "elf64_amdgpu", "-o"]).arg(&partial).arg(&input).checked_output();
    let records = Image::read(&partial).records(".rela.rodata");
    assert_eq!(records.len(), 1);
    assert_eq!((records[0].kind, records[0].offset, records[0].addend), (5, 16, 16));
    let out = dir.join("kernel.co");
    for path in [&input, &partial] {
        let header = std::fs::read(path).unwrap();
        assert_eq!(&header[7..9], &[64, 2]);
        assert_eq!(&header[48..52], &object[48..52]);
        linker(dir)
            .args(["--no-undefined", "-shared", "--gc-sections", "--build-id", "-o"])
            .arg(&out)
            .arg(path)
            .checked_output();
        let data = std::fs::read(&out).unwrap();
        assert_eq!(&data[4..9], &[2, 1, 1, 64, 2]);
        assert_eq!(&data[16..20], &[3, 0, 224, 0]);
        assert_eq!(&data[48..52], &object[48..52]);
        let image = Image::read(&out);
        kernel(&image, "example");
        assert!(image.has(".note.gnu.build-id"));
        assert!(!image.has(".rela.dyn"));
        assert!(!image.has(".plt"));
    }
}

#[test]
fn stripping_debug_information_keeps_the_loaders_kernel_symbols() {
    skip_unless!(have_amdgcn(), "skipping: needs llvm-mc with AMDGCN");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let input = assemble(dir, "kernel", KERNEL);
    let out = dir.join("kernel.co");
    for option in ["--strip-debug", "--strip-all"] {
        linker(dir).args(["-shared", option, "-o"]).arg(&out).arg(&input).checked_output();
        let image = Image::read(&out);
        kernel(&image, "example");
        // ROCr 10.1.0 reads .symtab by default. Its dynamic symbol
        // mode can also use images stripped of the ordinary table.
        if option == "--strip-debug" {
            assert_eq!(image.symbol_records(false)["example.kd"].value, image.symbol_records(true)["example.kd"].value);
        } else {
            assert!(!image.has(".symtab"));
        }
    }
}

#[test]
fn split_pc_and_got_fields_dynamic_words_and_debug_addresses() {
    skip_unless!(have_amdgcn(), "skipping: needs llvm-mc with AMDGCN");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let input = assemble(
        dir,
        "fields",
        r#"
.text
.p2align 8
.globl func
.protected func
.type func,@function
func:
  s_mov_b32 s0, data@rel32@lo+4
  s_mov_b32 s0, data@rel32@hi+12
  s_mov_b32 s0, external@GOTPCREL+4
  s_mov_b32 s0, external@gotpcrel32@lo+4
  s_mov_b32 s0, external@gotpcrel32@hi+12
  s_endpgm
.rodata
.p2align 3
data:
  .long func-.
  .long 0
  .quad func@rel64+8
.data
.p2align 3
  .quad external+42
  .quad data+8
.section debug,"",@progbits
  .long data+3
  .quad func+4
"#,
    );
    let out = dir.join("fields.co");
    for apply in [false, true] {
        let mut command = linker(dir);
        if apply {
            command.arg("--apply-dynamic-relocs");
        }
        command.arg("-shared").arg(&input).arg("-o").arg(&out).checked_output();
        let image = Image::read(&out);
        let text = image.expect(".text").addr;
        let ro = image.expect(".rodata").addr;
        let data = image.expect(".data").addr;
        let got = image.expect(".got").addr;
        let insns = image.words(".text");
        let pair = |i: usize| (u64::from(insns[i + 2]) << 32) | u64::from(insns[i]);
        assert_eq!(text.wrapping_add(pair(1)), ro);
        assert_eq!(insns[5], got.wrapping_sub(text + 16) as u32);
        assert_eq!((text + 24).wrapping_add(pair(7)), got);
        let delta = text.wrapping_sub(ro);
        assert_eq!(image.words(".rodata"), [delta as u32, 0, delta as u32, (delta >> 32) as u32]);
        assert_eq!(image.words("debug"), [(ro + 3) as u32, (text + 4) as u32, 0]);
        let mut records: Vec<_> = image.records(".rela.dyn").iter().map(|r| (r.offset, r.kind, r.addend)).collect();
        records.sort_unstable();
        let mut expected = [(got, 3, 0), (data, 3, 42), (data + 8, 13, ro + 8)];
        expected.sort_unstable();
        assert_eq!(records, expected);
        let words = if apply { [42, 0, (ro + 8) as u32, 0] } else { [0; 4] };
        assert_eq!(image.words(".data"), words);
    }
}

#[test]
fn branches_count_dwords_from_the_following_instruction_and_check_range() {
    skip_unless!(have_amdgcn(), "skipping: needs llvm-mc with AMDGCN");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let input = assemble(
        dir,
        "branches",
        r#"
.text
.globl _start
_start:
  s_branch end
  s_branch begin
.section .text.end,"ax"
end:
  s_endpgm
.section .text.begin,"ax"
begin:
  s_nop 0
"#,
    );
    let out = dir.join("branches");
    let link = |addr| {
        let script = write_fixture(
            dir.join("layout.ld"),
            format!(
                "SECTIONS {{
            .before 0x1000 : {{ *(.text.begin) }}
            .code 0x2000 : {{ *(.text) }}
            .after {addr} : {{ *(.text.end) }}
        }}"
            ),
        );
        linker(dir).arg("-T").arg(script).arg(&input).arg("-o").arg(&out).output().unwrap()
    };
    let result = link("0x3000");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert_eq!(Image::read(&out).words(".code"), [0xbf82_03ff, 0xbf82_fbfe]);
    let failure = link("0x31000");
    assert!(!failure.status.success());
    assert!(String::from_utf8_lossy(&failure.stderr).contains("R_AMDGPU_REL16"));
}

#[test]
fn rejects_incompatible_abi_and_gpu_without_dropping_feature_requirements() {
    skip_unless!(have_amdgcn(), "skipping: needs llvm-mc with AMDGCN");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let first = assemble(dir, "first", ".text\ns_endpgm\n");
    let second = dir.join("second.o");
    let out = dir.join("device.co");
    let link = |version, flags: u32| {
        let mut image = std::fs::read(&first).unwrap();
        image[8] = version;
        image[48..52].copy_from_slice(&flags.to_le_bytes());
        std::fs::write(&second, image).unwrap();
        linker(dir).arg("-shared").arg(&first).arg(&second).arg("-o").arg(&out).output().unwrap()
    };
    let result = link(2, 0x32c);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert_eq!(&std::fs::read(&out).unwrap()[48..52], &0x32c_u32.to_le_bytes());
    for (abi, flags, issue) in [(3, 0x12c, "ABI version"), (2, 0x12d, "mach"), (2, 0x2c, "xnack")] {
        let err = link(abi, flags);
        assert!(!err.status.success());
        assert!(String::from_utf8_lossy(&err.stderr).contains(issue));
    }
}

#[cfg(all(feature = "lto", target_os = "linux"))]
fn hip_bitcode(dir: &Path, code: &str, extra: &[&str]) -> Option<(PathBuf, PathBuf)> {
    use bald_test_support_dynamic::elf_dynamic::clang_llvmgold_path;
    if !Command::new("clang")
        .arg("--print-targets")
        .output()
        .is_ok_and(|out| out.status.success() && String::from_utf8_lossy(&out.stdout).contains("amdgcn"))
    {
        eprintln!("skipping: needs clang with AMDGCN");
        return None;
    }
    let Some(plugin) = clang_llvmgold_path() else {
        eprintln!("skipping: needs LLVMgold.so");
        return None;
    };
    // Let Clang supply the matching AMDGPU data layout. LLVM 23 refuses
    // a module without one even when the target triple is correct.
    let src = write_fixture(dir.join("write.hip"), code);
    let bc = dir.join("write.o");
    Command::new("clang")
        .args(["-x", "hip", "--cuda-device-only", "--offload-arch=gfx900", "-nogpuinc", "-nogpulib"])
        .args(["-O2", "-c", "-emit-llvm"])
        .args(extra)
        .arg(src)
        .arg("-o")
        .arg(&bc)
        .checked_output();
    Some((bc, plugin))
}

#[cfg(all(feature = "lto", target_os = "linux"))]
#[test]
fn hip_bitcode_becomes_a_kernel_with_hsa_metadata() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let code = r#"extern "C" __attribute__((global)) void write_value(int *p) { *p = 42; }"#;
    let Some((bc, plugin)) = hip_bitcode(dir, code, &[]) else { return };
    let out = dir.join("write.co");
    for driver in ["bald", "ld.lld"] {
        uncached(bald_as(dir, driver))
            .env("BALD_LLVM_PLUGIN", &plugin)
            .args(["--no-undefined", "-shared", "-plugin-opt=mcpu=gfx900", "-plugin-opt=O2", "--lto-CGO2"])
            .arg(&bc)
            .arg("-o")
            .arg(&out)
            .checked_output();
        let image = Image::read(&out);
        kernel(&image, "write_value");
        assert!(image.contents(image.expect(".note")).windows(6).any(|s| s == b"AMDGPU"));
        assert!(image.segments.iter().any(|s| s.kind == 4));
    }

    // rocSOLVER passes both switches through to LLVM. An unchanged link
    // can skip code generation but an edit to either setting must rerun it.
    for (calls, reuse) in [("false", false), ("false", true), ("true", false), ("true", true)] {
        let output = Command::new(bald_as(dir, "ld.lld"))
            .env("BALD_LLVM_PLUGIN", &plugin)
            .env("BALD_CACHE", dir.join("device.cache"))
            .args(["--stats", "--no-fork", "-shared", "-plugin-opt=mcpu=gfx900", "-plugin-opt=O2", "--lto-CGO2"])
            .args(["-mllvm", "-amdgpu-early-inline-all=true", "-mllvm"])
            .arg(format!("-amdgpu-function-calls={calls}"))
            .arg(&bc)
            .arg("-o")
            .arg(&out)
            .checked_output();
        let stats = String::from_utf8_lossy(&output.stderr);
        assert_eq!(stats.contains("null-link"), reuse, "{stats}");
        kernel(&Image::read(&out), "write_value");
    }
}

#[cfg(all(feature = "lto", target_os = "linux"))]
#[test]
fn hip_optimizer_warnings_obey_linker_policy_and_survive_cache_hits() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    // A runtime trip count prevents full unrolling. Defer the pass to the
    // LLVM worker so the diagnostic comes from the link, as in RCCL.
    let code = r#"extern "C" __attribute__((global)) void write_value(volatile int *p, unsigned n) {
#pragma clang loop unroll(full)
    for (unsigned i = 0; i < n; ++i) p[i] = i;
}"#;
    let Some((bc, plugin)) = hip_bitcode(dir, code, &["-Xclang", "-disable-llvm-passes"]) else { return };
    let out = dir.join("write.co");
    let link = |flags: &[&str]| {
        let output = Command::new(bald_as(dir, "ld.lld"))
            .env("BALD_LLVM_PLUGIN", &plugin)
            .env("BALD_CACHE", dir.join("device.cache"))
            .args(["--stats", "--no-fork", "-shared", "-plugin-opt=mcpu=gfx900", "-plugin-opt=O2", "--lto-CGO2"])
            .args(flags)
            .arg(&bc)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert_eq!(output.status.success(), !flags.contains(&"--fatal-warnings"), "{output:?}");
        String::from_utf8(output.stderr).unwrap()
    };
    let first = link(&[]);
    let second = link(&[]);
    let warnings =
        |s: &str| s.lines().filter(|l| l.contains("loop not unrolled")).map(str::to_owned).collect::<Vec<_>>();
    assert!(!first.contains("null-link") && !warnings(&first).is_empty(), "{first}");
    assert!(second.contains("null-link"), "{second}");
    assert_eq!(warnings(&first), warnings(&second));
    assert!(link(&["--fatal-warnings"]).contains("loop not unrolled"));
    assert!(warnings(&link(&["--no-warnings"])).is_empty());
}

#[test]
fn the_selected_archive_member_supplies_the_target_and_script_keeps_the_runtime_abi() {
    skip_unless!(
        have_amdgcn() && bald_test_support_host_tools::have(&["llvm-ar"]),
        "skipping: needs AMDGCN and llvm-ar"
    );
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let unused = assemble(dir, "unused", ".text\n.globl unused\nunused: s_endpgm\n");
    let mut image = std::fs::read(&unused).unwrap();
    image[8] = 3;
    std::fs::write(&unused, image).unwrap();
    let selected = assemble(dir, "selected", KERNEL);
    let lib = dir.join("kernels.a");
    Command::new("llvm-ar").arg("rcs").arg(&lib).arg(&unused).arg(&selected).checked_output();
    let script = write_fixture(dir.join("format.ld"), "OUTPUT_FORMAT(elf64-amdgpu)\n");
    let out = dir.join("kernel.co");
    for driver in ["ld.lld", "ld"] {
        uncached(bald_as(dir, driver))
            .args(["-shared", "-u", "example", "-T"])
            .arg(&script)
            .arg(&lib)
            .arg("-o")
            .arg(&out)
            .checked_output();
        let data = std::fs::read(&out).unwrap();
        assert_eq!(&data[7..9], &[64, 2]);
        assert_eq!(&data[48..52], &std::fs::read(&selected).unwrap()[48..52]);
        kernel(&Image::read(&out), "example");
    }
}

#[test]
fn static_split_addresses_and_invalid_input_relocations() {
    skip_unless!(have_amdgcn(), "skipping: needs llvm-mc with AMDGCN");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let input =
        assemble(dir, "split", ".text\n.globl _start\n_start: s_endpgm\n.data\n.long _start+4\n.long _start+4\n");
    // LLVM emits plain ABS32 for both .long expressions.
    let mut data = std::fs::read(&input).unwrap();
    let at = Image::read(&input).expect(".rela.data").offset as usize + 8;
    assert_eq!(data[at], 6);
    data[at] = 1;
    data[at + 24] = 2;
    std::fs::write(&input, &data).unwrap();
    let out = dir.join("split");
    let link = || linker(dir).arg("-Ttext=0x100010000").arg(&input).arg("-o").arg(&out).output().unwrap();
    let result = link();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert_eq!(Image::read(&out).words(".data"), [0x10004, 1]);
    for (kind, message) in [(13, "R_AMDGPU_RELATIVE64"), (12, "R_AMDGPU_"), (254, "R_AMDGPU_")] {
        data[at] = kind;
        std::fs::write(&input, &data).unwrap();
        let failure = link();
        assert!(!failure.status.success());
        assert!(String::from_utf8_lossy(&failure.stderr).contains(message));
    }
}

#[test]
fn none_leaves_both_loaded_and_debug_bytes_untouched() {
    skip_unless!(have_amdgcn(), "skipping: needs llvm-mc with AMDGCN");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let input = assemble(
        dir,
        "none",
        r#"
.data
.globl value
value:
  .reloc ., R_AMDGPU_NONE, value+7
  .quad 0x1122334455667788
.section debug,"",@progbits
  .reloc ., R_AMDGPU_NONE, value+8
  .long 0xcafe
"#,
    );
    let out = dir.join("none.co");
    linker(dir).arg("-shared").arg(input).arg("-o").arg(&out).checked_output();
    let image = Image::read(&out);
    assert_eq!(image.words(".data"), [0x5566_7788, 0x1122_3344]);
    assert_eq!(image.words("debug"), [0xcafe]);
    assert!(!image.has(".rela.dyn"));
}

#[test]
fn local_data_store_declarations_carry_size_and_alignment_without_allocating_bss() {
    skip_unless!(have_amdgcn(), "skipping: needs llvm-mc with AMDGCN");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let input = assemble(dir, "lds", ".globl scratch\n.amdgpu_lds scratch, 32768, 8\n.data\n.quad scratch+32\n");
    let partial = dir.join("partial.o");
    linker(dir).arg("-r").arg(&input).arg("-o").arg(&partial).checked_output();
    let check = |image: &Image, dynamic| {
        let symbol = image.symbol_records(dynamic)["scratch"];
        assert_eq!((symbol.shndx, symbol.kind, symbol.value, symbol.size), (0xfff1, 1, 8, 32768));
        assert!(!image.has(".bss") || image.expect(".bss").size == 0);
    };
    check(&Image::read(&partial), false);
    let out = dir.join("lds.co");
    for path in [&input, &partial] {
        linker(dir).args(["-shared", "-Bsymbolic"]).arg(path).arg("-o").arg(&out).checked_output();
        let image = Image::read(&out);
        check(&image, true);
        assert_eq!(image.words(".data"), [40, 0]);
        assert!(!image.has(".rela.dyn"));
    }
}
