//! A compatible VFP argument tag must not mask an extracted member's ABI.
use bald_test_support_base::elf_core::output_ok;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, readelf_stdout, tools_available};
use std::process::Command;

#[test]
fn compatible_arm_input_leaves_the_float_convention_open() {
    if !tools_available(&["clang", "llvm-ar", "readelf"]) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let object = |name: &str, arch: u8, args: u8| {
        clang_object(
            &dir.path().join(format!("{name}.s")),
            &format!(
                ".eabi_attribute 6,{arch}\n.eabi_attribute 23,3\n.eabi_attribute 28,{args}\n.global {name}\n{name}: bx lr\n"
            ),
            &["--target=arm-linux-gnueabi"],
        )
    };
    let neutral = object("_start", 4, 3);
    let hard = object("hard", 14, 1);
    let soft = object("soft", 10, 0);
    let unused = clang_object(&dir.path().join("unused.s"), ".eabi_attribute 23,0\n", &["--target=arm-linux-gnueabi"]);
    let implicit = clang_object(
        &dir.path().join("implicit.s"),
        ".eabi_attribute 23,3\n.text\nbx lr\n",
        &["--target=arm-linux-gnueabi"],
    );
    let archive = dir.path().join("libfloat.a");
    output_ok(Command::new("llvm-ar").arg("rcs").arg(&archive).args([&hard, &soft]), "llvm-ar");
    let image = dir.path().join("image");
    for flavor in ["ld.bfd", "ld.lld"] {
        for inputs in [[neutral.as_path(), archive.as_path()], [archive.as_path(), neutral.as_path()]] {
            bald_ok(&image, &["-flavor", flavor, "-static", "-u", "hard"], &inputs);
            let attrs = readelf_stdout(&["-hA"], &image);
            for expected in ["hard-float ABI", "Tag_CPU_arch: v8", "Tag_ABI_VFP_args: VFP registers"] {
                assert!(attrs.contains(expected), "{flavor}: {attrs}");
            }
        }
        for (first, second) in [(&neutral, &soft), (&neutral, &implicit), (&unused, &implicit)] {
            for inputs in [[&hard, second], [second, &hard]] {
                let result = Command::new(bald_test_support_base::bald_executable())
                    .args(["--flavor", flavor, "--no-fork", "-r", "-o"])
                    .arg(&image)
                    .arg(first)
                    .args(inputs)
                    .output()
                    .unwrap();
                let err = String::from_utf8_lossy(&result.stderr);
                assert!(!result.status.success() && err.contains("VFP"), "{flavor} {first:?} {inputs:?}: {err}");
            }
        }
    }
}
