#![cfg(target_os = "linux")]
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, driver_dir, uncached_in};
use std::process::Command;

/// GNU ld's own script for `args`, as `<target>-ld --verbose` prints it.
fn default_script(target: &str, args: &[&str]) -> Option<String> {
    let out = Command::new(format!("{target}-ld")).arg("--verbose").args(args).output().ok()?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let mut parts = text.split("==================================================");
    let script = parts.nth(1)?.to_owned();
    script.contains(".iplt").then_some(script)
}

/// On PowerPC64 GNU ld's `.iplt` is the IFUNC counterpart of `.plt`: a
/// `NOBITS`, `SHF_WRITE` array of resolved addresses that the default scripts
/// place in the data segment (inside RELRO for `-z now`, after `.got`
/// otherwise); the call stubs live in `.text` (`*(.sfpr .glink)`). Without the
/// `-z now` variant the program runs but every PIE/executable with an IFUNC has
/// a writable and executable data segment.
///
/// For ppc64le the `-pie -z now` variant puts `.plt` and `.iplt` with `.got`
/// inside the RELRO region.
#[test]
fn ppc64_iplt_statement_in_the_default_data_segment_gets_no_code() {
    ifunc_code_stays_out_of_the_data_segment("powerpc64le-linux-gnu", "qemu-ppc64le-static", &["-pie", "-z", "now"]);
}

/// 32-bit PowerPC scripts hold the same array between `.sbss` and `.bss`.
#[test]
fn ppc32_iplt_statement_in_the_default_data_segment_gets_no_code() {
    ifunc_code_stays_out_of_the_data_segment("powerpc-linux-gnu", "qemu-ppc-static", &["-no-pie"]);
}

fn ifunc_code_stays_out_of_the_data_segment(target: &str, qemu: &str, args: &[&str]) {
    let gcc = &format!("{target}-gcc");
    let script = default_script(target, args);
    let Some(script) = script.filter(|_| available(gcc) && available("readelf")) else {
        eprintln!("skipping: needs {gcc}, {target}-ld and readelf");
        return;
    };
    let t = TestDir::new();
    t.write("default.ld", script);
    t.write(
        "ifunc.c",
        "#include <stdio.h>\n\
         static int impl(int x) { return x * 3; }\n\
         static void *pick(void) { return (void *)impl; }\n\
         int triple(int) __attribute__((ifunc(\"pick\")));\n\
         int main(void) { printf(\"%d\\n\", triple(14)); return 0; }\n",
    );
    uncached_in(gcc, t.path(""))
        .arg(format!("-B{}/", driver_dir(&t, &["ld"]).display()))
        .args(["-O1", "ifunc.c", "-Wl,-T,default.ld", "-o", "prog"])
        .args(args)
        .checked_output();

    let headers = Command::new("readelf").args(["-lW"]).arg(t.path("prog")).output().expect("readelf");
    let headers = String::from_utf8_lossy(&headers.stdout).into_owned();
    let wx_loads: Vec<&str> =
        headers.lines().filter(|l| l.trim_start().starts_with("LOAD") && l.contains(" RWE ")).collect();
    assert!(
        wx_loads.is_empty(),
        "no PT_LOAD may be writable and executable (GNU ld: `.iplt` is a NOBITS address array, \
         the RW LOAD stays RW); bald: {wx_loads:?}\n{headers}"
    );

    let sysroot = bald_test_support_base::cross::sysroot_path(&format!("/usr/{target}"));
    bald_test_support_host_tools::skip_unless!(
        available(qemu) && sysroot.exists(),
        "skipping: the run: needs {qemu} and {}",
        sysroot.display()
    );
    let run = Command::new(qemu).arg("-L").arg(&sysroot).arg(t.path("prog")).output().expect("run qemu");
    assert!(
        run.status.success() && String::from_utf8_lossy(&run.stdout) == "42\n",
        "the IFUNC call must work after RELRO is applied (GNU ld: `42`); got {:?} stdout {:?} stderr {:?}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
}
