//! A reference to a COMMON symbol that `/DISCARD/` drops is an error.

use bald_test_support_host_tools::asm_links::AsmLinks;

/// The files are checked in parallel. The error named whichever file was
/// checked first, not the first one on the command line.
#[test]
fn the_first_file_with_a_reference_to_a_discarded_common_is_reported() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    // The first reference comes last in its file, after many others to check.
    let padding = ".quad _start\n".repeat(200_000);
    let objects: Vec<String> = (0..24)
        .map(|file| {
            let padding = if file == 0 { padding.as_str() } else { "" };
            t.obj(&format!("file{file}"), &format!(".data\n{padding}.quad common{file}\n.comm common{file},8,8\n"))
        })
        .collect();
    t.write("script", "SECTIONS { /DISCARD/ : { *(COMMON) } }");
    let mut args = vec!["entry.o", "-T", "script"];
    args.extend(objects.iter().map(String::as_str));
    for name in ["ld.bfd", "ld.lld"] {
        for run in 0..16 {
            let output = std::process::Command::new(t.bald(name))
                .current_dir(t.path(""))
                .env("BALD_CACHE", "0")
                .args(["--no-fork", "--threads=4", "-o", "out"])
                .args(&args)
                .output()
                .unwrap();
            let error = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success() && error.contains("`common0`"), "{name}, run {run}: {error}");
        }
    }
}
