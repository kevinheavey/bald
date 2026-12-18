//! Reuse the same compiler host and replace the same paths between links.
//! Running the command-line linker once per edit would hide open file mappings.
#![cfg(all(windows, target_arch = "x86_64"))]

use bald_pe_lib::{LinkOptions, link};
use std::fs;
use std::process::Command;
use std::time::{Duration, SystemTime};

#[test]
#[ignore = "needs a supported MSVC x64 Native Tools environment with Windows SDK"]
fn cache_hits_and_failed_selections_release_all_gl_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let main = dir.join("main.obj");
    let step = dir.join("step.obj");
    let edit = dir.join("edit.obj");
    let exe = dir.join("result.exe");
    let iobj = exe.with_extension("iobj");
    fs::write(
        dir.join("main.c"),
        "__declspec(dllimport) void __stdcall ExitProcess(unsigned);\n\
         int step(void);\nvoid entry(void) { ExitProcess(step()); }\n",
    )
    .unwrap();
    fs::write(dir.join("step.c"), "int step(void) { return 41; }\n").unwrap();
    fs::write(dir.join("edit.c"), "int step(void) { return 42; }\n").unwrap();
    let compiler = Command::new("cl.exe")
        .current_dir(dir)
        .args(["/nologo", "/c", "/GL", "/O2", "/GS-", "/Zl", "main.c", "step.c", "edit.c"])
        .status()
        .unwrap();
    assert!(compiler.success());
    let output = format!("/out:{}", exe.display());
    let options = LinkOptions::default().with_program("lld-link");
    let flags = [
        "/nologo",
        "/nodefaultlib",
        "/entry:entry",
        "/subsystem:console",
        "/incremental:no",
        "/ltcg:incremental",
        "/opt:ref",
        "kernel32.lib",
        &output,
    ];
    let args = || flags.iter().map(std::ffi::OsStr::new).chain([main.as_os_str(), step.as_os_str()]);
    let build = |expected| {
        link(args(), &options).unwrap();
        assert_eq!(Command::new(&exe).status().unwrap().code(), Some(expected));
    };
    build(41);
    // A normal C2 invocation would publish a new pair. Confirm that this
    // link actually skipped generation before trying to truncate the inputs.
    let stamp = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    fs::File::options().write(true).open(&iobj).unwrap().set_modified(stamp).unwrap();
    build(41);
    assert_eq!(fs::metadata(&iobj).unwrap().modified().unwrap(), stamp);
    fs::write(&main, fs::read(&main).unwrap()).unwrap();
    fs::copy(&edit, &step).unwrap();
    build(42);

    let error = link(args().chain([edit.as_os_str()]), &options).unwrap_err();
    assert!(error.to_string().contains("duplicate /GL definition"), "{error}");
    for path in [main, step, edit] {
        fs::write(path, []).unwrap();
    }
}
