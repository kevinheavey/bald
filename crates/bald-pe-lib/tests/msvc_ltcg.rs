//! Reuse the same embedded PE linker and replace the same paths between links.
//! Only the compiler should run in the sibling process.
#![cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]

use bald_pe_lib::{LinkOptions, link};
use std::fs;
use std::process::Command;
use std::time::{Duration, SystemTime};

#[test]
#[ignore = "needs Native Tools, Windows SDK and BALD_TEST_PE_EXE pointing to bald-pe.exe"]
fn embedded_ltcg() {
    let host = std::env::current_exe().unwrap();
    if let Some(linker) = std::env::var_os("BALD_TEST_PE_EXE") {
        // Stage the two binaries together without writing alongside a
        // running test in Cargo's shared output directory.
        let temp = tempfile::tempdir().unwrap();
        let application = temp.path().join("host.exe");
        fs::copy(host, &application).unwrap();
        fs::copy(linker, temp.path().join("bald-pe.exe")).unwrap();
        let result = Command::new(application)
            .env_remove("BALD_TEST_PE_EXE")
            .args(["--ignored", "--nocapture"])
            .output()
            .unwrap();
        let log = format!("{}{}", String::from_utf8_lossy(&result.stdout), String::from_utf8_lossy(&result.stderr));
        println!("{log}");
        assert!(result.status.success());
        assert!(log.matches("pe-c2-replay:").count() >= 2, "{log}");
        return;
    }
    let worker = host.with_file_name("bald-pe.exe");
    assert!(worker.is_file(), "set BALD_TEST_PE_EXE to the matching bald-pe.exe");
    cache_hits_and_failed_selections_release_all_gl_inputs();
    embedded_training_arguments();
    repeated_edits(&worker);
}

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
    let named = format!("--cache={}", dir.join("compiler").display());
    let flags = [
        "/nologo",
        "/time",
        &named,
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

// A native-only link is the control. Report memory after warmup and at the
// end, without imposing runner- or compiler-specific memory limits.
fn report_process(mode: &str, links: usize) -> u32 {
    use windows_sys::Win32::System::{
        ProcessStatus::{K32GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS_EX},
        Threading::{GetCurrentProcess, GetProcessHandleCount},
    };
    let size = size_of::<PROCESS_MEMORY_COUNTERS_EX>() as u32;
    let mut memory = PROCESS_MEMORY_COUNTERS_EX { cb: size, ..Default::default() };
    let mut handles = 0;
    // SAFETY: the current-process pseudo-handle needs no close. Both buffers
    // are writable and the size selects the extended memory counters.
    unsafe {
        let process = GetCurrentProcess();
        assert_ne!(K32GetProcessMemoryInfo(process, std::ptr::from_mut(&mut memory).cast(), size), 0);
        assert_ne!(GetProcessHandleCount(process, &mut handles), 0);
    }
    println!(
        "{mode} after {links} links, {} KiB private, {} KiB resident, {handles} handles",
        memory.PrivateUsage / 1024,
        memory.WorkingSetSize / 1024
    );
    handles
}

fn repeated_edits(worker: &std::path::Path) {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let embedded = LinkOptions::default().with_program("lld-link");
    let isolated = embedded.clone().with_isolated_linker(worker);
    let exe = dir.join("repeat.exe");
    let input = dir.join("current.obj");
    let output = format!("/out:{}", exe.display());
    let flags = [
        "/nologo",
        "/nodefaultlib",
        "/entry:entry",
        "/subsystem:console",
        "/incremental:no",
        "/threads:2",
        "/ltcg",
        "kernel32.lib",
        &output,
    ];
    for (name, value) in [("left.c", 41), ("right.c", 42)] {
        fs::write(
            dir.join(name),
            format!(
                "__declspec(dllimport) void __stdcall ExitProcess(unsigned);\n\
                     void entry(void) {{ ExitProcess({value}); }}\n"
            ),
        )
        .unwrap();
    }
    for (flag, modes) in
        [("/GL-", &[("native", &embedded)][..]), ("/GL", &[("embedded", &embedded), ("isolated", &isolated)][..])]
    {
        let status = Command::new("cl.exe")
            .current_dir(dir)
            .args(["/nologo", "/c", flag, "/O2", "/GS-", "/Zl", "left.c", "right.c"])
            .status()
            .unwrap();
        assert!(status.success());
        let objects = ["left.obj", "right.obj"].map(|name| fs::read(dir.join(name)).unwrap());
        for &(mode, options) in modes {
            let mut baseline = 0;
            for i in 0..104 {
                fs::write(&input, &objects[i % 2]).unwrap();
                link(flags.iter().map(std::ffi::OsStr::new).chain([input.as_os_str()]), options).unwrap();
                fs::write(&input, []).unwrap();
                if !(2..102).contains(&i) {
                    let expected = if i % 2 == 0 { 41 } else { 42 };
                    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(expected));
                }
                if i == 7 {
                    baseline = report_process(mode, i + 1);
                }
            }
            // Allow fixed startup costs, but even a single handle per
            // call would accumulate indefinitely. MSVC 19.44 retained 28.
            let end = report_process(mode, 104);
            assert!(end.saturating_sub(baseline) < 96, "{mode} leaked handles: {baseline} -> {end}");
        }
    }
}

fn embedded_training_arguments() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("app.c"), "int main(void) { return 0; }").unwrap();
    assert!(
        Command::new("cl.exe")
            .current_dir(dir)
            .args(["/nologo", "/GL", "/O2", "/c", "app.c"])
            .status()
            .unwrap()
            .success()
    );
    let options = LinkOptions::default().with_program("lld-link");
    let exe = dir.join("app.exe");
    let out = format!("/out:{}", exe.display());
    let obj = dir.join("app.obj");
    let cache = format!("--cache={}", dir.join("profile").display());
    let build = |mode, opt| {
        let args = ["/nologo", "/time", "/ltcg", mode, opt, &out, &cache];
        link(args.iter().map(std::ffi::OsStr::new).chain([obj.as_os_str()]), &options)
    };
    build("/genprofile", "/opt:ref").unwrap();
    build("/genprofile", "/opt:noref").unwrap();
    assert!(Command::new(&exe).current_dir(dir).status().unwrap().success());
    let error = build("/useprofile", "/opt:ref").unwrap_err();
    assert!(error.to_string().contains("LNK1268"), "{error}");
    build("/useprofile", "/opt:noref").unwrap();
    assert!(dir.join("profile.c2sel").is_file() && dir.join("profile.pgo").is_file());
    build("/useprofile", "/opt:noref").unwrap();
    assert!(Command::new(&exe).current_dir(dir).status().unwrap().success());
}
