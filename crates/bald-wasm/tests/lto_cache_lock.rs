//! A standalone `bald-wasm` hands large LTO links to `bald-wasm-lto` after it
//! has taken the output's cache-recording lock and forked. The host must not
//! wait for that lock while its own parent holds it.
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[test]
fn lto_handoff_with_default_cache_finishes() {
    let dir = std::env::temp_dir().join(format!("bald-wasm-lto-lock-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    // The handoff only pays off from 256 KiB of input: pad the bitcode with
    // an exported string the optimizer must keep.
    let mut state = 0x2545_f491_u32;
    let padding: String = (0..640 * 1024)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            char::from(b'a' + (state % 26) as u8)
        })
        .collect();
    let source = dir.join("big.c");
    std::fs::write(
        &source,
        format!("const char padding[] = \"{padding}\";\nint run(void) {{ return padding[7] + 42; }}\n"),
    )
    .unwrap();
    let object = dir.join("big.o");
    let compiled = Command::new("clang")
        // With debug information, as a link incremental by default has.
        .args(["--target=wasm32-unknown-unknown", "-O2", "-g", "-flto=thin", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output();
    match compiled {
        Ok(output) if output.status.success() => {}
        _ => {
            eprintln!("skipping: clang cannot produce wasm32 bitcode");
            return;
        }
    }
    assert!(std::fs::metadata(&object).unwrap().len() >= 256 * 1024, "the bitcode must be large enough to hand off");
    let out: PathBuf = dir.join("out.wasm");
    let mut child = Command::new(env!("CARGO_BIN_EXE_bald-wasm"))
        // The default: a cache that records patches (the workspace's Cargo
        // configuration turns that off for most tests).
        .env_remove("BALD_CACHE")
        .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
        .args(["--no-entry", "--export=run", "--export=padding"])
        .arg(&object)
        .arg("-o")
        .arg(&out)
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if start.elapsed() > Duration::from_secs(300) {
            // The link process dies with its parent (PR_SET_PDEATHSIG).
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("bald-wasm did not finish an LTO link with the default cache");
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let mut stderr = String::new();
    std::io::Read::read_to_string(child.stderr.as_mut().unwrap(), &mut stderr).unwrap();
    if !status.success() && stderr.contains("libLTO") {
        eprintln!("skipping: no usable libLTO: {stderr}");
        return;
    }
    assert!(status.success(), "{stderr}");
    assert_eq!(&std::fs::read(&out).unwrap()[..4], b"\0asm");
    std::fs::remove_dir_all(&dir).unwrap();
}
