use std::time::Duration;

use bald_test_support_pe::pe::{has, output_with_timeout, pe_command, readobj, run};

use super::support::{Case, MSVC, msvc_std, windows_cases};

#[test]
fn windows_binary_no_external_deps() {
    for case in windows_cases() {
        case.source("hello.rs", r#"fn main() { println!("Hello World!"); }"#);
        run(case.link_rustc("hello.rs").args(["-o", "hello.exe"]));
        if cfg!(windows) {
            let system32 =
                std::path::PathBuf::from(std::env::var_os("SystemRoot").expect("Windows SystemRoot")).join("System32");
            let mut command = pe_command(&case.path("hello.exe")).unwrap();
            command.current_dir(case.temp.dir.path()).env("PATH", system32);
            let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(60));
            assert!(!timed_out && output.status.success(), "{output:?}");
            assert_eq!(String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n"), "Hello World!\n");
        } else if has("llvm-readobj") {
            let imports = readobj(&["--coff-imports"], &case.path("hello.exe")).to_ascii_lowercase();
            assert!(
                !imports.contains("std-") && !imports.contains("libgcc") && !imports.contains("libwinpthread"),
                "{imports}"
            );
            case.execute("hello.exe", &[], 0);
        }
    }
}

#[test]
fn windows_ws2_32() {
    if !msvc_std() || !has("llvm-readobj") {
        eprintln!("skipping: requires the MSVC SDK and llvm-readobj");
        return;
    }
    let case = Case::new(MSVC);
    for (name, source, expected) in [
        ("empty", "fn main() {}", false),
        ("tcp", r#"fn main() { std::net::TcpListener::bind("127.0.0.1:0").unwrap(); }"#, true),
    ] {
        case.source(&format!("{name}.rs"), source);
        run(case.msvc_rustc(&format!("{name}.rs")).args(["-o", &format!("{name}.exe")]));
        let imports = readobj(&["--coff-imports"], &case.path(&format!("{name}.exe")));
        assert_eq!(
            imports.lines().any(|line| line.trim().eq_ignore_ascii_case("Name: WS2_32.dll")),
            expected,
            "{imports}"
        );
    }
}

#[test]
fn dynamic_loading_cdylib() {
    for case in windows_cases() {
        case.source("provider.rs", DLL);
        case.rust_dll("provider.rs", "cdylib", "provider", &[]);
        case.source("consumer.rs", LOADER);
        run(case.link_rustc("consumer.rs").args(["-o", "consumer.exe"]));

        if let Some(output) = case.execute("consumer.exe", &["unload"], 0) {
            assert_eq!(
                output,
                format!("{OUTPUT_PREFIX}unloading library\ndropping, last result: 6\nunloaded library\n")
            );
        }
        // Wine's process termination differs from Windows' executable-detach TLS behavior.
        if cfg!(windows) {
            let output = case.execute("consumer.exe", &["load_only"], 0).unwrap();
            assert_eq!(
                output,
                format!("{OUTPUT_PREFIX}dropping library handle without unloading\ndropping, last result: 6\n")
            );
        }
    }
}

const OUTPUT_PREFIX: &str = "loaded library
extern_fn_1
result of extern_fn_1(2, 3): 5
extern_fn_2(2, 3)
result of extern_fn_2(2, 3): 6
spawning thread
extern_fn_2(4, 5)
result of extern_fn_2(4, 5) in other thread: 20
dropping, last result: 20
thread joined
";

const DLL: &str = r#"
use std::cell::Cell;

struct ResultOnDrop(Cell<u32>);
impl Drop for ResultOnDrop {
    fn drop(&mut self) { println!("dropping, last result: {}", self.0.get()); }
}

thread_local! {
    static RESULT: ResultOnDrop = const { ResultOnDrop(Cell::new(0)) };
}

#[no_mangle]
pub extern "C" fn extern_fn_1(a: u32, b: u32) -> u32 {
    println!("extern_fn_1");
    a + b
}

#[no_mangle]
pub extern "C" fn extern_fn_2(a: u32, b: u32) -> u32 {
    RESULT.with(|result| result.0.set(a * b));
    println!("extern_fn_2({a}, {b})");
    a * b
}
"#;

const LOADER: &str = r#"
use std::ffi::c_void;

#[link(name = "kernel32")]
extern "system" {
    fn LoadLibraryW(path: *const u16) -> *mut c_void;
    fn GetProcAddress(module: *mut c_void, name: *const u8) -> *mut c_void;
    fn FreeLibrary(module: *mut c_void) -> i32;
}

type Function = unsafe extern "C" fn(u32, u32) -> u32;

fn main() {
    let path: Vec<u16> = "provider.dll\0".encode_utf16().collect();
    let module = unsafe { LoadLibraryW(path.as_ptr()) };
    assert!(!module.is_null(), "{}", std::io::Error::last_os_error());
    println!("loaded library");

    let lookup = |name: &std::ffi::CStr| -> Function {
        let address = unsafe { GetProcAddress(module, name.as_ptr().cast()) };
        assert!(!address.is_null(), "{name:?}");
        unsafe { std::mem::transmute(address) }
    };
    let first = lookup(c"extern_fn_1");
    let second = lookup(c"extern_fn_2");
    println!("result of extern_fn_1(2, 3): {}", unsafe { first(2, 3) });
    println!("result of extern_fn_2(2, 3): {}", unsafe { second(2, 3) });
    println!("spawning thread");
    std::thread::spawn(move || {
        println!("result of extern_fn_2(4, 5) in other thread: {}", unsafe { second(4, 5) });
    }).join().unwrap();
    println!("thread joined");
    match std::env::args().nth(1).as_deref() {
        Some("unload") => {
            println!("unloading library");
            assert_ne!(unsafe { FreeLibrary(module) }, 0);
            println!("unloaded library");
        }
        Some("load_only") => println!("dropping library handle without unloading"),
        arg => panic!("unexpected argument {arg:?}"),
    }
}
"#;
