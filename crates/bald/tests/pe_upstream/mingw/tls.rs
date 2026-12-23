use crate::support::Fixture;
use bald_test_support_pe::pe::pe_data_directory;

struct DllCase {
    name: &'static str,
    config: &'static [&'static str],
    flags: &'static [&'static str],
    tls_directory: bool,
}

const DLLS: &[DllCase] = &[
    DllCase { name: "libtls01", config: &["native"], flags: &["-Wl,-u,_tls_used"], tls_directory: true },
    DllCase { name: "libtls02", config: &["dynamic"], flags: &["-Wl,-u,__dyn_tls_init"], tls_directory: true },
    DllCase { name: "libtls03", config: &["thread_callback", "tlregdtor"], flags: &[], tls_directory: true },
    DllCase { name: "libtls04", config: &["process_callback", "onexit"], flags: &[], tls_directory: false },
    DllCase { name: "libtls05", config: &["process_callback", "atexit"], flags: &[], tls_directory: false },
    DllCase { name: "libtls06", config: &["process_callback", "cxa"], flags: &[], tls_directory: false },
    DllCase { name: "libtls07", config: &["process_callback", "mingw_cxa"], flags: &[], tls_directory: false },
    DllCase { name: "libtls08", config: &["thread_callback", "cxa"], flags: &[], tls_directory: false },
    DllCase { name: "libtls09", config: &["thread_callback", "mingw_cxa"], flags: &[], tls_directory: false },
    DllCase { name: "libtls10", config: &["key_callback", "gcc_key"], flags: &[], tls_directory: false },
    DllCase { name: "libtls11", config: &["key_callback", "w64_key"], flags: &[], tls_directory: false },
];

#[test]
fn t_tls_dll() {
    let Some(t) = Fixture::new() else { return };
    for case in DLLS {
        let symbol = match case.name {
            "libtls06" => "__cxa_atexit",
            "libtls07" => "__mingw_cxa_atexit",
            "libtls08" => "__cxa_thread_atexit",
            "libtls09" => "__mingw_cxa_thread_atexit",
            _ => "",
        };
        if !symbol.is_empty() && !t.has_crt_symbol(symbol) {
            continue;
        }
        let obj = t.compile(case.name, "tls_dll.rs", case.config);
        let dll = format!("{}.dll", case.name);
        let mut args = vec!["-shared", "-Wl,--gc-sections", &obj];
        args.extend_from_slice(case.flags);
        let image = t.link(&dll, &args);
        if case.tls_directory {
            let (rva, size) = pe_data_directory(&image, 9);
            assert!(rva != 0 && size != 0, "missing TLS directory in {dll}");
        }

        let name = format!("load_{}", case.name);
        let consumer = t.exe(&name, "tls_consumer.rs", case.config, &[]);
        t.expect(&consumer, &[&dll], 0, "");
    }
}

fn assert_tls(image: &std::path::Path) {
    let (rva, size) = pe_data_directory(image, 9);
    assert!(rva != 0 && size != 0, "missing TLS directory in {}", image.display());
}

#[test]
fn t_tls_exe_native() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_tls_exe_native", "tls_exe.rs", &[], &["-Wl,-u,_tls_used", "-Wl,--gc-sections"]);
    assert_tls(&image);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_tls_exe_native_process_detach() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_tls_exe_native_process_detach", "tls_exe.rs", &["process_detach"], &["-Wl,-u,_tls_used"]);
    assert_tls(&image);
    if cfg!(windows) {
        t.expect(&image, &[], 0, "native process detach\n");
    } else {
        eprintln!("skipping: execution: the process-detach status override requires native Windows");
    }
}

fn imported_native_callback(name: &str, process_detach: bool) {
    let Some(t) = Fixture::new() else { return };
    let mut config = vec!["dll"];
    if process_detach {
        config.push("process_detach");
    }
    let obj = t.compile("native_tls_provider", "tls_exe.rs", &config);
    let dll = t.link("native_tls.dll", &["-shared", &obj, "-Wl,-u,_tls_used", "-Wl,--out-implib,libnative_tls.a"]);
    assert_tls(&dll);
    config[0] = "consumer";
    let image = t.exe(name, "tls_exe.rs", &config, &["libnative_tls.a"]);
    if !process_detach || cfg!(windows) {
        t.expect(&image, &[], 0, if process_detach { "native process detach\n" } else { "" });
    } else {
        eprintln!("skipping: execution: the process-detach status override requires native Windows");
    }
}

#[test]
fn t_tls_dll_native() {
    imported_native_callback("t_tls_dll_native", false);
}

#[test]
fn t_tls_dll_native_process_detach() {
    imported_native_callback("t_tls_dll_native_process_detach", true);
}

#[test]
fn t_tls_exe_dtor() {
    let Some(t) = Fixture::new() else { return };
    if !t.has_crt_symbol("__mingw_register_thread_local_exe_atexit_callback_ptr") {
        return;
    }
    let image = t.exe("t_tls_exe_dtor", "tls_dtor.rs", &[], &[]);
    assert_tls(&image);
    t.expect(&image, &[], 0, "process destructor\n");
}

fn destructor_order(name: &str, symbol: &str, config: &[&str]) {
    let Some(t) = Fixture::new() else { return };
    if !t.has_crt_symbol(symbol) {
        return;
    }
    let mut flags = Vec::new();
    if config.contains(&"cpp") {
        if !t.clang() {
            eprintln!("skipping: upstream requires Clang for the C++ destructor ordering case");
            return;
        }
        flags.extend(["-static", "-lc++", "-lc++abi"]);
    }
    let image = t.exe(name, "tls_dtor.rs", config, &flags);
    assert_tls(&image);
    t.expect(&image, &[], 0, "process destructor\n");
}

#[test]
fn t_tls_exe_dtor_atexit_order() {
    destructor_order(
        "t_tls_exe_dtor_atexit_order",
        "__mingw_register_thread_local_exe_atexit_callback_ptr",
        &["ordering"],
    );
}

#[test]
fn t_tls_exe_cxa_atexit_order() {
    destructor_order("t_tls_exe_cxa_atexit_order", "__mingw_cxa_atexit", &["ordering", "cxa"]);
}

#[test]
fn t_cpp_dtor_atexit_order() {
    destructor_order("t_cpp_dtor_atexit_order", "__cxa_thread_atexit", &["ordering", "cpp"]);
}

fn tls_template(name: &str, cpp: bool) {
    let Some(t) = Fixture::new() else { return };
    let config = if cpp { &["cpp"][..] } else { &[] };
    let mut flags = vec!["-Wl,-u,_tls_used"];
    if cpp {
        flags.extend(["-static", if t.clang() { "-lc++" } else { "-lstdc++" }]);
    }
    let image = t.exe(name, "tls_template.rs", config, &flags);
    assert_tls(&image);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_tls_ansi() {
    tls_template("t_tls_ansi", false);
}

#[test]
fn t_tls_c11() {
    tls_template("t_tls_c11", false);
}

#[test]
fn t_tls_cpp() {
    tls_template("t_tls_cpp", true);
}

#[test]
fn t_tls_exe_dyn() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_tls_exe_dyn", "tls_dynamic_exe.rs", &[], &["-Wl,-u,__dyn_tls_init", "-Wl,--gc-sections"]);
    assert_tls(&image);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_tls_exe_var() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_tls_exe_var", "tls_template.rs", &["nonzero"], &["-Wl,-u,_tls_used"]);
    assert_tls(&image);
    t.expect(&image, &[], 0, "");
}
