use crate::support::Fixture;
use bald_test_support_pe::pe::{header_field, pe_data_directory};

const STARTUP: &str = "startup.rs";

#[test]
fn t_main() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_main", STARTUP, &[], &[]);
    t.expect(&image, &[], 0, "Hallo world!\n");
}

#[test]
fn t_main_assert() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_main_assert", STARTUP, &["check_argv"], &[]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_main_cpp() {
    let Some(t) = Fixture::new() else { return };
    let library = if t.clang() { "-lc++" } else { "-lstdc++" };
    let image = t.exe("t_main_cpp", STARTUP, &[], &["-static", library]);
    t.expect(&image, &[], 0, "Hallo world!\n");
}

#[test]
fn t_winmain() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_winmain", "window.rs", &[], &["-mwindows", "-lgdi32"]);
    assert!(header_field(&image, "Subsystem").contains("GUI"));
}

#[test]
fn t_winmain_assert() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_winmain_assert", STARTUP, &["gui"], &[]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_municode() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_municode", STARTUP, &["municode"], &["-municode"]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_tmain() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_tmain", STARTUP, &["tmain"], &["-municode"]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_scrnsave() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_scrnsave", "screensaver.rs", &[], &["-mwindows", "-lscrnsave"]);
    assert!(header_field(&image, "Subsystem").contains("GUI"));
}

#[test]
fn t_scrnsavw() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_scrnsavw", "screensaver.rs", &["wide"], &["-mwindows", "-municode", "-lscrnsavw"]);
    assert!(header_field(&image, "Subsystem").contains("GUI"));
}

#[test]
fn t_nontls_exe() {
    let Some(t) = Fixture::new() else { return };
    if !t.has_crt_symbol("__mingw_register_thread_local_exe_atexit_callback_ptr") {
        return;
    }
    let image = t.exe("t_nontls_exe", "no_tls.rs", &[], &[]);
    assert_eq!(pe_data_directory(&image, 9), (0, 0));
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_nontls_dll() {
    let Some(t) = Fixture::new() else { return };
    if !t.has_crt_symbol("__mingw_dll_atexit_table_func_ptr") {
        return;
    }
    let obj = t.compile("nontls", "plain_dll.rs", &[]);
    let dll = t.link("libnontls.dll", &["-shared", &obj]);
    assert_eq!(pe_data_directory(&dll, 9), (0, 0));
    let image = t.exe("t_nontls_dll", "no_tls.rs", &["dll"], &[]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_noatexit_dll() {
    let Some(t) = Fixture::new() else { return };
    if !t.clang() {
        eprintln!("skipping: GCC's crtbegin.o always injects an atexit reference");
        return;
    }
    if !t.has_crt_symbol("__mingw_dll_atexit_table_func_ptr") {
        return;
    }
    let obj = t.compile("noatexit", "plain_dll.rs", &["noatexit"]);
    t.link("libnoatexit.dll", &["-shared", &obj]);
    let image = t.exe("t_noatexit_dll", "no_atexit.rs", &[], &[]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_imagebase() {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe("t_imagebase", "image_base.rs", &[], &[]);
    t.expect(&image, &[], 0, "");
}
