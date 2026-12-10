use crate::support::Fixture;

#[test]
fn t_global_ctors() {
    let Some(t) = Fixture::new() else { return };
    let obj = t.compile("global_ctors_dll", "ctors.rs", &["dll"]);
    t.link("libglbctors.dll", &["-shared", &obj]);

    let mut args = vec!["-static"];
    if !t.clang() {
        // Place -lgcc after the consumer object, before the implicit CRT
        // libraries. Both copies of the constructor runner may resolve.
        args.push("-lgcc");
    }
    let image = t.exe("t_global_ctors", "ctors.rs", &[], &args);
    t.expect(&image, &[], 0, "executable destructor\n");
}

#[test]
fn t_crtxp_callback_order() {
    let Some(t) = Fixture::new() else { return };
    let obj = t.compile("crtxp_dll", "crtxp.rs", &["dll"]);
    t.link("libcrtxp.dll", &["-shared", &obj]);
    let image = t.exe("t_crtxp_callback_order", "crtxp.rs", &[], &[]);
    if t.has_crt_symbol("__xp_a") {
        t.expect(&image, &[], 0, "all callbacks ran\n");
    }
}

#[test]
fn t_safe_flush() {
    let Some(t) = Fixture::new() else { return };
    let object = t.compile("proc_detach", "safe_flush.rs", &["dll"]);
    t.link("libprocdetach.dll", &["-shared", &object, "-Wl,--out-implib,libprocdetach.a"]);
    let image = t.exe("t_safe_flush", "safe_flush.rs", &[], &["libprocdetach.a"]);
    t.expect(&image, &[], 0, "hello world!");
}
