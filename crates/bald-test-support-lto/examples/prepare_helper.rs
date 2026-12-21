//! Prewarm the same stamped, versioned helper the integration tests use.
fn main() {
    let example = std::env::current_exe().unwrap();
    let profile = example.parent().unwrap().parent().unwrap();
    let helper = bald_test_support_lto::helper::native_helper(&profile.join("bald"))
        .expect("native LTO helper required for validation");
    println!("{}", helper.display());
}
