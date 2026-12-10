mod driver;

fn main() {
    #[cfg(all(target_os = "linux", target_env = "gnu", target_feature = "crt-static"))]
    bald_loader_host::configure();
    #[cfg(all(target_os = "linux", target_env = "gnu", not(target_feature = "crt-static")))]
    bald_loader_host::configure_optional();
    driver::run::<false>();
}
