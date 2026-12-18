//! Windows companion for Unix-hosted links. Only reads the driver's
//! staged input manifest and writes results in that same directory.
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
fn main() -> anyhow::Result<()> {
    if std::env::args_os().skip(1).eq([bald_c2::INDEX_WORKER]) {
        return bald_c2::index_worker();
    }
    anyhow::ensure!(std::env::args_os().skip(1).eq(["@inputs.c2"]), "expected Bald's staged inputs");
    bald_c2::codegen_worker()
}

#[cfg(not(all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))]
fn main() -> anyhow::Result<()> {
    anyhow::bail!("build bald-c2 for x86_64-pc-windows-msvc or aarch64-pc-windows-msvc")
}
