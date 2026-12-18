//! Windows companion for Unix-hosted links. Only reads the driver's
//! staged input manifest and writes results in that same directory.
#[cfg(all(windows, target_arch = "x86_64"))]
fn main() -> anyhow::Result<()> {
    use std::fs;
    if std::env::args_os().skip(1).eq([bald_c2::INDEX_WORKER]) {
        return bald_c2::index_worker();
    }
    anyhow::ensure!(std::env::args_os().skip(1).eq(["@inputs.c2"]), "expected Bald's staged inputs");
    let dir = std::env::current_dir()?;
    let mut resolver = bald_c2_inputs::resolver::Companion(&dir);
    let result = bald_c2::native(&dir, &fs::read(dir.join("inputs.c2"))?, &mut resolver, &mut |_| {})?;
    result.write(&dir)
}

#[cfg(not(all(windows, target_arch = "x86_64")))]
fn main() -> anyhow::Result<()> {
    anyhow::bail!("build bald-c2 for x86_64-pc-windows-msvc")
}
