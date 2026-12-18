//! Windows companion for Unix-hosted links. Only reads the driver's
//! staged input manifest and writes results in that same directory.
#[cfg(all(windows, target_arch = "x86_64"))]
fn main() -> anyhow::Result<()> {
    use std::fs;
    anyhow::ensure!(std::env::args_os().skip(1).eq(["@inputs.c2"]), "expected Bald's staged inputs");
    let dir = std::env::current_dir()?;
    let mut resolver = bald_c2_inputs::resolver::Companion(&dir);
    let result = bald_c2::native(&dir, &fs::read(dir.join("inputs.c2"))?, &mut resolver, &mut |_| {})?;
    if !result.selection.is_empty() {
        fs::write(dir.join("selected.c2"), result.selection)?;
    }
    if let Some(object) = result.object {
        fs::write(dir.join("generated.iobj"), object)?;
    }
    Ok(())
}

#[cfg(not(all(windows, target_arch = "x86_64")))]
fn main() -> anyhow::Result<()> {
    anyhow::bail!("build bald-c2 for x86_64-pc-windows-msvc")
}
