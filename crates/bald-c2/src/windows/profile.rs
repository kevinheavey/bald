//! MSVC consumes the PGD path as the operand of -pgi or -pgo.
use anyhow::{Result, ensure};
use bald_c2_toolset::verify::wide;
use std::path::Path;

pub(super) fn options(request: Option<&(u8, String)>) -> Result<Vec<Vec<u16>>> {
    let Some((mode, database)) = request else { return Ok(Vec::new()) };
    let path = Path::new(database);
    ensure!(path.is_absolute(), "expected an absolute MSVC profile path");
    if *mode == b'o' {
        return Ok(vec![wide(format!("-pgo{database}"))?]);
    }
    let mut options = vec![wide(format!("-pgi{database}"))?];
    if *mode == b'f' {
        options.push(wide("-PogoNoMDS")?);
    }
    Ok(options)
}
