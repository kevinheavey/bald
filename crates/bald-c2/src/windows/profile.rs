//! MSVC consumes the PGD path as the operand of -pgi, -pgo or -pgu.
use anyhow::{Result, ensure};
use bald_c2_toolset::verify::wide;
use bald_msvc_profile::Mode;
use std::path::Path;

pub(super) fn options(request: Option<&(Mode, String)>) -> Result<Vec<Vec<u16>>> {
    let Some((mode, database)) = request else { return Ok(Vec::new()) };
    ensure!(Path::new(database).is_absolute(), "expected an absolute MSVC profile path");
    match mode {
        Mode::Train(t) => {
            let mut args = vec![wide(format!("-pgi{database}"))?];
            for (enabled, flag) in [
                (t.counter32, "-PogoDwordProbe"),
                (t.exact, "-PogoSafeMode"),
                (!t.path, "-PogoNoMDS"),
                (!t.track_eh, "-PogoProbeCalls-"),
            ] {
                if enabled {
                    args.push(wide(flag)?);
                }
            }
            Ok(args)
        }
        Mode::Optimize => Ok(vec![wide(format!("-pgo{database}"))?]),
        Mode::Aggressive => Ok(vec![wide(format!("-pgo{database}"))?, wide("-PogoAggressive")?]),
        Mode::Update => Ok(vec![wide(format!("-pgu{database}"))?]),
    }
}
