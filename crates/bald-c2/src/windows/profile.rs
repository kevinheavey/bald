//! Profile options for C2 initialization.
use anyhow::{Result, ensure};
use bald_c2_toolset::verify::wide;
use bald_msvc_profile::Mode;
use std::path::Path;

pub(super) fn append(args: &mut Vec<Vec<u16>>, mode: Mode, database: &str) -> Result<()> {
    ensure!(Path::new(database).is_absolute(), "expected an absolute MSVC profile path");
    match mode {
        Mode::Train(t) => {
            args.push(wide(format!("-pgi{database}"))?);
            for (enabled, flag) in [
                (!t.path, "-PogoNoMDS"),
                (t.counter32, "-PogoDwordProbe"),
                (t.exact, "-PogoSafeMode"),
                (!t.track_eh, "-PogoProbeCalls-"),
            ] {
                if enabled {
                    args.push(wide(flag)?);
                }
            }
        }
        // LINK uses -pgu for /USEPROFILE and both legacy optimization modes.
        Mode::Optimize | Mode::Aggressive | Mode::Update => {
            args.push(wide(format!("-pgu{database}"))?);
            if mode == Mode::Aggressive {
                args.push(wide("-PogoAggressive")?);
            }
        }
    }
    Ok(())
}
