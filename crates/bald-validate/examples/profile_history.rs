//! Linux-only measurement of one continuous, pinned hosted replay.
//! Same DIR PIN [--after DIR PIN]... arguments as --replay-capture.
//! Emit one JSON document only after the whole history succeeds.
#![forbid(unsafe_code)]

use bald_validate::HostedHistory;
use bald_validate_capture::files::captures;
use serde_json::json;
use std::time::Instant;

fn memory() -> Result<(u64, u64), String> {
    let status = std::fs::read_to_string("/proc/self/status").map_err(|e| format!("Linux process status: {e}"))?;
    let kib = |key: &str| {
        status
            .lines()
            .find_map(|line| line.strip_prefix(key))
            .and_then(|s| s.trim().strip_suffix(" kB"))
            .and_then(|s| s.parse::<u64>().ok())
            .ok_or_else(|| format!("expected KiB for {key}"))
    };
    Ok((kib("VmRSS:")?, kib("VmHWM:")?))
}

fn main() -> Result<(), String> {
    let (cold, edits) = captures(std::env::args_os().skip(1))?;
    let mut stages = Vec::new();
    let mut previous = None;
    let mut history: Option<HostedHistory> = None;
    for (i, capture) in std::iter::once(cold).chain(edits).enumerate() {
        let stage = i + 1;
        let start = Instant::now();
        let mut current = capture.load(previous).map_err(|e| format!("stage {stage}: {e}"))?;
        let load = start.elapsed();
        let check = Instant::now();
        let error = |e| format!("stage {stage}: {e}");
        if let Some(prior) = &mut history {
            prior.validate(&current).map_err(error)?;
        } else {
            history = Some(HostedHistory::start(&current).map_err(error)?);
        }
        let elapsed = check.elapsed();
        let image_bytes = current.image.len();
        // Keep the verified input buffers available for digest-checked reuse.
        // RSS also includes allocator retention and runtime overhead.
        current.image = Vec::new();
        previous = Some(current);
        let (resident, high_water) = memory()?;
        stages.push(json!({
            "stage":stage, "pin":capture.pin(), "image_bytes":image_bytes,
            "load_ms":load.as_secs_f64()*1000.0, "validate_ms":elapsed.as_secs_f64()*1000.0,
            "rss_after_image_drop_kib":resident,"process_peak_kib":high_water,
        }));
    }
    drop(previous);
    let (baseline, _) = memory()?;
    drop(history);
    let (released, _) = memory()?;
    println!("{}", json!({"stages":stages,"rss_with_history_kib":baseline,"rss_after_history_drop_kib":released}));
    Ok(())
}
