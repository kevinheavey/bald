//! Production budget decisions on either side of each clamped object threshold.
use bald_performance_policy::fast_relink::PRODUCTION;

fn main() {
    for rust in [false, true] {
        let report = |image: u64| {
            let objects = PRODUCTION.replace_sooner_objects(image, rust);
            let bytes = PRODUCTION.replace_sooner_bytes(image, rust);
            println!("{} {image} {objects} {bytes}", u8::from(rust));
        };
        report(0);
        report(u64::MAX);
        let quantum = if rust { 40 } else { 12 } << 20;
        let floor = if rust { 5 * 64 } else { 48 } << 20;
        for threshold in (1..=2049).map(|n| n * quantum).chain([floor, floor + 64, floor + 48]) {
            report(threshold - 1);
            report(threshold);
            report(threshold + 1);
        }
    }
}
