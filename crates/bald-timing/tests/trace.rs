use bald_timing::{Timer, write_time_trace};
use std::time::Instant;

#[test]
fn phase_names_round_trip_through_published_trace() {
    let mut timer = Timer::new(false, true, Instant::now(), None, None);
    let mut names = vec![String::new()];
    // Every ASCII control, UTF-8 width transitions and both sides of the
    // surrogate gap. Rotate so each character can meet the closing quote.
    for control in '\0'..='\u{1f}' {
        for scalar in ['\u{80}', '\u{7ff}', '\u{800}', '\u{d7ff}', '\u{e000}', '\u{ffff}', '\u{10000}', char::MAX] {
            for mut chars in [[control, scalar, '"', '\\'], [control, 'n', '\\', scalar]] {
                for _ in 0..4 {
                    names.push(String::from_iter(chars));
                    chars.rotate_left(1);
                }
            }
        }
    }
    // Send every Unicode scalar through the real UTF-8 formatter and
    // JSON parser. Batches keep a failed name comparison readable.
    let mut scalars = char::MIN..=char::MAX;
    while !scalars.is_empty() {
        names.push(scalars.by_ref().take(1024).collect());
    }
    for name in &names {
        timer.phase(name);
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("trace.json");
    bald_test_support_par::par(|par| {
        let transaction = bald_output_io::OutputTransaction::default();
        write_time_trace(par, &path, 0, timer.samples(), &transaction).unwrap();
        transaction.commit(par).unwrap();
    });
    let trace: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let events = trace["traceEvents"].as_array().unwrap();
    let mut phases = events.iter().filter(|event| event["ph"] == "X");
    assert_eq!(phases.next().unwrap()["name"], "link");
    for name in names {
        assert_eq!(phases.next().unwrap()["name"], name);
    }
    assert!(phases.next().is_none());
}
