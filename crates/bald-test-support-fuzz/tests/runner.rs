use bald_test_support_fuzz::Rng;
#[cfg(unix)]
use bald_test_support_fuzz::{checked, is_finding, run};
#[cfg(unix)]
use std::process::Command;

#[test]
fn seeded_sequences_match_python_integer_seeds() {
    for (seed, word, real, number, sample, permutation) in [
        (0, 7106521602475165645, 0.7579544029403025, 9, [5, 33, 65, 62, 51, 38, 61], [2, 0, 3, 7, 6, 1, 4, 5]),
        (1, 10499958131665514997, 0.8474337369372327, 4, [32, 15, 63, 97, 57, 60, 83], [2, 5, 4, 3, 0, 1, 7, 6]),
        (
            10073971309770353969,
            11438846268430302967,
            0.5050341384674747,
            11,
            [5, 95, 20, 59, 21, 0, 24],
            [4, 0, 6, 7, 3, 1, 5, 2],
        ),
    ] {
        let mut rng = Rng::new(seed);
        assert_eq!(rng.bits(64), word);
        assert_eq!(rng.random(), real);
        assert_eq!(rng.int(3, 12), number);
        assert_eq!(rng.sample(&(0..100).collect::<Vec<_>>(), 7), sample);
        let mut values = [0, 1, 2, 3, 4, 5, 6, 7];
        rng.shuffle(&mut values);
        assert_eq!(values, permutation);
    }
}

#[cfg(unix)]
#[test]
fn process_status_classifies_candidate_and_tool_failures() {
    for candidate in [false, true] {
        let error = checked(Command::new("sh").args(["-c", "echo diagnostic >&2; exit 1"]), 2, candidate).unwrap_err();
        assert_eq!(is_finding(&error), candidate);
        assert!(format!("{error:#}").contains("diagnostic"));
        let error = checked(Command::new("sleep").arg("10"), 0, candidate).unwrap_err();
        assert_eq!(is_finding(&error), candidate);
    }
    let output = run(Command::new("sh").args(["-c", "echo ok; echo detail >&2; exit 7"]), 2).unwrap();
    assert_eq!(output.stdout, b"ok\n");
    assert_eq!(output.stderr, b"detail\n");
    assert_eq!(output.status.code(), Some(7));
}
