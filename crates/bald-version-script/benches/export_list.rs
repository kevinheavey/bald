//! Time parsing and indexing a mapped rustc-style export list. Pass the
//! number of names and iterations. One iteration measures a fresh process.
use bald_script_bytes::ScriptText;
use bald_version_script::VersionScript;
use std::{hint::black_box, io::Write, time::Instant};

fn main() {
    let mut args = std::env::args().skip(1).filter(|arg| arg != "--bench");
    let count: usize = args.next().map_or(120_000, |s| s.parse().unwrap());
    let iterations: usize = args.next().map_or(9, |s| s.parse().unwrap());
    assert!(count > 0 && iterations > 0);
    let file = tempfile::NamedTempFile::new().unwrap();
    let name = |i: usize| format!("_RNvMs{i}_NtCs{i:08}_5crate4name");
    {
        let mut out = std::io::BufWriter::new(file.as_file());
        writeln!(out, "{{ global:").unwrap();
        for i in 0..count {
            writeln!(out, "{};", name(i)).unwrap();
        }
        writeln!(out, "local: *; }};").unwrap();
        out.flush().unwrap();
    }
    let mut times = Vec::with_capacity(iterations);
    for _ in 0..iterations {
        let bytes = ScriptText::read(file.path()).unwrap();
        assert!(bytes.keep().is_some(), "increase the count to reach the mapping threshold");
        let start = Instant::now();
        let script = VersionScript::check_syntax_owned(black_box(bytes), true).unwrap().into_script(true).unwrap();
        times.push(start.elapsed().as_nanos());
        assert_eq!(script.global_count(0), count);
        for i in [0, count / 2, count - 1] {
            assert_eq!(script.exact_global(0, i).unwrap().0, name(i).as_bytes());
        }
    }
    let first = times[0];
    times.sort_unstable();
    println!("names={count} first_ns={first} median_ns={}", times[iterations / 2]);
}
