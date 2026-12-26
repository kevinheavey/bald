use bald_wasm_args::parse;
use std::path::{Path, PathBuf};

#[test]
fn wasm_selection_tracks_each_input_and_uses_the_final_output_default() {
    let scratch = std::env::temp_dir().join(format!("bald-wasm-input-selection-{}", std::process::id()));
    let (a, b) = (scratch.join("a"), scratch.join("b"));
    for (dir, files) in [
        (&a, &["libmixed.a", "exact", "libboth.a", "libboth.so"][..]),
        (&b, &["libmixed.so", "libboth.so", "exact"][..]),
    ] {
        std::fs::create_dir_all(dir).unwrap();
        for file in files {
            std::fs::write(dir.join(file), []).unwrap();
        }
    }
    let controls: &[(&[&str], Option<bool>)] = &[
        (&["-dn"], Some(true)),
        (&["--Bdynamic"], Some(false)),
        (&["--entry", "-Bstatic"], None),
        (&["--output=-Bdynamic"], None),
        (&["-e--"], None),
        (&[], None),
    ];
    for &(first, m1) in controls {
        for &(second, m2) in controls {
            for (output, pic) in [
                (&[][..], false),
                (&["--shared"][..], true),
                (&["--pie", "--no-pie"], false),
                (&["-r", "--shared"], true),
            ] {
                let argv: Vec<_> = ["-o", "output", "-lboth", "--start-lib", "--whole-archive"]
                    .into_iter()
                    .chain(first.iter().copied())
                    .chain(["--library", "mixed", "--end-lib", "-l:exact"])
                    .chain(second.iter().copied())
                    .chain(["--no-whole-archive", "--library=both"])
                    .chain(output.iter().copied())
                    .chain([
                        "--no-entry",
                        "-L",
                        a.to_str().unwrap(),
                        "--library-path",
                        b.to_str().unwrap(),
                        "--",
                        "-Bstatic",
                        "-lghost",
                    ])
                    .collect();
                let opts = parse(&argv, false).unwrap_or_else(|error| panic!("{argv:?}: {error}")).unwrap().0;
                let modes = [!pic, m1.unwrap_or(!pic), m1.unwrap_or(!pic), m2.or(m1).unwrap_or(!pic)];
                let both = |is_static| a.join(if is_static { "libboth.a" } else { "libboth.so" });
                assert_eq!(
                    opts.inputs,
                    [
                        (both(modes[0]), false),
                        (a.join("libmixed.a"), true),
                        (a.join("exact"), true),
                        (both(modes[3]), false),
                        (PathBuf::from("-Bstatic"), false),
                        (PathBuf::from("-lghost"), false),
                    ],
                    "{argv:?}"
                );
                assert_eq!(opts.lazy_inputs.iter().copied().collect::<Vec<_>>(), [1], "{argv:?}");
                for (i, mode) in modes.into_iter().chain([modes[3]; 2]).enumerate() {
                    assert_eq!(opts.static_inputs.contains(&i), mode, "{argv:?}");
                }
                let missed: Vec<_> = opts.library_misses.iter().map(PathBuf::as_path).collect();
                let shared = a.join("libmixed.so");
                let expected: &[&Path] = if modes[1] { &[] } else { &[shared.as_path()] };
                assert_eq!(missed, expected, "{argv:?}");
            }
        }
    }
    std::fs::remove_dir_all(scratch).unwrap();
}

/// The search stops with the last error that is printed: all of these would take minutes.
#[test]
fn missing_libraries_past_the_error_limit_are_not_searched_for() {
    let dirs: Vec<_> = (0..1_000).map(|at| format!("-L/nonexistent/{at}")).collect();
    let names: Vec<_> = (0..200_000).map(|at| format!("-lgone{at}")).collect();
    let args: Vec<_> = dirs.iter().chain(&names).map(String::as_str).chain(["--error-limit=2"]).collect();
    let error = bald_wasm_args::parse(&args, false).err().unwrap().to_string();
    let lines: Vec<_> = error.lines().collect();
    assert_eq!(lines[..2], ["cannot find library gone0", "cannot find library gone1"]);
    assert!(lines.len() == 3 && lines[2].contains("too many errors"), "{error}");
}
