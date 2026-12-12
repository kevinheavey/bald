//! Shared controls against a plain link, frontend and response-file
//! equivalence, reuse through a named cache, and report destinations that
//! alias inputs or the main output.

use std::ffi::OsString;
use std::path::Path;

use bald_test_support_cli_audit_oracle::repr::{py_bool, py_list};
use bald_test_support_cli_audit_oracle::text::contains;
use bald_test_support_cli_audit_runner::{
    Args, FRONTENDS, SENTINEL, Task, joined, read_bytes, remove, transport, write,
};

fn allowed_after_rejection(driver: &str, image: Option<&[u8]>) -> bool {
    // Wasm preserves the existing output; the native drivers may delete it.
    match image {
        Some(image) => image == SENTINEL,
        None => driver != "wasm",
    }
}

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let driver = task.driver;
    let out = root.join("linked-output");
    let mut base = Args::default().args(&driver.flags).arg(obj);
    base = if driver.name == "coff" { base.arg(joined("/out:", &out)) } else { base.arg("-o").arg(&out) };
    let baseline = task.invoke(task.bald("standalone", false).args(&base.0), root, false);
    if baseline.failed() {
        return Err(format!("{} baseline fixture failed: {}", driver.name, String::from_utf8_lossy(&baseline.stderr)));
    }
    let expected = read_bytes(&out);
    // Exercise shared controls, flagging unsupported controls for design review.
    let variants: [&[&str]; 11] = [
        &[],
        &["--threads=1"],
        &["--threads=2"],
        &["--no-threads"],
        &["--stats"],
        &["--perf"],
        &["--cache=0"],
        &["--threads=1", "--threads=2"],
        &["--threads=2", "--threads=1"],
        &["--time-trace"],
        &["--dependency-file=dependencies.d"],
    ];
    for flags in variants {
        let mut profiles = Vec::new();
        let mut last = None;
        for (frontend, response) in FRONTENDS {
            write(&out, SENTINEL);
            let p = task.invoke(task.bald(frontend, false).args(&base.0).args(flags), root, response);
            let case = format!("{}/{frontend}/{}", py_list(flags), transport(response));
            task.health(&case, &p);
            task.check(p.ok(), "shared-control-symmetry", &case, &p, "");
            if p.ok() {
                task.check(read_bytes(&out) == expected, "observability-preserves-image", &case, &p, "");
            }
            profiles.push(p.profile());
            last = Some(p);
        }
        if let Some(last) = last {
            task.check(
                profiles.iter().all(|profile| *profile == profiles[0]),
                "frontend-response-equivalence",
                &py_list(flags),
                &last,
                &py_list(&profiles),
            );
        }
    }
    for (frontend, response) in FRONTENDS {
        let cache = root.join(format!("{frontend}-{}.cache", py_bool(response)));
        remove(&out);
        let mut warm_expected = None;
        for attempt in 0..2 {
            let command = task.bald(frontend, true).args(&base.0).arg("--stats").arg(joined("--cache=", &cache));
            let p = task.invoke(command, root, response);
            let case = format!("cache-{attempt}/{frontend}/{}", transport(response));
            task.health(&case, &p);
            let image = read_bytes(&out);
            if attempt == 0 {
                warm_expected.clone_from(&image);
            }
            let preserved = p.ok() && image.as_ref().is_some_and(|image| !image.is_empty()) && image == warm_expected;
            task.check(preserved, "incremental-link-preserves-image", &case, &p, "");
            task.check(
                contains(&p.stderr, b"null-link:") == (attempt == 1),
                "incremental-link-reuses-output",
                &case,
                &p,
                "",
            );
        }
        remove(&out);
        let command = task.bald(frontend, true).args(&base.0).args(["--stats", "--cache=0"]);
        let p = task.invoke(command, root, response);
        let case = format!("cache-disabled/{frontend}/{}", transport(response));
        task.health(&case, &p);
        task.check(
            p.ok() && read_bytes(&out) == warm_expected && !contains(&p.stderr, b"null-link:"),
            "explicit-cache-disable-preserves-incremental-layout",
            &case,
            &p,
            "",
        );
    }
    // Destination validation must protect inputs and reject reports that
    // would be published at the main image's destination.
    let map_option = match driver.name {
        "macho" => "-map",
        "coff" => "/lldmap:",
        _ => "--Map=",
    };
    let before = read_bytes(obj).ok_or("the fixture object is missing")?;
    for destination in ["--dependency-file=", "--time-trace=", "--reproduce=", map_option] {
        for path in [obj.to_path_buf(), out.clone(), root.join("missing-parent").join("report")] {
            for (frontend, response) in FRONTENDS {
                write(&out, SENTINEL);
                let option: Vec<OsString> = if destination == "-map" {
                    vec![destination.into(), path.clone().into()]
                } else {
                    vec![joined(destination, &path)]
                };
                let p = task.invoke(task.bald(frontend, false).args(&base.0).args(option), root, response);
                let name = path.file_name().unwrap_or_default().to_string_lossy();
                let case = format!(
                    "{} -> {name}/{frontend}/{}",
                    destination.trim_end_matches(['=', ':']),
                    transport(response)
                );
                task.health(&case, &p);
                task.check(p.failed(), "unsafe-report-is-rejected", &case, &p, "");
                let input = read_bytes(obj);
                task.check(input.as_deref() == Some(&before[..]), "report-preserves-input", &case, &p, "");
                task.check(
                    allowed_after_rejection(driver.name, read_bytes(&out).as_deref()),
                    "rejected-report-does-not-publish-image",
                    &case,
                    &p,
                    "",
                );
                if input.as_deref() != Some(&before[..]) {
                    write(obj, &before);
                }
            }
        }
    }
    Ok(())
}
