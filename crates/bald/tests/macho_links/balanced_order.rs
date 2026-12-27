use crate::dylib_link_fixture::{ARCHES, DylibLinks};
use bald_test_support_macho::lld_pairs::Image;
use std::fs;

fn trace(first: &str, second: &str) -> String {
    format!(":ir\n:temporal_prof_traces\n1\n1\n1\n{first}, {second}\n\nhot_a\n0\n1\n1\n\nhot_b\n0\n1\n1\n")
}

#[test]
fn temporal_profiles_reorder_live_functions_and_respect_pinned_atoms() {
    let Some(t) = DylibLinks::with_tools() else { return };
    let profile = t.path("startup.txt");
    let path = profile.to_str().unwrap();
    let flags = ["--bp-startup-sort=function", "--irpgo-profile", path];
    let pinned = t.path("pinned");
    fs::write(&pinned, "_cold_b\n").unwrap();
    for arch in ARCHES {
        let object = t.cc(arch, ".text\n.globl _cold_a, _hot_a, _cold_b, _hot_b\n_cold_a: ret\n_hot_a: ret\n_cold_b: ret\n_hot_b: ret\n.subsections_via_symbols\n");
        let link = |args: &[&str], cached| Image::read(&t.link(arch, &[&object], args, false, cached)).symbols();
        for (first, second) in [("hot_a", "hot_b"), ("hot_b", "hot_a")] {
            fs::write(&profile, trace(first, second)).unwrap();
            let a = format!("_{first}");
            let b = format!("_{second}");
            for cached in [true, false] {
                let symbols = link(&flags, cached);
                assert!(symbols[&a] < symbols[&b] && symbols[&b] < symbols["_cold_a"], "{symbols:?}");
            }
        }
        let report = t.path("symbol-order");
        let symbols = link(
            &[
                "--irpgo-profile-sort",
                path,
                "-order_file",
                pinned.to_str().unwrap(),
                "--no-call-graph-profile-sort",
                "--print-symbol-order",
                report.to_str().unwrap(),
            ],
            false,
        );
        assert!(symbols["_cold_b"] < symbols["_hot_b"] && symbols["_hot_b"] < symbols["_hot_a"]);
        assert_eq!(fs::read_to_string(report).unwrap(), "_hot_b\n_hot_a\n");
        let symbols = link(&["--irpgo-profile-sort=missing", "--bp-startup-sort=none"], false);
        assert!(symbols["_cold_a"] < symbols["_hot_a"]);
    }
}

#[test]
fn compression_groups_similar_code_and_data_independently() {
    let Some(t) = DylibLinks::with_tools() else { return };
    let mut source = String::new();
    for (kind, directive) in [("f", ".text"), ("d", ".data")] {
        source.push_str(directive);
        for i in 0..64 {
            source.push_str(&format!("\n.globl _{kind}{i}\n_{kind}{i}: .fill 64, 1, {}\n", i % 4));
        }
    }
    source.push_str(".subsections_via_symbols\n");
    let object = t.cc("arm64", &source);
    for (option, code, data) in [
        ("--bp-compression-sort=function", true, false),
        ("--bp-compression-sort=data", false, true),
        ("--compression-sort=both", true, true),
        ("--bp-compression-sort-section=__TEXT__te?t", true, false),
        ("--bp-compression-sort-section=__DATA*", false, true),
    ] {
        let symbols = Image::read(&t.link("arm64", &[&object], &[option], false, false)).symbols();
        for (kind, grouped) in [("f", code), ("d", data)] {
            let mut order: Vec<_> = (0..64).collect();
            order.sort_by_key(|i| symbols[&format!("_{kind}{i}")]);
            if grouped {
                assert!(
                    order.chunks(16).all(|chunk| chunk.iter().all(|i| i % 4 == chunk[0] % 4)),
                    "{option}: {order:?}"
                );
            } else {
                assert!(order.into_iter().eq(0..64));
            }
        }
    }
}

/// The native command line can name the profile before selecting Mach-O.
/// Only the final request should open a file, regardless of flag order.
#[test]
fn native_driver_defers_profile_selection_until_the_target_is_known() {
    use bald_test_support_base::bald_executable;
    use bald_test_support_drivers::uncached_in;
    use bald_test_support_macho::macho::assert_success;

    let Some(t) = DylibLinks::with_tools() else { return };
    let object = t.cc("arm64", ".text\n.globl _hot_a, _hot_b\n_hot_a: ret\n_hot_b: ret\n.subsections_via_symbols\n");
    let path = t.path("startup.txt");
    fs::write(&path, trace("hot_b", "hot_a")).unwrap();
    let link = || {
        uncached_in(bald_executable(), path.parent().unwrap())
            .args(["--bp-startup-sort=function", "--irpgo-profile=unused", "-arch", "arm64", "-dylib"])
            .args(["-platform_version", "macos", "11", "11", "--irpgo-profile=startup.txt"])
            .args(["--bp-compression-sort-startup-functions", "-o", "sorted.dylib"])
            .arg(&object)
            .output()
            .unwrap()
    };
    assert_success(&link(), "mixed option order");
    let symbols = Image::read(&t.path("sorted.dylib")).symbols();
    assert!(symbols["_hot_b"] < symbols["_hot_a"]);
    fs::write(&path, "not a temporal profile").unwrap();
    let failed = link();
    let error = String::from_utf8_lossy(&failed.stderr);
    assert!(
        !failed.status.success() && error.contains("startup.txt") && error.contains("invalid temporal profile"),
        "{error}"
    );
}

#[test]
fn dead_atoms_do_not_enter_the_profile_order() {
    let Some(t) = DylibLinks::with_tools() else { return };
    let object = t.cc("arm64", ".text\n.globl _keep\n_keep: ret\n_hot_a: ret\n_hot_b: ret\n.subsections_via_symbols\n");
    let path = t.path("startup.txt");
    fs::write(&path, trace("hot_b", "hot_a")).unwrap();
    let report = t.path("order");
    let flags = [
        "-dead_strip",
        "--bp-startup-sort=function",
        "--irpgo-profile",
        path.to_str().unwrap(),
        "--print-symbol-order",
        report.to_str().unwrap(),
    ];
    let image = Image::read(&t.link("arm64", &[&object], &flags, false, false));
    assert!(image.has("_keep") && !image.has("_hot_a") && !image.has("_hot_b"));
    assert!(fs::read(report).unwrap().is_empty());
}

#[test]
fn compression_groups_resolve_globs_before_ordering_by_layout_priority() {
    let Some(t) = DylibLinks::with_tools() else { return };
    let object = t.cc("arm64", ".text\n.globl _f, _d\n_f: ret\n.data\n_d: .quad 7\n.subsections_via_symbols\n");
    let report = t.path("groups");
    for (code, expected) in [
        ("--bp-compression-sort-section=__TEXT*=9", ["_f", "_d"]),
        ("--bp-compression-sort-section=__TEXT*=9=1", ["_d", "_f"]),
    ] {
        let options = [
            code,
            "--bp-compression-sort-section=__DATA*=5",
            "--bp-compression-sort-section=__TEXT__text=2",
            "--call-graph-profile-sort",
            "--no-call-graph-profile-sort",
            "--print-symbol-order",
            report.to_str().unwrap(),
        ];
        t.link("arm64", &[&object], &options, false, false);
        // ARM64 assemblers can also emit local ltmp labels at each section start.
        let names = fs::read_to_string(&report).unwrap();
        assert_eq!(names.lines().filter(|name| name.starts_with('_')).collect::<Vec<_>>(), expected);
    }
}

#[test]
fn startup_relinks_patch_code_and_repartition_on_trace_change() {
    use bald_test_support_base::bald_executable;
    use bald_test_support_verdict::Verdict;
    use std::ffi::OsStr;
    let Some(t) = DylibLinks::with_tools() else { return };
    let profile = t.path("trace");
    for arch in ARCHES {
        let source =
            |n| format!(".text\n.globl _hot_a, _hot_b\n_hot_a: .long {n}\n_hot_b: .long 2\n.subsections_via_symbols\n");
        let obj = t.cc_named(arch, "startup", &source(1));
        let output = t.path("test.dylib");
        let link = |expected| {
            let args = [
                "--stats",
                "--incremental",
                "-arch",
                arch,
                "-platform_version",
                "macos",
                "11",
                "11",
                "-dylib",
                "-no_deduplicate",
                "--bp-startup-sort=function",
                "--irpgo-profile",
            ];
            let mut args = args.iter().map(OsStr::new).collect::<Vec<_>>();
            args.extend([profile.as_os_str(), obj.as_os_str(), OsStr::new("-o"), output.as_os_str()]);
            let result = t.run(&bald_executable(), &args, true);
            let log = String::from_utf8_lossy(&result.stderr);
            assert!(result.status.success(), "{log}");
            assert_eq!(Verdict::reported(&log), expected, "{arch}: {log}");
            Image::read(&output)
        };
        fs::write(&profile, trace("hot_b", "hot_a")).unwrap();
        let before = link(Verdict::Full);
        assert!(before.value("_hot_b") < before.value("_hot_a"));
        link(Verdict::Null);
        t.cc_named(arch, "startup", &source(3));
        let after = link(Verdict::Patch);
        assert_eq!(after.u32(after.value("_hot_a")), 3);
        assert_eq!(after.symbols(), before.symbols());
        fs::write(&profile, trace("hot_a", "hot_b")).unwrap();
        let reordered = link(Verdict::Full);
        assert!(reordered.value("_hot_a") < reordered.value("_hot_b"));
    }
}

#[test]
fn compression_relinks_guard_only_the_selected_sections() {
    use bald_test_support_base::bald_executable;
    use bald_test_support_verdict::Verdict;
    use std::ffi::OsStr;
    let Some(t) = DylibLinks::with_tools() else { return };
    let path = t.path("sorted.dylib");
    for option in ["--bp-compression-sort=data", "--bp-compression-sort-section=__DATA*"] {
        let link = |code, data, expected| {
            let obj = t.cc_named("arm64","sample",&format!(".text\n.globl _fun\n_fun: .long {code}\n.data\n.globl _datum\n_datum: .long {data}\n.subsections_via_symbols\n"));
            let args = [
                "--stats",
                "--incremental",
                "-arch",
                "arm64",
                "-dylib",
                "-no_deduplicate",
                "-platform_version",
                "macos",
                "11",
                "11",
                option,
            ];
            let mut args = args.iter().map(OsStr::new).collect::<Vec<_>>();
            args.extend([obj.as_os_str(), OsStr::new("-o"), path.as_os_str()]);
            let result = t.run(&bald_executable(), &args, true);
            let log = String::from_utf8_lossy(&result.stderr);
            assert!(result.status.success(), "{log}");
            assert_eq!(Verdict::reported(&log), expected, "{option}: {log}");
            let image = Image::read(&path);
            assert_eq!(image.u32(image.value("_fun")), code);
            assert_eq!(image.u32(image.value("_datum")), data);
        };
        link(1, 2, Verdict::Full);
        link(3, 2, Verdict::Patch);
        link(3, 4, Verdict::Full);
    }
}
