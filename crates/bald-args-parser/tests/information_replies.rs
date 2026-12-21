use bald_args_parser::information::{Reply, coff_version_requested, render_request};
use bald_args_state::PrintRequest;
use bald_driver_options::Driver;

#[test]
fn version_recovery_needs_a_visible_coff_switch() {
    let requested = |words: &[&str]| coff_version_requested(words, Driver::Coff);
    assert!(requested(&["--VeRsIoN"]));
    assert!(!requested(&["--lto-library", "--version"]));
    assert!(!requested(&["--", "--version"]));
    assert!(requested(&["--lto-library", "--", "--version"]));
    assert!(!coff_version_requested(&["--version"], Driver::Mingw));
}

fn render(request: PrintRequest, driver: Driver) -> String {
    let name = match request {
        PrintRequest::Version => "version",
        PrintRequest::Help => "help",
        PrintRequest::DetailedHelp => "detailed",
        PrintRequest::TargetHelp => "targets",
        PrintRequest::OutputFormat => "format",
        PrintRequest::Sysroot(path) => return format!("{driver:?} {}", path.display()),
    };
    format!("{driver:?} {name}")
}

#[test]
fn only_visible_help_overrides_a_coff_version_reply() {
    let version = || Reply::Coff(PrintRequest::Version);
    for flag in ["/?", "-??", "/HeLp", "--HELP"] {
        let words = ["--version", flag];
        assert_eq!(render_request(&words, Driver::Coff, version(), false, render).unwrap(), "Coff help");
        let hidden = ["--lto-library", flag, "--", flag];
        assert_eq!(render_request(&hidden, Driver::Coff, version(), false, render).unwrap(), "Coff version");
    }
    let words = ["/?", "/errorlimit:bad"];
    let driver = Reply::Driver(PrintRequest::Version);
    assert_eq!(render_request(&words, Driver::Elf, driver, false, render).unwrap(), "Elf version");
    let root = Reply::Coff(PrintRequest::Sysroot("sdk".into()));
    assert_eq!(render_request(&words, Driver::Elf, root, false, render).unwrap(), "Coff sdk");
    let targets = Reply::Coff(PrintRequest::TargetHelp);
    assert_eq!(render_request(&words, Driver::Elf, targets, false, render).unwrap(), "Coff targets");
}

#[test]
fn only_the_winning_limit_can_reject_a_rendered_reply() {
    let words =
        ["/errorlimit:bad", "-?ErrorLimit:-2147483648", "--lto-library", "/errorlimit:bad", "--", "/errorlimit:"];
    let reply = Reply::Coff(PrintRequest::DetailedHelp);
    assert_eq!(render_request(&words, Driver::Coff, reply, false, render).unwrap(), "Coff detailed");

    let bad = ["/errorlimit:1", "/?", "-?ErRoRLiMiT:2147483648", "--", "/errorlimit:2"];
    let mut calls = Vec::new();
    let version = Reply::Coff(PrintRequest::Version);
    let error = render_request(&bad, Driver::Coff, version, false, |request, driver| {
        calls.push(render(request, driver));
        String::new()
    })
    .unwrap_err();
    assert_eq!(calls, ["Coff help"]);
    assert_eq!(error.to_string(), "-?ErRoRLiMiT: number expected, but got 2147483648");
}
