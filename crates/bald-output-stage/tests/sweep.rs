use bald_output_stage::cleanup::sweep_leftovers;
use std::path::Path;

/// The pid of a process that has exited.
fn dead_pid() -> u32 {
    let mut child = if cfg!(windows) {
        std::process::Command::new("cmd").args(["/c", "exit"]).spawn()
    } else {
        std::process::Command::new("true").spawn()
    }
    .unwrap();
    let pid = child.id();
    child.wait().unwrap();
    pid
}

#[test]
fn sweeping_removes_only_dead_links_leftovers() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("out.exe");
    std::fs::write(&path, b"current").unwrap();
    let (dead, live) = (dead_pid(), std::process::id());
    let name = |suffix: String| directory.path().join(format!(".out.exe.bald-{suffix}"));
    let write_old = |path: &Path, bytes: &[u8]| {
        std::fs::write(path, bytes).unwrap();
        let hour_ago = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
        std::fs::File::options().write(true).open(path).unwrap().set_modified(hour_ago).unwrap();
    };
    // A dead link's leftover written moments ago may belong to a live link
    // in another pid namespace: it is kept until it goes stale.
    std::fs::write(name(dead.to_string()), b"torn").unwrap();
    sweep_leftovers(std::slice::from_ref(&path));
    assert!(name(dead.to_string()).exists());

    write_old(&name(dead.to_string()), b"torn");
    write_old(&name(format!("old-{dead}")), b"previous");
    write_old(&name(live.to_string()), b"ours");
    sweep_leftovers(std::slice::from_ref(&path));
    assert!(!name(dead.to_string()).exists());
    // The output exists, so a dead link's previous output is dropped.
    assert!(!name(format!("old-{dead}")).exists());
    assert!(name(live.to_string()).exists());
    assert_eq!(std::fs::read(&path).unwrap(), b"current");

    // Killed mid-publish: the previous output goes back to its path.
    std::fs::remove_file(&path).unwrap();
    write_old(&name(format!("old-{dead}")), b"previous");
    sweep_leftovers(std::slice::from_ref(&path));
    assert_eq!(std::fs::read(&path).unwrap(), b"previous");
}
