//! In a file of its own: once an interrupt has begun, the process makes no change.
#![cfg(windows)]

use bald_output_restored::{Made, interrupt};
use std::sync::mpsc::channel;
use std::time::{Duration, Instant};

const CHILD: &str = "BALD_TEST_CONSOLE_EVENT";

/// One after the other: the second interrupts this process, which a thread held
/// then ends after 5 s.
#[test]
fn console_events() {
    a_console_event_ends_the_process();
    a_console_event_removes_the_files_and_holds_the_link();
}

/// Ctrl-C ends the process with the usual status, though the link goes on.
fn a_console_event_ends_the_process() {
    if std::env::var_os(CHILD).is_some() {
        let change = interrupt::Change::begin();
        // SAFETY: as Windows calls it, on a thread of its own.
        std::thread::spawn(|| unsafe { interrupt::on_console_event(0) });
        std::thread::sleep(Duration::from_millis(100));
        drop(change);
        std::thread::sleep(Duration::from_millis(200));
        let _change = interrupt::Change::begin();
        unreachable!();
    }
    let start = Instant::now();
    let mut child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "console_events"])
        .env(CHILD, "1")
        .spawn()
        .unwrap();
    assert_eq!(child.wait().unwrap().code(), Some(0xC000_013A_u32 as i32));
    // Not by the thread that was held, which waits longer.
    assert!(start.elapsed() < Duration::from_secs(5), "{:?}", start.elapsed());
}

fn a_console_event_removes_the_files_and_holds_the_link() {
    let dir = tempfile::tempdir().unwrap();
    let at = |name: &str| dir.path().join(name);
    let put = |name: &str| {
        std::fs::write(at(name), b"copy").unwrap();
        Made::at(&at(name)).unwrap()
    };
    let (_exe, kept, mapped) = (put("app.exe"), put("app.lib"), put("app.pdb"));
    kept.keep();
    std::fs::write(at("working"), b"new").unwrap();
    interrupt::remember(&at("working"));
    let file = std::fs::OpenOptions::new().read(true).write(true).open(at("app.pdb")).unwrap();
    // SAFETY: nothing else changes the file.
    let map = unsafe { memmap2::MmapMut::map_mut(&file) }.unwrap();
    drop((file, mapped));

    // A failed link does the same with a file that it still maps.
    let failed = put("app.map");
    let file = std::fs::OpenOptions::new().read(true).write(true).open(at("app.map")).unwrap();
    // SAFETY: nothing else changes the file.
    let failed_map = unsafe { memmap2::MmapMut::map_mut(&file) }.unwrap();
    drop(file);
    failed.remove();
    drop(failed_map);
    assert!(!at("app.map").exists());

    // Some user's logoff, and a shutdown: the link goes on.
    for event in [5, 6] {
        // SAFETY: as Windows calls it.
        assert_eq!(unsafe { interrupt::on_console_event(event) }, 0);
        drop(interrupt::Change::begin());
    }
    assert!(at("app.exe").exists());

    // One change is in progress, and puts its file there while the handler waits.
    let change = interrupt::Change::begin();
    let (ended, end) = channel();
    std::thread::spawn(move || {
        interrupt::clean_up();
        ended.send(()).unwrap();
    });
    std::thread::sleep(Duration::from_millis(50));
    let _late = put("app.dll");
    drop(change);
    assert_eq!(end.recv(), Ok(()));
    drop(map);
    for name in ["app.exe", "app.pdb", "app.dll", "working"] {
        assert!(!at(name).exists(), "{name}");
    }
    assert!(at("app.lib").exists());

    // The link's threads go no further, so nothing comes back.
    let (began, begin) = channel();
    std::thread::spawn(move || {
        let _change = interrupt::Change::begin();
        began.send(()).unwrap();
    });
    assert!(begin.recv_timeout(Duration::from_millis(300)).is_err());
}
