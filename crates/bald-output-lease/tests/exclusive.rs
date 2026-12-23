#![cfg(target_os = "linux")]
use std::fs::File;
use std::sync::atomic::{AtomicBool, Ordering};

/// The kernel signals the holder of a lease that an open breaks. The
/// signal's default action would end this process.
#[test]
fn opening_a_file_while_it_is_checked_does_not_end_the_process() {
    let file = tempfile::NamedTempFile::new().unwrap();
    let checked = File::options().read(true).write(true).open(file.path()).unwrap();
    let path = file.into_temp_path();
    let done = AtomicBool::new(false);
    let mut refused = 0;
    std::thread::scope(|scope| {
        scope.spawn(|| {
            while !done.load(Ordering::Relaxed) {
                drop(File::open(&path).unwrap());
            }
        });
        for _ in 0..20_000 {
            refused += u32::from(bald_output_lease::check_exclusive(&checked).is_err());
        }
        done.store(true, Ordering::Relaxed);
    });
    assert_ne!(refused, 0, "the other thread never had the file open");
    bald_output_lease::check_exclusive(&checked).unwrap();
}
