// Run only from the audit. Each child inherits a private directory,
// two pipes for synchronization and a known initial signal mask.
use bald_output_stage::cleanup::{self, WorkingFileGuard};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::path::Path;

unsafe extern "C" {
    fn explicit_bzero(page: *mut std::ffi::c_void, len: usize);
}

// Make Linux deliver SIGBUS at a real shared mapping, without filling a
// filesystem. Only used after the host's last checkpoint, in a fresh child.
fn fault() -> ! {
    let file = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open("unbacked").unwrap();
    // SAFETY: one page at offset zero in a private empty test file.
    // A mapped page wholly past EOF raises SIGBUS on access on Linux.
    let page = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            4096,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_SHARED,
            file.as_raw_fd(),
            0,
        )
    };
    assert!(page != libc::MAP_FAILED);
    // SAFETY: the probe asks libc for a single store within that mapping.
    // explicit_bzero keeps that store even when no code reads it.
    unsafe { explicit_bzero(page, 1) };
    panic!("store to a whole page past EOF unexpectedly succeeded");
}

fn step(tag: u8) {
    let mut out = std::io::stdout();
    out.write_all(&[tag]).unwrap();
    out.flush().unwrap();
    let mut ack = [0u8; 1];
    std::io::stdin().read_exact(&mut ack).unwrap();
    if tag == b'D' && ack[0] == b'F' {
        fault();
    }
    assert_eq!(ack[0], tag);
}

// The host sets up an isolated directory and checks both the returned path
// and the identity of every entry, including when an operation fails.
fn publish() {
    let working = Path::new(".out.bald-1729-3");
    let output = Path::new("out");
    match bald_output_stage::publish(working, output) {
        Ok(None) => println!("new"),
        Ok(Some(previous)) => {
            assert!(previous == working || previous == Path::new(".out.bald-old-1729-3"));
            println!("{}", previous.display());
        }
        Err(error) if error.kind() == std::io::ErrorKind::IsADirectory => println!("directory"),
        Err(error) => println!("error {}", error.raw_os_error().unwrap()),
    }
}

// Scan only the private directory prepared by the audit. The parent
// controls the ages and liveness of all the candidate working files.
fn sweep(mode: &str) {
    let path = std::path::PathBuf::from(std::env::args_os().nth(2).unwrap());
    if mode == "names" {
        use std::os::unix::ffi::OsStrExt;
        let working = bald_output_stage::working_path_of(&path, 2147483647).unwrap();
        let aside = bald_output_stage::aside_path_of(&path, 2147483647).unwrap();
        for entry in [working, aside] {
            std::io::stdout().write_all(entry.as_os_str().as_bytes()).unwrap();
            std::io::stdout().write_all(&[0]).unwrap();
        }
        return;
    }
    let paths = [path];
    match mode {
        "sweep" => cleanup::sweep_leftovers(&paths),
        "worker" => cleanup::start_sweep(&paths, true, false).unwrap().join().unwrap(),
        "device" => assert!(cleanup::start_sweep(&paths, true, true).is_none()),
        "parent" => assert!(cleanup::start_sweep(&paths, false, false).is_none()),
        _ => panic!("unexpected sweep mode"),
    }
}

fn main() {
    if let Some(mode) = std::env::args().nth(1) {
        if mode == "publish" {
            return publish();
        }
        return sweep(&mode);
    }
    cleanup::remove_working_files_on_interrupt();
    let pid = std::process::id().to_le_bytes();
    std::io::stdout().write_all(&pid).unwrap();
    step(b'A');
    let outer = match WorkingFileGuard::new() {
        Ok(value) => value,
        Err(error) => {
            // Injected failure of the first mask change.
            assert_eq!(error.raw_os_error(), Some(5));
            step(b'E');
            return;
        }
    };
    cleanup::remember(Path::new("current"));
    cleanup::remember(Path::new("published"));
    let inner = WorkingFileGuard::new().unwrap();
    cleanup::forget(Path::new("published"));
    step(b'B');
    drop(inner);
    step(b'C');
    // A signal queued at either checkpoint has to wait for this last file.
    cleanup::remember(Path::new("late"));
    drop(outer);
    step(b'D');
    cleanup::wait_for_active_interrupt();
}
