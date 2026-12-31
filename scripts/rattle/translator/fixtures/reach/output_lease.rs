//! Run in a private tmpfs directory controlled by audit/output_lease.py.
use bald_output_lease::ReadLease;
use std::fs::File;
use std::io::{self, Write};

fn wait(stage: &str) {
    println!("{}", stage);
    io::stdout().flush().unwrap();
    let mut message = String::new();
    io::stdin().read_line(&mut message).unwrap();
    assert_eq!(message.as_str(), "go\n");
}

fn busy(source: &File) {
    let Err(error) = ReadLease::acquire(source) else {
        panic!("granted a lease with a writable handle or mapping");
    };
    assert_eq!(error.raw_os_error(), Some(11));
    assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
}

fn main() {
    let status = File::open("/proc/self/status").unwrap();
    assert!(matches!(ReadLease::acquire(&status), Err(e) if e.kind() == io::ErrorKind::Unsupported));
    drop(status);
    let source = File::open("primary").unwrap();
    let first = ReadLease::acquire(&source).unwrap();
    wait("link");
    assert!(first.finish());

    let target = ReadLease::acquire(&source).unwrap();
    let other = File::open("other").unwrap();
    let independent = ReadLease::acquire(&other).unwrap();
    wait("break");
    assert!(!target.finish());
    assert!(independent.finish());

    wait("writer");
    busy(&source);
    wait("map");
    busy(&source);
    wait("unmap");
    assert!(ReadLease::acquire(&source).unwrap().finish());
    let unfinished = ReadLease::acquire(&source).unwrap();
    drop(unfinished);
    wait("drop");
    println!("complete");
}
