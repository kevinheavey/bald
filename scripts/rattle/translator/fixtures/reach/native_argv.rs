//! The loader can shift argv while the kernel's cmdline retains its
//! original prefix. Keep all names as Unix bytes, including argv[0].
use bald_native_argv::proc_cmdline_is_argv;
use std::os::unix::ffi::OsStrExt;

fn main() {
    let mut args = std::env::args_os();
    let program = args.next().unwrap();
    let mode = args.next().unwrap();
    let supplied = args.next().unwrap();
    assert_eq!(program.as_bytes(), supplied.as_bytes());
    let name = program.as_bytes();
    assert!(proc_cmdline_is_argv(name));
    let mut record = name.to_vec();
    record.extend_from_slice(b"\0argument\0\xff\0");
    assert!(proc_cmdline_is_argv(&record));
    let mut other = vec![b'!'];
    other.extend_from_slice(&record);
    assert!(!proc_cmdline_is_argv(&other));
    assert_eq!(proc_cmdline_is_argv(b""), name.is_empty());
    assert_eq!(proc_cmdline_is_argv(b"\0after\0"), name.is_empty());
    if !name.is_empty() {
        assert!(!proc_cmdline_is_argv(&name[..name.len() - 1]));
    }
    let raw = std::fs::read("/proc/self/cmdline").unwrap();
    let direct = mode.as_bytes() == b"direct";
    assert!(direct || mode.as_bytes() == b"loader");
    assert_eq!(proc_cmdline_is_argv(&raw), direct);
    println!("argv bytes={} proc={direct}", name.len());
}
