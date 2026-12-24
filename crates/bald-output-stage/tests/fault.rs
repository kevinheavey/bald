#![cfg(target_os = "linux")]

/// A file another process cuts short while this one has it mapped.
#[test]
#[ignore = "run by a_fault_on_a_mapped_file_names_it, and ends the process"]
fn fault() {
    bald_output_stage::cleanup::remove_working_files_on_interrupt();
    let file = std::fs::File::options().read(true).write(true).open("file").unwrap();
    // SAFETY: a mapping of a file only this test has; the fault is what it is for.
    unsafe {
        if std::path::Path::new("written").exists() {
            let mut map = memmap2::MmapMut::map_mut(&file).unwrap();
            file.set_len(0).unwrap();
            map.as_mut_ptr().write_volatile(1);
        } else {
            let map = memmap2::Mmap::map(&file).unwrap();
            file.set_len(0).unwrap();
            map.as_ptr().read_volatile();
        }
    }
}

#[test]
fn a_fault_on_a_mapped_file_names_it() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().canonicalize().unwrap().join("file");
    let input = format!("{}: another process cut the file short while the link was reading it", input.display());
    for message in [&*input, "cannot write an output file: its file system had no room, or failed"] {
        std::fs::write(dir.path().join("file"), [1; 100]).unwrap();
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "fault", "--ignored", "--nocapture", "--test-threads=1"])
            .current_dir(dir.path())
            .output()
            .unwrap();
        let errors = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{errors}");
        assert_eq!(errors, format!("bald: error[environment]: {message}\n"));
        std::fs::write(dir.path().join("written"), "").unwrap();
    }
}
