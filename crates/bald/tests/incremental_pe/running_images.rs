//! An image that another process uses, as Wine does a program it runs.

use crate::support::{assemble, link_incremental};
use bald_test_support_pe::pe::{P, pe_command};
use std::io::{BufRead as _, BufReader, Read as _};
use std::path::Path;
use std::process::{Child, Command, Stdio};

/// Another process that holds `file` until it is killed.
struct Holder(Child);

impl Holder {
    fn new(how: &str, file: &Path) -> Self {
        let script =
            format!("import mmap,sys,time\nf=open(sys.argv[1],'rb')\n{how}\nprint(flush=True)\ntime.sleep(600)");
        let mut child = Command::new("python3").args(["-c", &script]).arg(file).stdout(Stdio::piped()).spawn().unwrap();
        assert_eq!(BufReader::new(child.stdout.take().unwrap()).read_line(&mut String::new()).unwrap(), 1);
        Self(child)
    }
}

impl Drop for Holder {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn link(t: &P, value: u32) -> String {
    assemble(t, "entry", &format!(".globl entry\nentry: mov ${value}, %eax\nret\n"));
    link_incremental(t, &["entry.obj"])
}

/// Wine maps what is page-aligned in the file, and would run the new code.
#[test]
fn an_image_that_is_mapped_is_replaced_and_not_patched() {
    let Some(t) = P::with_tools() else { return };
    link(&t, 1);
    assert!(link(&t, 2).contains("patch-link"));
    let image = t.path("app.exe");
    let mut used = std::fs::File::open(&image).unwrap();
    let before = std::fs::read(&image).unwrap();
    if bald_output_stage::staging::check_unused(&std::fs::File::open(t.path("entry.obj")).unwrap()).is_err() {
        eprintln!("skipping: no leases on this file system");
        return;
    }
    let holder = Holder::new("m=mmap.mmap(f.fileno(),0,mmap.MAP_PRIVATE,mmap.PROT_READ); f.close()", &image);
    let log = link(&t, 3);
    assert!(!log.contains("patch-link") && log.contains("another process has the output mapped"), "{log}");
    let mut now = Vec::new();
    used.read_to_end(&mut now).unwrap();
    assert!(now == before, "the image changed under its user");
    // It has the old file, not the output.
    let log = link(&t, 4);
    assert!(log.contains("patch-link"), "{log}");
    drop(holder);
}

/// An indexer, a backup or a Wine server that has not let go of an ended
/// program refuses a lease, and is not harmed by a patch.
#[test]
fn an_image_that_is_only_open_is_patched() {
    let Some(t) = P::with_tools() else { return };
    link(&t, 1);
    let holder = Holder::new("", &t.path("app.exe"));
    let log = link(&t, 2);
    assert!(log.contains("patch-link"), "{log}");
    drop(holder);
}

/// Edit, run, relink.
#[test]
fn an_image_that_has_just_run_is_patched() {
    let Some(t) = P::with_tools() else { return };
    link(&t, 1);
    for value in 2..12 {
        let Some(mut run) = pe_command(&t.path("app.exe")) else { return };
        assert_eq!(run.status().unwrap().code(), Some(value - 1));
        let log = link(&t, value.cast_unsigned());
        assert!(log.contains("patch-link"), "run {value}: {log}");
    }
}
