use super::*;

impl Output {
    fn emit(&mut self, kind: u32, bytes: &[u8]) {
        // SAFETY: the synchronous callback has exclusive access to this Output
        // and borrows the supplied bytes only for the duration of the call.
        unsafe { emit(self.context(), kind, bytes.as_ptr().cast(), bytes.len()) };
    }
}

#[test]
fn task_order_is_independent_of_completion_order_and_buffers_are_copied() {
    let mut output = Output::default();
    for (task, bytes) in [(9, b"cached".as_slice()), (2, b"generated"), (9, b""), (0, b"first")] {
        let mut temporary = bytes.to_vec();
        unsafe { emit_object(output.context(), task, temporary.as_ptr().cast(), temporary.len()) };
        temporary.fill(0);
    }
    use bald_llvm_lto_types::{ObjectOrdinal, TaskId};
    assert_eq!(output.tasks.keys().copied().collect::<Vec<_>>(), [TaskId::REGULAR, TaskId(2), TaskId(9)]);
    let path = std::path::Path::new("out");
    assert_eq!(output.tasks.last_key_value().unwrap().0.wasm_path(path), std::path::Path::new("out9"));
    assert_eq!(ObjectOrdinal(2).macho_path(path, true), path.join("2.o"));
    assert_eq!(
        output.tasks.into_values().collect::<Vec<_>>(),
        vec![b"first".to_vec(), b"generated".to_vec(), b"cached".to_vec()]
    );
}

#[test]
fn linked_list_callbacks_write_in_order_and_surface_errors() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("linked.txt");
    let mut output =
        Output { linked: outputs::linked_file(path.to_str().unwrap().as_bytes()).unwrap(), ..Default::default() };
    for bytes in [b"one.o\n".as_slice(), b"two.o\n"] {
        output.emit(7, bytes);
    }
    output.check(0).unwrap();
    drop(output.linked.take());
    assert_eq!(std::fs::read(path).unwrap(), b"one.o\ntwo.o\n");
    output.emit(7, b"x");
    assert!(output.check(0).is_err());
}
#[test]
fn llvm_error_diagnostics_fail_the_compilation() {
    let mut output = Output::default();
    output.emit(4, b"test warning");
    output.check(0).unwrap();
    output.emit(3, b"test error");
    output.emit(3, b"another error\n");
    assert_eq!(output.check(0).unwrap_err().to_string(), "LLVM helper failed: another error\ntest error");
}

#[cfg(target_os = "linux")]
#[test]
fn linked_list_write_failure_is_reported() {
    let mut output = Output {
        linked: Some(std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap()),
        ..Default::default()
    };
    output.emit(7, b"entry\n");
    assert!(output.check(0).is_err());
}
