//! A worker ends with its link, and not with the link's thread that started it.

#[cfg(target_os = "linux")]
fn main() {
    use std::io::{Read as _, Write as _};
    use std::process::{Command, Stdio};
    if std::env::args().any(|arg| arg == "--list") {
        if !std::env::args().any(|arg| arg == "--ignored") {
            println!("main: test");
        }
        return;
    }
    const ROLE: &str = "BALD_TEST_LTO_SESSION_ROLE";
    let start = |role: &str| {
        let mut command = Command::new(std::env::current_exe().unwrap());
        command.env(ROLE, role);
        command
    };
    match std::env::var(ROLE).as_deref() {
        Ok("worker") => {
            bald_lto_process::session::end_with_link();
            std::io::stdout().write_all(b"\n").unwrap();
            loop {
                std::thread::park();
            }
        }
        Ok("link") => {
            let mut command = start("worker");
            command.stdout(Stdio::piped());
            let mut worker = std::thread::spawn(move || {
                let mut worker = command.spawn().unwrap();
                worker.stdout.as_mut().unwrap().read_exact(&mut [0]).unwrap();
                worker
            })
            .join()
            .unwrap();
            // The thread that started the worker is gone; let its signal arrive.
            std::thread::sleep(std::time::Duration::from_millis(100));
            assert!(worker.try_wait().unwrap().is_none(), "the worker ended with a thread of its link");
            std::io::stdout().write_all(b"\n").unwrap();
            loop {
                std::thread::park();
            }
        }
        _ => {}
    }
    // The worker inherits standard error, so its end is the end of this pipe.
    let mut link = start("link").stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let ready = link.stdout.as_mut().unwrap().read_exact(&mut [0]);
    link.kill().unwrap();
    link.wait().unwrap();
    let mut errors = String::new();
    link.stderr.take().unwrap().read_to_string(&mut errors).unwrap();
    assert!(ready.is_ok() && errors.is_empty(), "{errors}");
}

#[cfg(not(target_os = "linux"))]
fn main() {}
