//! What Bald makes of an LTO plugin's diagnostics before reporting them.
#![forbid(unsafe_code)]

pub mod cached;

// Only a dedicated worker (one link per process) installs this collector.
// LLVM can report diagnostics on its backend threads, which cannot reach
// the calling thread's plugin context. Local plugins still print directly.
static WARNINGS: bald_par::Mutex<Option<Vec<String>>> = bald_par::Mutex::new(None);

pub fn warn(text: String) {
    cached::note(&text);
    if let Some(text) = WARNINGS.with(|slot| {
        if let Some(warnings) = slot {
            warnings.push(text);
            None
        } else {
            Some(text)
        }
    }) {
        eprintln!("bald: warning: {text}");
    }
}

/// Keep warnings for the parent link's diagnostic policy and replay cache.
pub struct WorkerWarnings(());

impl WorkerWarnings {
    pub fn start() -> Self {
        WARNINGS.with(|slot| {
            assert!(slot.is_none());
            *slot = Some(Vec::new());
        });
        Self(())
    }

    pub fn take(&self) -> Vec<String> {
        WARNINGS.with(|slot| std::mem::take(slot.as_mut().expect("active LTO worker")))
    }
}

/// An error can end the worker before it returns its diagnostics.
pub fn flush_warnings() {
    print_warnings(WARNINGS.with(Option::take));
}

fn print_warnings(pending: Option<Vec<String>>) {
    for text in pending.into_iter().flatten() {
        eprintln!("bald: warning: {text}");
    }
}

impl Drop for WorkerWarnings {
    fn drop(&mut self) {
        flush_warnings();
    }
}

/// Report an error the plugin does not expect to continue after.
pub fn fatal(text: &str) -> ! {
    cached::forget();
    // The message may come from one of several plugin threads. Holding the
    // lock keeps another's from ending the process before these are printed.
    #[cfg(unix)]
    WARNINGS.with(|slot| -> ! {
        print_warnings(slot.take());
        eprintln!("bald: error: {text}");
        bald_process_lifetime::unix::abandon(1)
    });
    #[cfg(not(unix))]
    {
        flush_warnings();
        eprintln!("bald: error: {text}");
        std::process::exit(1);
    }
}

/// `text` as Bald reports it, or `None` for a message that is not worth
/// reporting. `input` is the file the plugin is reading, if it is.
pub fn explain(text: String, input: Option<String>) -> Option<String> {
    if text.contains("Linking two modules of different target triples") && arm_variants(&text) {
        // Arm and Thumb code of different architecture versions links fine;
        // LLVM's IR mover warns because the triples' subarchitectures differ
        // (LLD #137219: an error under --fatal-warnings).
        return None;
    }
    if text.contains("'ProfileSummary': IDs have conflicting values") {
        // LLD #148805: the module-flag wording reads like an internal error.
        return Some(format!(
            "{text}\nnote: the modules were compiled with different profile data (-fprofile-use); \
             rebuild them with the same profile"
        ));
    }
    Some(match input {
        Some(input) if !text.contains(&input) => format!("{input}: {text}"),
        Some(_) | None => text,
    })
}

/// Whether the two triples the IR mover quotes (`'a.o' is 'T1' whereas
/// 'b.o' is 'T2'`) are Arm or Thumb variants of one target, with the same
/// byte order, vendor, OS and environment.
fn arm_variants(text: &str) -> bool {
    let quoted: Vec<&str> = text.split('\'').skip(1).step_by(2).collect();
    let [_, first, _, second] = quoted[..] else {
        return false;
    };
    match (arm_target(first), arm_target(second)) {
        (Some(first), Some(second)) => first == second,
        _ => false,
    }
}

/// The byte order and the rest of an Arm or Thumb triple, after its
/// architecture: `thumbv7-unknown-linux-android26` gives
/// `(false, "unknown-linux-android26")`.
fn arm_target(triple: &str) -> Option<(bool, &str)> {
    let (arch, rest) = triple.split_once('-')?;
    let version = arch.strip_prefix("arm").or_else(|| arch.strip_prefix("thumb"))?;
    Some((version.contains("eb"), rest))
}

#[cfg(test)]
mod tests {
    use super::{WorkerWarnings, explain, warn};

    #[test]
    fn worker_returns_warnings_from_backend_threads_once() {
        let worker = WorkerWarnings::start();
        warn("first".into());
        std::thread::spawn(|| warn("second".into())).join().unwrap();
        assert_eq!(worker.take(), ["first", "second"]);
        assert!(worker.take().is_empty());
        drop(worker);
        assert!(WorkerWarnings::start().take().is_empty());
    }

    #[test]
    fn arm_and_thumb_versions_of_one_target_are_not_reported() {
        let text = "LLVM gold plugin: Linking two modules of different target triples: 'test.o' is \
                    'thumbv7-unknown-linux-android26' whereas 'ld-temp.o' is 'armv8.2a-unknown-linux-android26'\n";
        assert_eq!(explain(text.to_owned(), None), None);
    }

    #[test]
    fn other_triple_mismatches_are_reported() {
        for (first, second) in [
            ("thumbv7-unknown-linux-android26", "armv8.2a-unknown-linux-gnueabi"),
            ("armebv7-unknown-linux-gnueabi", "armv7-unknown-linux-gnueabi"),
            ("x86_64-unknown-linux-gnu", "armv7-unknown-linux-gnueabi"),
        ] {
            let text = format!(
                "Linking two modules of different target triples: 'a.o' is '{first}' whereas 'b.o' is '{second}'"
            );
            assert_eq!(explain(text.clone(), None), Some(text));
        }
    }

    #[test]
    fn messages_about_an_input_name_it_once() {
        let explained = |text: &str| explain(text.to_owned(), Some("bad.o".to_owned())).unwrap();
        assert_eq!(explained("Invalid record"), "bad.o: Invalid record");
        assert_eq!(explained("cannot read bad.o"), "cannot read bad.o");
    }

    #[test]
    fn profile_summary_conflicts_name_the_profile_data() {
        let text = "LLVM gold plugin: Function Import: link error: linking module flags 'ProfileSummary': IDs have \
                    conflicting values in 'b.o' and 'a.o'";
        let explained = explain(text.to_owned(), None).unwrap();
        assert!(explained.starts_with(text) && explained.contains("different profile data"), "{explained}");
    }
}
