//! Options with the end of a channel, which nothing here makes.
use std::sync::{Mutex, mpsc::Receiver};
#[derive(Default)]
pub struct Options {
    pub name: String,
    pub records: Option<Mutex<Receiver<Vec<u32>>>>,
}
pub fn records(options: &Options) -> Vec<u32> {
    options
        .records
        .as_ref()
        .and_then(|lock| {
            let guard = lock.lock().unwrap();
            guard.recv().ok()
        })
        .unwrap_or_default()
}
pub fn wanted(options: &Options) -> bool {
    options.records.is_some()
}
#[test]
fn options_without_a_channel() {
    let options = Options { name: "a".into(), records: None };
    assert_eq!(options.name, "a");
    assert!(!wanted(&options));
    assert_eq!(records(&options), [0u32; 0]);
    assert!(!wanted(&Options::default()));
}
