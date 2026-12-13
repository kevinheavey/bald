use bald_version_script::{ExportVersion, GlobalName, VersionScript};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Row(&'static [u8], AtomicUsize);
impl GlobalName for Row {
    fn global_name(&self) -> &[u8] {
        self.1.fetch_add(1, Ordering::Relaxed);
        self.0
    }
}

#[test]
fn readers_only_reuse_answers_written_for_their_table() {
    let script = VersionScript::parse("V { global: a; local: *; };").unwrap();
    let row = |name| Row(name, AtomicUsize::new(0));
    let globals = [row(b"a"), row(b"b")];
    let node = Some(ExportVersion::Node(0));
    assert_eq!(script.classify_global::<true>(&globals, 0), node);
    assert_eq!(script.classify_global::<false>(&globals, 0), node);
    assert_eq!(globals[0].1.load(Ordering::Relaxed), 1);
    // A read of an empty slot must leave it empty for the writer.
    assert_eq!(script.classify_global::<false>(&globals, 1), None);
    assert_eq!(script.classify_global::<true>(&globals, 1), None);
    assert_eq!(globals[1].1.load(Ordering::Relaxed), 2);
    let other = [row(b"b"), row(b"a")];
    assert_eq!(script.classify_global::<false>(&other, 0), None);
    assert_eq!(script.classify_global::<true>(&other, 1), node);
    assert_eq!(script.classify_global::<false>(&globals, 1), None);
    assert_eq!(globals[1].1.load(Ordering::Relaxed), 2);
}

#[test]
fn concurrent_classification_keeps_visible_and_hidden_names_separate() {
    let script = VersionScript::parse("V { global: a; local: *; };").unwrap();
    let globals = [b"a".as_slice(), b"b".as_slice()];
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                for (i, name) in globals.iter().enumerate() {
                    let expected = script.classify(name);
                    assert_eq!(script.classify_global::<true>(&globals, i), expected);
                    assert_eq!(script.classify_global::<false>(&globals, i), expected);
                }
            });
        }
    });
}
