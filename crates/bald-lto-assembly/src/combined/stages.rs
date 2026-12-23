use super::{Path, PathBuf, TaskId};

const TARGETS: [&str; 11] = [
    "o.lto.s",
    "o.lto.1.s",
    "o.lto.2.s",
    "o.lto.3.s",
    "o.lto.4.s",
    "o.lto.5.s",
    "o.lto.6.s",
    "o.lto.7.s",
    "o.lto.8.s",
    "o.lto.9.s",
    "o.lto.10.s",
];

/// Every ordered pair of tasks up to ten, with and without gaps. Each result
/// is staged once, and both of its names come from LLVM's task ID.
#[test]
fn assembly_follows_callback_ids_across_holes() {
    for (b, &last) in TARGETS.iter().enumerate() {
        for (a, &earlier) in TARGETS[..b].iter().enumerate() {
            let tasks = [(TaskId(a as u32), vec![0, 17]), (TaskId(b as u32), vec![0, 23])];
            let (mut files, mut written) = (Vec::new(), Vec::new());
            super::stage_assembly(
                Path::new("o"),
                tasks,
                &mut files,
                |task| PathBuf::from(task.0.to_string()),
                |source, bytes| {
                    written.push((source.to_owned(), bytes.to_owned()));
                    Ok(())
                },
            )
            .unwrap();
            let (first, second) = (PathBuf::from(a.to_string()), PathBuf::from(b.to_string()));
            assert_eq!(files, [(first.clone(), earlier.into()), (second.clone(), last.into())]);
            assert_eq!(written, [(first, vec![17]), (second, vec![23])]);
        }
    }
}

/// A failed write ends the stage, and its file is not published.
#[test]
fn a_failed_write_stages_nothing_more() {
    let tasks = [(TaskId(0), vec![0, 17]), (TaskId(1), vec![0, 23]), (TaskId(2), vec![0, 29])];
    let mut files = Vec::new();
    let mut writes = 0;
    let staged = super::stage_assembly(
        Path::new("o"),
        tasks,
        &mut files,
        |task| PathBuf::from(task.0.to_string()),
        |_, _| {
            writes += 1;
            if writes == 2 { Err(std::io::ErrorKind::StorageFull.into()) } else { Ok(()) }
        },
    );
    assert!(staged.is_err());
    assert_eq!((writes, files), (2, vec![("0".into(), TARGETS[0].into())]));
}
