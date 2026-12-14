use super::{Path, PathBuf, TaskId};

// These are exactly the regular-partition targets for the bounded domain.
// Exercise the real formatter natively for every entry.
#[cfg_attr(kani, allow(dead_code, reason = "called by a Kani stub"))]
fn regular_target(output: &Path, module: &Path, task: TaskId, extension: &str) -> PathBuf {
    assert!(output.as_os_str().as_encoded_bytes() == b"o");
    assert!(module.as_os_str().is_empty());
    assert!(extension == "s");
    const NAMES: [&str; 11] = [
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
    NAMES[task.0 as usize].into()
}

#[test]
fn regular_targets_match_llvm_temporary_paths() {
    let (output, module) = (Path::new("o"), Path::new(""));
    for id in 0..=10 {
        let task = TaskId(id);
        assert_eq!(regular_target(output, module, task, "s"), super::temporary_path(output, module, task, "s"));
    }
}

#[cfg(kani)]
#[allow(dead_code, reason = "called by a Kani stub")]
fn unexpected_error<T>(_: T, _: Option<std::backtrace::Backtrace>) -> anyhow::Error {
    panic!("valid module names and successful writes")
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(bald_llvm_lto_types::temporary_path, regular_target)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_error)]
#[kani::unwind(11)]
fn assembly_follows_callback_ids_across_holes() {
    let a: u8 = kani::any();
    let b: u8 = kani::any();
    kani::assume(a < b && b <= 10);
    let tasks = [(TaskId(a.into()), vec![0, 17]), (TaskId(b.into()), vec![0, 23])];
    let mut files = Vec::new();
    let mut paths = 0;
    let mut writes = 0;
    let staged = super::stage_assembly(
        Path::new("o"),
        tasks,
        &mut files,
        |task| {
            let id = [a, b][paths];
            assert!(task.0 == u32::from(id));
            paths += 1;
            if paths == 1 { "A" } else { "B" }.into()
        },
        |source, bytes| {
            assert!(source.as_os_str().as_encoded_bytes() == [b'A' + writes as u8]);
            assert!(bytes == [[17], [23]][writes]);
            writes += 1;
            Ok(())
        },
    );
    assert!(staged.is_ok());

    assert!(paths == 2 && writes == 2 && files.len() == 2);
    for (index, id) in [a, b].into_iter().enumerate() {
        let (source, target) = &files[index];
        assert!(source.as_os_str().as_encoded_bytes() == [b'A' + index as u8]);
        let mut numbered = *b"o.lto.0.s";
        numbered[6] += id;
        let expected: &[u8] = match id {
            0 => b"o.lto.s",
            10 => b"o.lto.10.s",
            _ => &numbered,
        };
        assert!(target.as_os_str().as_encoded_bytes() == expected);
    }
    kani::cover!(a == 0 && b == 1, "dense tasks");
    kani::cover!(a == 0 && b > 1, "internal gap");
    kani::cover!(a > 0 && b > a + 1, "leading and internal gaps");
}
