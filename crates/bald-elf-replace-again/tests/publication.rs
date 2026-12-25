use bald_elf_replace_again::ProvisionalImage;
use bald_elf_replace_state::{State, beside};
use bald_output_io::{OutputMode, OutputTransaction, write_file};
use std::fs;

#[test]
fn ledger_rename_failure_allows_a_full_link_in_the_same_transaction() {
    let dir = std::env::temp_dir().join(format!("bald-provisional-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let output = dir.join("out");
    let cache = dir.join("cache");
    // Staging can write beside the ledger, but the final rename must fail.
    fs::create_dir(beside(&cache)).unwrap();
    let disabled = bald_input_cache_state::CacheHandles::new(None).commit();
    bald_test_support_par::par(|par| {
        for (selected_members, parallel) in
            [(Some(vec![]), false), (Some(vec!["lib.a(file.o)".into()]), true), (None, false)]
        {
            let initial = OutputTransaction::default();
            write_file(par, &output, b"previous", &initial, OutputMode::Executable).unwrap();
            initial.commit(par).ok().unwrap();
            let tx = OutputTransaction::default();
            let mut file = fs::OpenOptions::new().read(true).write(true).open(&output).unwrap();
            let provisional = ProvisionalImage::stage(&output, &file, &tx).unwrap();
            let state = State { selected_members, ..State::default() };
            let result = provisional.write_and_publish(par, &state, &cache, parallel, disabled, || {
                std::io::Write::write_all(&mut file, b"replaced")
            });
            drop(file);
            let expected: &[u8] = if state.selected_members.is_some() {
                assert_eq!(result.err().as_deref(), Some("cannot publish the selected archive members"));
                assert!(!output.exists());
                write_file(par, &output, b"full", &tx, OutputMode::Executable).unwrap();
                b"full"
            } else {
                // Optional state does not prevent publication. The cache then
                // records an identity no state has.
                assert_eq!(
                    result.unwrap().and_then(|saved| saved.revision),
                    bald_elf_replace_state::UNPUBLISHED.revision
                );
                b"replaced"
            };
            tx.commit(par).ok().unwrap();
            assert_eq!(fs::read(&output).unwrap(), expected);
            fs::remove_file(&output).unwrap();
        }
    });
    fs::remove_dir(beside(&cache)).unwrap();
    fs::remove_dir(dir).unwrap();
}
