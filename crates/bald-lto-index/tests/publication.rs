#![cfg(all(target_os = "linux", target_env = "gnu"))]
use bald_lto_index::Plan;

#[test]
fn returned_emission_publishes_once_and_disarms_the_exit_hook() {
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("out");
    let mut options = vec!["bald-lld-emit-asm".to_owned(), "save-temps".to_owned()];
    let mut plan =
        Plan::take("unused", &mut options, &output, bald_lto_abi::OutputKind::Relocatable, &[], None).unwrap();
    let staged = plan.prepare_assembly().unwrap().unwrap();
    std::fs::write(&staged, b"new assembly").unwrap();
    std::fs::write(staged.with_extension("0.0.preopt.bc"), b"saved bitcode").unwrap();
    let target = directory.path().join("out.lto.s");
    std::fs::write(&target, b"old assembly").unwrap();
    assert!(!plan.emit(&[]).unwrap());
    assert!(plan.finish_direct_output().unwrap());
    assert_eq!(std::fs::read(&target).unwrap(), b"new assembly");
    assert_eq!(std::fs::read(directory.path().join("out.0.0.preopt.bc")).unwrap(), b"saved bitcode");
    assert!(!plan.finish_direct_output().unwrap());
}

#[test]
fn failed_returned_publication_disarms_the_exit_hook_and_preserves_old_output() {
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("out");
    let mut options = vec!["bald-lld-emit-asm".to_owned()];
    let mut plan =
        Plan::take("unused", &mut options, &output, bald_lto_abi::OutputKind::Relocatable, &[], None).unwrap();
    let staged = plan.prepare_assembly().unwrap().unwrap();
    std::fs::write(&staged, b"new assembly").unwrap();
    let target = directory.path().join("out.lto.s");
    std::fs::create_dir(&target).unwrap();
    std::fs::write(target.join("old"), b"old output").unwrap();
    assert!(!plan.emit(&[]).unwrap());
    assert!(plan.finish_direct_output().is_err());
    assert!(!plan.finish_direct_output().unwrap());
    assert_eq!(std::fs::read(target.join("old")).unwrap(), b"old output");
}

#[test]
fn saved_index_only_does_not_reuse_a_stale_regular_partition() {
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("out");
    std::fs::write(&output, b"previous output").unwrap();
    std::fs::write(output.with_extension("0.4.opt.bc"), b"stale stage").unwrap();
    let mut options =
        ["bald-lld-emit-llvm", "emit-llvm", "thinlto-index-only", "save-temps"].map(String::from).to_vec();
    let mut plan =
        Plan::take("unused", &mut options, &output, bald_lto_abi::OutputKind::Relocatable, &[], None).unwrap();
    let staged = plan.prepare_assembly().unwrap().unwrap();
    std::fs::write(staged.with_extension("0.0.preopt.bc"), b"preopt").unwrap();
    assert!(!plan.emit(&[]).unwrap());
    assert!(plan.finish_direct_output().unwrap());
    assert_eq!(std::fs::read(&output).unwrap(), b"previous output");
    assert_eq!(std::fs::read(output.with_extension("0.0.preopt.bc")).unwrap(), b"preopt");
}
