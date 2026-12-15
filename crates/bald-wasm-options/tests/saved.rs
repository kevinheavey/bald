use bald_wasm_options::saved::Saved;

#[test]
fn later_rounds_keep_their_own_module_indices() {
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("out.wasm");
    let first = directory.path().join("first.o").to_str().unwrap().to_owned();
    let second = directory.path().join("second.o").to_str().unwrap().to_owned();
    let saved = Saved::new(&output).unwrap();
    let round = saved.begin(&[first.into(), second.clone().into()]).unwrap();
    std::fs::write(round.parent().unwrap().join("modules/1/out.wasm.lto.second.o"), b"first round").unwrap();
    let round = saved.begin(&[second.into()]).unwrap();
    std::fs::write(round.parent().unwrap().join("modules/0/out.wasm.lto.second.o"), b"second round").unwrap();
    saved.publish(None, |_| Ok(())).unwrap();
    assert_eq!(std::fs::read(directory.path().join("out.wasm.lto.second.o")).unwrap(), b"second round");
    assert!(!directory.path().join("out.wasm.lto.first.o").exists());
}
