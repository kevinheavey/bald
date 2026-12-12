use bald_test_support_drivers::CheckedCommand;
use bald_test_support_incremental::linked_output;

#[test]
fn raw_structural_relinks_and_timestamp_churn_agree_with_cold_links() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    for (name, size, value) in [("base", 32, 7), ("body", 32, 9), ("resized", 64, 7)] {
        bald_test_support_incremental::x86_64_asm(
            dir,
            name,
            &format!(".data\n.local payload\npayload:\n.fill {size},1,{value}\n"),
        );
    }
    bald_test_support_incremental::x86_64_asm(dir, "entry", ".text\n.globl entry\nentry: ret\n");
    let inputs: Vec<_> = (0..129).map(|i| format!("input-{i}.o")).collect();
    let stage = |variant: &str| {
        for input in &inputs {
            std::fs::copy(dir.join(format!("{variant}.o")), dir.join(input)).unwrap();
        }
    };
    let link = |cold: bool| {
        let output = crate::support::entry_command(dir, cold).args(&inputs).args(["-o", "out"]).checked_output();
        String::from_utf8(output.stderr).unwrap()
    };
    stage("base");
    link(false);
    stage("base");
    let churn = link(false);
    assert!(churn.contains("null-link"), "{churn}");
    stage("base");
    for input in &inputs[..8] {
        std::fs::copy(dir.join("body.o"), dir.join(input)).unwrap();
    }
    std::fs::copy(dir.join("resized.o"), dir.join(&inputs[8])).unwrap();
    let declined = link(false);
    assert!(declined.contains("fast relink declined"), "{declined}");
    let incremental = linked_output(dir);
    link(true);
    assert_eq!(incremental, linked_output(dir));
}
