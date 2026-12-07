use crate::support::corrupt_unneeded_owner;
use crate::support::derived_store;
use crate::support::{assemble, link_common_provider, provider_library};
use bald_test_support_pe::pe::{P, has, tools};
#[test]
fn unchanged_definer_uses_its_name_proof_and_changed_owner_requires_its_complete_proof() {
    if !tools() || !has("llvm-dlltool") {
        return;
    }
    let t = P::new();
    provider_library(&t, "i386:x86-64", "values DATA\n");
    assemble(
        &t,
        "consumer",
        ".text\n.globl entry,_pei386_runtime_relocator\nentry:\n_pei386_runtime_relocator: ret\n.data\n.globl pointer\npointer: .quad values+12\n",
    );
    let link = |fresh: bool, generation: usize| {
        let prefix = if fresh { format!("fresh-{generation}") } else { "warm".into() };
        link_common_provider(&t, &prefix, &[(b"values", b"pointer", 12)])
    };
    for (generation, (one, two)) in [(64, 32), (128, 32), (128, 256), (512, 256)].into_iter().enumerate() {
        for (name, size) in [("one", one), ("two", two)] {
            assemble(&t, name, &format!(".comm values,{size},2\n"));
        }
        if generation == 1 {
            corrupt_unneeded_owner(&derived_store(&t.path("")), b"values");
        }
        let log = link(false, generation);
        if matches!(generation, 1 | 3) {
            assert!(log.contains("patch-link:"), "generation={generation}: {log}");
        }
        if generation == 2 {
            assert!(!log.contains("patch-link:"), "changed owner bypassed missing proof: {log}");
        }
        link(true, generation);
        let before = std::fs::read(t.path("warm.exe")).unwrap();
        assert!(link(false, generation).contains("null-link:"));
        assert_eq!(std::fs::read(t.path("warm.exe")).unwrap(), before);
    }
}
