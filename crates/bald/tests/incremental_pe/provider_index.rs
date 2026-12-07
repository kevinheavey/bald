use crate::support::corrupt_unneeded_owner;
use crate::support::derived_store;
use crate::support::{assemble, link_common_provider, provider_library};
use bald_test_support_pe::pe::{P, has, tools};
#[test]
fn unrelated_owner_edits_keep_unchanged_names_scoped_to_the_current_index() {
    if !tools() || !has("llvm-dlltool") {
        return;
    }
    let t = P::new();
    provider_library(&t, "i386:x86-64", "values DATA\nother DATA\n");
    assemble(
        &t,
        "consumer",
        ".text\n.globl entry,_pei386_runtime_relocator\nentry:\n_pei386_runtime_relocator: ret\n.data\n.globl pointer,other_pointer\npointer: .quad values+12\nother_pointer: .quad other+20\n",
    );
    let link = |fresh: bool, generation: usize| {
        let prefix = if fresh { format!("fresh-{generation}") } else { "warm".into() };
        link_common_provider(&t, &prefix, &[(b"values", b"pointer", 12), (b"other", b"other_pointer", 20)])
    };
    for (generation, (one, two)) in [(64, 16), (128, 16), (128, 256), (256, 256), (256, 512)].into_iter().enumerate() {
        assemble(&t, "one", &format!(".comm values,{one},2\n.comm other,32,2\n"));
        assemble(&t, "two", &format!(".comm other,{two},2\n"));
        // Generation 1 changed only `values` in owner one. Its per-name `other`
        // definer row still has the original guard. Generation 2 must follow
        // that name through the current owner index, without its full payload.
        if generation == 2 {
            corrupt_unneeded_owner(&derived_store(&t.path("")), b"other");
        }
        let log = link(false, generation);
        if matches!(generation, 1 | 2 | 4) {
            assert!(log.contains("patch-link:"), "generation={generation}: {log}");
        }
        if generation == 3 {
            assert!(!log.contains("patch-link:"), "changed owner bypassed its missing complete proof: {log}");
        }
        link(true, generation);
        let before = std::fs::read(t.path("warm.exe")).unwrap();
        assert!(link(false, generation).contains("null-link:"));
        assert_eq!(std::fs::read(t.path("warm.exe")).unwrap(), before);
    }
}
