use bald_lto_abi::OutputKind;
use bald_lto_index::Plan;
use std::path::Path;

/// Both spellings of an index list, twice and in either order, around the
/// switch that only the linker reads. The gold plugin gets the lists as given.
#[test]
fn elf_preserves_index_list_operands_in_order_for_the_gold_plugin() {
    let lists = ["thinlto-index-only=L", "thinlto-index-only=", "thinlto-index-only"];
    for first in lists {
        for second in lists {
            for kind in [OutputKind::Relocatable, OutputKind::Executable] {
                let mut options = vec![first.into(), "bald-thinlto-emit-index-files".into(), second.into()];
                let plan = Plan::take("LLVMgold.so", &mut options, Path::new("out"), kind, &[], None);
                assert!(plan.is_none(), "ordinary index-only links delegate directly to the plugin");
                assert_eq!(options, [first, second]);
            }
        }
    }
}
