use super::select_owner;
use bald_elf_types::{STB_GLOBAL, STB_WEAK};
use bald_input_types::InputSymbolId;
use bald_resolve_binding::{DefinitionPolicy, select};
use bald_resolve_types::{Definition, Global, GlobalMut, RANK_STRONG, RANK_WEAK};

/// Empty input or any collision-free prefix, followed by an ordinary definition.
/// The prefix can have arbitrarily many weak definitions before or after its strong one.
#[kani::proof]
fn unique_owner_step_agrees_with_full_link_binding() {
    let weak_prefix: bool = kani::any();
    let strong_prefix: bool = kani::any();
    let previous = InputSymbolId::from_usize_unchecked(kani::any::<u32>() as usize, 1);
    let next = InputSymbolId::from_usize_unchecked(kani::any::<u32>() as usize, 2);
    let mut cold = Global::undefined(b"target");
    if weak_prefix || strong_prefix {
        cold.set_def(Definition::Section(previous));
        cold.set_rank(if strong_prefix { RANK_STRONG } else { RANK_WEAK });
    }
    let binding = if kani::any() { STB_GLOBAL } else { STB_WEAK };
    let policy = DefinitionPolicy { lld_duplicates: kani::any(), allow_multiple_def: false };
    let collision = select(GlobalMut::of(&mut cold), next, binding, policy, false, |_| false, |_| {});
    let new = select_owner(strong_prefix.then_some(previous.file.index()), next.file.index(), binding);
    assert_eq!(new.is_err(), collision.is_some());
    if let Ok(owner) = new {
        let full = (cold.rank() == RANK_STRONG).then(|| cold.def().section().unwrap().file.index());
        assert_eq!(owner, full);
    }
    kani::cover!(weak_prefix && !strong_prefix && binding == STB_GLOBAL, "strong definition displaces weak prefix");
    kani::cover!(new.is_err(), "duplicate strong definitions decline");
}
