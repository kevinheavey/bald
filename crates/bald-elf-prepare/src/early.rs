use bald_args_elf::LinkArgs;
use bald_elf_driver_state::PreparedLink;
pub(super) fn record(
    storage: &bald_input_storage::LinkStorage,
    args: &LinkArgs<'_, '_>,
    prepared: &mut PreparedLink<'_>,
    definitions: &[(Vec<u8>, usize, bool)],
    provides: &[bald_input_script::PositionalProvide],
    input_positions: &[u32],
    ir_references: &rustc_hash::FxHashSet<bald_script_expr::AssignId>,
) {
    bald_elf_provide_facts::defined::record(args, prepared, definitions, input_positions, ir_references);
    bald_elf_provide_facts::record(storage, args, prepared, provides, definitions, ir_references);
    if !args.elf.linking.ld_lld && definitions.iter().any(|d| !d.2) {
        let mut facts = bald_script_early::Observations::new(prepared.early_defined.take());
        facts.append(definitions.iter().filter(|d| !d.2).map(|(name, boundary, _)| bald_script_early::Defined {
            kind: bald_script_early::FactKind::Assignment,
            boundary: *boundary,
            assignment: None,
            name: name.clone(),
            value: true,
        }));
        prepared.early_defined = facts.finish();
    }
}
