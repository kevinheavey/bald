impl<'a> crate::ValidatedPatchPlan<'a> {
    // One file and at most one field. No moved loader slots, overlapping
    // writes, landing-pad edits, metadata or digest. Keep the production
    // admission gate and width/range/byte conversion for that exact mode.
    pub fn for_data_field_proof(map: &[u8], plan: &'a bald_input_cache_patch::PatchPlan) -> anyhow::Result<Self> {
        use bald_input_cache_patch::PatchMode;
        assert!(plan.files.len() == 1 && plan.metadata.is_none() && plan.build_id.is_none());
        assert!(plan.repairs.is_empty() && plan.originals.is_empty() && plan.code_rewrites.is_empty());
        check_pending(plan)?;
        let operations = match plan.files[0].secs.as_slice() {
            [] => vec![],
            [sec] => {
                let output = sec.output.as_ref().unwrap();
                let PatchMode::FieldWrites { writes } = &output.mode else { panic!("unexpected mode") };
                assert!(writes.len() == 1);
                let field = field_repair(&writes[0], map.len())?;
                vec![crate::ValidatedPatchOperation::FieldWrite(field)]
            }
            _ => panic!("unexpected sections"),
        };
        Ok(Self { operations, build_id: None })
    }
}
