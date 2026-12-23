use bald_layout_script_types::ScriptItem;
use bald_script_claim::Claim;
/// Separate backend payload identities from script hosts before address replay.
/// The payload keeps its identity, except the unwind table: other inputs of a
/// `.eh_frame` description are placed in the same section, so they keep it.
pub fn script_hosts(
    outputs: &mut Vec<bald_layout_merge_types::OutputSection>,
    plans: &mut [bald_layout_script_types::ScriptSecPlan],
    frames: &mut Option<bald_layout_merge_types::OutputSectionId>,
) {
    for plan in plans {
        let id = plan.out_sec;
        if plan.items.iter().any(|item| matches!(item, ScriptItem::ClassSlot { .. }))
            || !outputs[id.index()].backend_metadata.produced()
            || bald_layout_script_types::metadata_name(&outputs[id.index()].name)
            || !plan.items.iter().any(|i| {
                matches!(
                    i,
                    ScriptItem::Data { .. } | ScriptItem::Align(_) | ScriptItem::Advance(_) | ScriptItem::SetDot { .. }
                )
            })
        {
            continue;
        }
        let mut host = outputs[id.index()].clone();
        let new = bald_layout_merge_types::OutputSectionId::from_usize_unchecked(outputs.len());
        if *frames == Some(id) {
            let mut payload = host;
            payload.script_command = None;
            payload.inputs = Default::default();
            outputs[id.index()].backend_metadata = Default::default();
            outputs.push(payload);
            *frames = Some(new);
            continue;
        }
        outputs[id.index()].script_command = None;
        host.backend_metadata = Default::default();
        outputs.push(host);
        plan.out_sec = new;
    }
}

/// LLD appends COPY storage after ordinary BSS inputs, without matching dynbss.
/// It is an input of its host, which may have no other to keep it in the image.
pub fn append_copy_storage(
    present: bool,
    outputs: &mut [bald_layout_merge_types::OutputSection],
    plans: &mut [bald_layout_script_types::ScriptSecPlan],
    script: Option<&bald_script_sections::Sections>,
) {
    use bald_elf_types::{SHF_ALLOC, SHF_WRITE};
    if !present || plans.iter().any(|p| p.items.iter().any(|i| matches!(i, ScriptItem::Synthetic { name: b".dynbss" })))
    {
        return;
    }
    // LLD's copy storage is a `.bss` input: it goes where the script puts one.
    let host = script.and_then(|sc| match sc.place(sc.linker_file(), b".bss", SHF_ALLOC | SHF_WRITE) {
        Some(bald_script_sections::Place::Into { name, .. }) => Some(name),
        _ => None,
    });
    let host = host.unwrap_or(b".bss");
    if let Some(plan) = plans.iter_mut().find(|p| outputs[p.out_sec].name.as_ref() == host) {
        plan.items.push(ScriptItem::Synthetic { name: b".dynbss" });
        outputs[plan.out_sec].inputs.add_ordinary();
        plan.address_sensitive = true;
    }
}
