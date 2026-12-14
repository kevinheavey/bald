#[inline(always)]
fn defined(env: &LayoutEnv<'_>, name: &[u8]) -> bool {
    if env.sc.cli_defined.contains(env.sc.lld, name) {
        return true;
    }
    if let Some(value) = env.defined_at.and_then(|(id, facts)| bald_script_early::observed_defined(facts, id, name)) {
        // Opening facts may describe INSERT assignments that execute later
        // in layout order. GNU DEFINED needs this pass's writes or actual
        // input definitions; a self-default also excludes DSO placeholders.
        let self_default = env.assignment == Some(name);
        if (self_default || !env.sc.lld)
            && !env.objsyms.get(name).is_some_and(|symbol| {
                matches!(symbol, ObjSym::Abs(_) | ObjSym::Sec { .. } | ObjSym::Common { .. } | ObjSym::Merged { .. })
                    || matches!(symbol, ObjSym::Discarded)
                    || !self_default && matches!(symbol, ObjSym::Output(..) | ObjSym::DefinedOnly)
            })
            && !env.syms.contains_key(name)
            && !env.body.contains_key(name)
        {
            return false;
        }
        // Native definitions remain visible after input resolution. Later
        // script/CLI absolute values must still obey the recorded order.
        return value
            || !env.sc.lld
                && (env.syms.contains_key(name)
                    || env.body.contains_key(name)
                    || matches!(
                        env.objsyms.get(name),
                        Some(ObjSym::Sec { .. } | ObjSym::Common { .. } | ObjSym::Merged { .. } | ObjSym::Discarded)
                    ));
    }
    env.sc.cli_defined.contains(env.sc.lld, name)
        || env.body.contains_key(name)
        || env.syms.contains_key(name)
        || env.objsyms.get(name).is_some_and(|symbol| !matches!(symbol, ObjSym::Bound(_) | ObjSym::Undefined(_)))
}
