/// Legacy calls have no table relocation. A partial link that also
/// needs explicit table symbols marks the ABI import no-strip to carry
/// this constraint across subsequent links.
pub fn keeps_indirect(o: &Object<'_>) -> bool {
    if !o.tables.iter().any(|t| t.name == INDIRECT) {
        return false;
    }
    o.symbols.iter().find(|s| s.kind == 5 && s.name == INDIRECT).is_none_or(|s| s.flags & 0x80 != 0)
}
