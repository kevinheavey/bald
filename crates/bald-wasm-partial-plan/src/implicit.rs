// When a modern input already supplies the table symbol, preserve
// the implicit calls of any legacy inputs on that same symbol.
if need_table
    && let Some(&r) = resolution.canonical.get(bald_wasm_types::table_type::INDIRECT)
    && objects[r.0].symbols[r.1].kind == 5
    && live.iter().any(|(_, o)| bald_wasm_tables::tables::keeps_indirect(o))
{
    *extra_flags.entry(r).or_default() |= 0x80;
}
