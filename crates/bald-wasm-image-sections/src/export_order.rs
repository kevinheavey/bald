//! wasm-ld lists exports in its symbol table's order: the memory, then the
//! linker's early synthetics, every name in the order the inputs first
//! mention it (including a legacy input's implicit table), the optional linker
//! symbols, memory's initialization flag, section bounds, and writer functions.
use bald_wasm_binary::Ref;
use bald_wasm_object::object::Object;
use bald_wasm_options::{Options, RuntimeExport};
use bald_wasm_patch::Patcher;
use hashbrown::{HashMap, HashSet};
use std::collections::{BTreeMap, BTreeSet};

/// Exports with a lower rank come first.
pub type Rank = (u8, usize, usize);

pub struct ExportOrder<'o, 'a> {
    inputs: Inputs<'o, 'a>,
    early: Vec<&'static str>,
    /// The names that `first_seen` was made for.
    wanted: HashSet<String>,
    first_seen: HashMap<&'a str, (usize, usize)>,
    sections: HashMap<&'a str, usize>,
}

#[derive(Clone, Copy)]
struct Inputs<'o, 'a> {
    opts: &'o Options,
    objects: &'o [Object<'a>],
    active: &'o [bool],
}

/// Made after the inputs, when nothing refers to them first.
const OPTIONAL: [&str; 13] = [
    "__dso_handle",
    "__data_end",
    "__rodata_start",
    "__rodata_end",
    "__stack_low",
    "__stack_high",
    "__global_base",
    "__heap_base",
    "__heap_end",
    "__memory_base",
    "__table_base",
    "__wasm_first_page_end",
    "__tls_base",
];
/// Made by the writer, in its order.
const WRITER: [&str; 6] = [
    "__wasm_apply_data_relocs",
    "__wasm_init_memory",
    "__wasm_apply_global_tls_relocs",
    "__wasm_apply_tls_relocs",
    "__wasm_apply_global_relocs",
    "__wasm_start",
];

const TABLE: &str = "__indirect_function_table";
const FLAG: &str = "__wasm_init_memory_flag";

impl<'a> Inputs<'_, 'a> {
    /// Where the inputs first name each symbol that is `wanted`.
    fn first_seen(self, wanted: impl Fn(&str) -> bool) -> HashMap<&'a str, (usize, usize)> {
        let Self { opts, objects, active } = self;
        let mut first_seen = HashMap::new();
        let replayed = objects.iter().any(|object| !object.symbol_ranks.is_empty());
        for (oi, object) in objects.iter().enumerate() {
            if !active[oi] || object.name.starts_with("<linker-") {
                continue;
            }
            for (si, s) in object.symbols.iter().enumerate() {
                // A call of another signature became a local trap stub, but
                // wasm-ld met the name there first all the same.
                let name = if !s.local() {
                    s.name
                } else if let Some(name) = s.name.strip_prefix("signature_mismatch:").filter(|_| s.kind == 0) {
                    name
                } else {
                    continue;
                };
                let name = bald_wasm_wrap::wrap::output_name(opts, name);
                if !wanted(name) {
                    continue;
                }
                let entry = first_seen.entry(name);
                if replayed {
                    let rank = object.symbol_rank(oi, si);
                    entry.and_modify(|old| *old = std::cmp::min(*old, rank)).or_insert(rank);
                } else {
                    entry.or_insert((oi, si));
                }
            }
            // Reading a legacy object creates the ABI table after that
            // object's symbols, before the next input is read. Modern
            // objects already carry the table symbol at its real position.
            if (opts.table.exported(false) || opts.export_all)
                && wanted(TABLE)
                && (replayed || !first_seen.contains_key(TABLE))
                && object.tables.iter().any(|table| table.name == TABLE)
                && !object.symbols.iter().any(|symbol| symbol.kind == 5)
            {
                let rank = if replayed { object.implicit_table_rank(oi) } else { (oi, object.symbols.len()) };
                first_seen.entry(TABLE).and_modify(|old| *old = std::cmp::min(*old, rank)).or_insert(rank);
            }
        }
        first_seen
    }
}

impl<'o, 'a> ExportOrder<'o, 'a> {
    /// The order of exports of the symbols `names`, among others that the
    /// linker makes. Without `names` it does not follow the inputs: one
    /// non-memory export has no relative symbol order to recover, and on that
    /// common path no input name is read.
    pub fn new<'n>(
        opts: &'o Options,
        objects: &'o [Object<'a>],
        active: &'o [bool],
        names: Option<impl Iterator<Item = &'n str>>,
    ) -> Self {
        let mut early = vec!["__wasm_call_ctors"];
        if !opts.pic() {
            early.push(opts.stack_pointer_name());
        }
        if opts.multithreaded() {
            early.extend([opts.tls_base_name(), "__tls_size", "__tls_align", "__wasm_init_tls"]);
        }
        let mut order = Self {
            inputs: Inputs { opts, objects, active },
            early,
            wanted: HashSet::new(),
            first_seen: HashMap::new(),
            sections: HashMap::new(),
        };
        if let Some(names) = names {
            let made = OPTIONAL.iter().chain(&WRITER).chain(&[TABLE, FLAG]).chain(&order.early).copied();
            order.wanted = names.chain(made).map(str::to_owned).collect();
            order.first_seen = order.inputs.first_seen(|name| order.wanted.contains(name));
        } else {
            order.inputs.objects = &[];
        }
        order
    }

    /// The order for these exports. `several` is whether the module has another one than memory. `data` is in output order.
    pub(crate) fn of_exports(
        patcher: &Patcher<'o, 'a>,
        exports: &BTreeMap<String, Ref>,
        runtime: &BTreeSet<RuntimeExport>,
        several: bool,
        data: &[Ref],
    ) -> Self {
        let (opts, objects) = (patcher.opts, patcher.inputs.objects());
        let symbol = |r: &Ref| bald_wasm_wrap::wrap::output_name(opts, objects[r.0].symbols[r.1].name);
        let names = exports.values().map(symbol).chain(runtime.iter().map(|export| export.name()));
        let mut order = Self::new(opts, objects, patcher.inputs.active(), several.then_some(names));
        if exports.iter().any(|(name, &(oi, _))| {
            objects[oi].name == "<linker-defined symbols>"
                && (name.starts_with("__start_") || name.starts_with("__stop_"))
        }) {
            order.section_order(data.iter().map(|&(oi, di)| objects[oi].data_names[di]));
        }
        order
    }

    /// The layout already groups live chunks in output-segment order. Visit
    /// it only for links exporting bounds; repeated chunks share one rank.
    pub fn section_order(&mut self, sections: impl Iterator<Item = &'a str>) {
        for section in sections {
            let rank = self.sections.len();
            self.sections.entry(section).or_insert(rank);
        }
    }

    fn input_rank(&self, name: &str) -> Option<(usize, usize)> {
        if self.wanted.contains(name) {
            return self.first_seen.get(name).copied();
        }
        self.inputs.first_seen(|other| other == name).get(name).copied()
    }

    /// The sort key of an export of this symbol.
    pub(crate) fn symbol_rank(&self, objects: &[Object<'_>], r: Ref) -> Rank {
        self.rank(bald_wasm_wrap::wrap::output_name(self.inputs.opts, objects[r.0].symbols[r.1].name))
    }

    /// The sort key of an export of the symbol `name`.
    pub fn rank(&self, name: &str) -> Rank {
        if let Some(i) = self.early.iter().position(|n| *n == name) {
            (1, i, 0)
        } else if let Some((oi, si)) = self.input_rank(name) {
            (2, oi, si)
        } else if name == TABLE {
            // A table made solely for export follows the optional symbols.
            // Input references and legacy implicit tables were ranked above.
            (3, OPTIONAL.len(), 0)
        } else if let Some(i) = OPTIONAL.iter().position(|n| *n == name) {
            (3, i, 0)
        } else if name == FLAG {
            (4, 0, 0)
        } else if let Some((section, stop)) = name
            .strip_prefix("__start_")
            .map(|section| (section, 0))
            .or_else(|| name.strip_prefix("__stop_").map(|section| (section, 1)))
        {
            (5, self.sections.get(section).copied().unwrap_or(usize::MAX), stop)
        } else if let Some(i) = WRITER.iter().position(|n| *n == name) {
            (6, i, 0)
        } else {
            (7, 0, 0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_wasm_object::object::{Import, Symbol};

    fn symbol(name: &'static str, kind: u8) -> Symbol<'static> {
        Symbol { name, kind, flags: 0, index: 0, offset: 0, size: 0, alignment: 0 }
    }

    #[test]
    fn bounds_follow_live_segment_order_with_adjacent_endpoints() {
        let opts = Options::default();
        let mut order = ExportOrder::new(&opts, &[], &[], Some(std::iter::empty()));
        order.section_order(["zz_sec", "zz_sec", "mm_sec", "aa_sec"].into_iter());
        let mut names =
            ["__stop_aa_sec", "__start_aa_sec", "__stop_mm_sec", "__stop_zz_sec", "__start_mm_sec", "__start_zz_sec"];
        names.sort_by_key(|name| order.rank(name));
        assert_eq!(
            names,
            ["__start_zz_sec", "__stop_zz_sec", "__start_mm_sec", "__stop_mm_sec", "__start_aa_sec", "__stop_aa_sec",]
        );
        assert_eq!(order.sections.len(), 3);
        assert!(order.rank("__tls_base") < order.rank(names[0]));
    }

    #[test]
    fn only_linker_made_table_follows_optional_symbols() {
        let opts = Options {
            table: bald_wasm_output_kind::table::Policy::Defined { export: true, growable: false },
            ..Options::default()
        };
        let native = Object { symbols: vec![symbol("go", 0)], ..Object::default() };
        let order =
            ExportOrder::new(&opts, std::slice::from_ref(&native), &[true], Some(["go", "__stop_aa_sec"].into_iter()));
        assert!(order.rank("go") < order.rank("__heap_base"));
        assert!(order.rank("__heap_base") < order.rank("__indirect_function_table"));
        assert!(order.rank("__tls_base") < order.rank("__indirect_function_table"));
        assert!(order.rank("__indirect_function_table") < order.rank("__start_items"));

        for modern in [false, true] {
            let object = Object {
                symbols: if modern {
                    vec![symbol("go", 0), symbol("__indirect_function_table", 5)]
                } else {
                    vec![symbol("go", 0)]
                },
                tables: vec![Import { module: "env", name: "__indirect_function_table", ty: 0 }],
                ..Object::default()
            };
            let objects = [object];
            let order = ExportOrder::new(&opts, &objects, &[true], Some(["go", "__stop_aa_sec"].into_iter()));
            assert!(order.rank("go") < order.rank("__indirect_function_table"));
            assert!(order.rank("__indirect_function_table") < order.rank("__heap_base"));
        }
    }

    #[test]
    fn input_bound_definition_keeps_its_input_position() {
        let opts = Options::default();
        let objects = [Object { symbols: vec![symbol("__stop_aa_sec", 1), symbol("go", 0)], ..Object::default() }];
        let mut order = ExportOrder::new(&opts, &objects, &[true], Some(["go", "__stop_aa_sec"].into_iter()));
        order.section_order(["zz_sec", "aa_sec"].into_iter());
        assert!(order.rank("__stop_aa_sec") < order.rank("go"));
        assert!(order.rank("go") < order.rank("__start_zz_sec"));
    }

    #[test]
    fn memory_flag_precedes_generated_bounds_but_not_input_definitions() {
        let opts = Options::default();
        let objects = [Object { symbols: vec![symbol("__stop_input", 1)], ..Object::default() }];
        let mut order = ExportOrder::new(&opts, &objects, &[true], Some(["go", "__stop_aa_sec"].into_iter()));
        order.section_order(["zz_sec", "aa_sec"].into_iter());
        let flag = order.rank("__wasm_init_memory_flag");
        assert!(order.rank("__stop_input") < flag);
        assert!(order.rank("__wasm_first_page_end") < flag);
        assert!(flag < order.rank("__start_zz_sec"));
        assert!(order.rank("__stop_aa_sec") < order.rank("__wasm_init_memory"));
    }
}
