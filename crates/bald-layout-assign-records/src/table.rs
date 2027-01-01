//! Write .symtab chunks as the globals acquire addresses. This route
//! applies to tables whose entries need no later updates by global ID.
use super::{symtab_local, symtab_record_unless};
use bald_elf_types::{Arch, STB_LOCAL};
use bald_input_storage::LinkStorage;
use bald_layout_assign_state::PreparedLayout;
use bald_layout_assign_symbols::{Indexed, NamedSymbol, RecordSink};
use bald_layout_assign_values::FastGlobalOut;
use bald_layout_types::SymChunk;
use bald_resolve_types::{Definition, Global, Resolution};
use bald_version_script::VersionScript;
use rayon::prelude::*;

#[derive(Clone, Copy)]
pub struct Plan<'a> {
    direct: bool,
    script: Option<&'a VersionScript>,
}

impl<'a> Plan<'a> {
    pub fn new(
        eligible: bool,
        arch: Arch,
        resolution: &Resolution<'_>,
        layout: &PreparedLayout<'_>,
        script: Option<&'a VersionScript>,
    ) -> Self {
        let direct = eligible
            && matches!(arch, Arch::X86_64 | Arch::Aarch64)
            && resolution.script_symbols.is_empty()
            && resolution.defsym_aliases.is_empty()
            && resolution.excluded_visibility.is_none()
            && resolution.inherited_version_nodes.is_none()
            && layout.synthetic.iplt.canonical.is_empty()
            && layout.dyn_info.as_ref().is_none_or(|d| d.metadata.lld && d.metadata.gnu_hidden_calls.is_none());
        Self { direct, script }
    }

    /// Follow the LLD version-script decision while the definition
    /// and final name are both at hand. Hidden names are already local.
    #[inline]
    pub fn prepare<'link>(self, mut record: FastGlobalOut<'link>, global: &Global<'link>) -> FastGlobalOut<'link> {
        let symbol = &mut record.symbol;
        if self.direct
            && let Some(script) = self.script
            && !matches!(symbol.st_other & 3, 1 | 2)
            && !symbol.is_undef()
            && !matches!(global.def, Definition::Absolute { version_name: true, .. })
            && script.class_code(record.name, true) == 1
        {
            symbol.st_info = (STB_LOCAL << 4) | (symbol.st_info & 15);
        }
        record
    }

    pub fn sink<'out, 'link>(self, storage: &'link LinkStorage, output: &'out mut Emitted<'link>) -> Sink<'out, 'link> {
        Sink { direct: self.direct, storage, output }
    }
}

#[derive(Default)]
pub struct Emitted<'link> {
    pub locals: Vec<SymChunk<'link>>,
    pub globals: Vec<NamedSymbol<'link>>,
}

pub struct Sink<'out, 'link> {
    direct: bool,
    storage: &'link LinkStorage,
    output: &'out mut Emitted<'link>,
}

impl<'link> RecordSink<FastGlobalOut<'link>> for Sink<'_, 'link> {
    #[inline]
    fn collect<I, F>(self, runs: I, offset: F) -> Vec<Option<FastGlobalOut<'link>>>
    where
        I: IndexedParallelIterator<Item: ExactSizeIterator<Item = Option<FastGlobalOut<'link>>>>,
        F: Fn(usize) -> usize + Sync,
    {
        if !self.direct {
            return Indexed.collect(runs, offset);
        }
        let chunks: Vec<_> = runs
            .map(|rows| {
                let mut local = Vec::new();
                let mut exported = Vec::new();
                let n = rows.len();
                for record in rows.flatten() {
                    let is_local = symtab_local(&record.symbol, record.name, true, true);
                    let out = if is_local { &mut local } else { &mut exported };
                    if out.len() == 32 {
                        out.reserve_exact(n - 32);
                    }
                    out.push(symtab_record_unless(record.symbol, record.name, is_local, false, || false));
                }
                (local, exported)
            })
            .collect();
        // Keep the chunks of locals in resolution order, after all
        // file records. Only the exported group needs contiguous storage.
        self.output.locals.reserve(chunks.len());
        self.output.globals.reserve_exact(chunks.iter().map(|(_, e)| e.len()).sum::<usize>());
        for (local, exported) in chunks {
            if !local.is_empty() {
                self.output.locals.push(self.storage.retain_copy_slice(local));
            }
            self.output.globals.extend(exported);
        }
        Vec::new()
    }
}

/// Anonymous file record closing the last input's local scope.
pub const END_FILE: SymChunk<'static> = &[(
    bald_elf_abi::Sym {
        st_info: bald_elf_types::STT_FILE,
        st_shndx: bald_elf_types::SHN_ABS,
        st_name: 0,
        st_other: 0,
        st_value: 0,
        st_size: 0,
    },
    b"",
)];

#[cfg(test)]
mod tests {
    use super::*;
    use bald_elf_abi::Sym;
    use bald_elf_types::{SHN_ABS, SHN_UNDEF, STB_GLOBAL, STT_OBJECT};

    fn record(name: &'static [u8], value: u64) -> FastGlobalOut<'static> {
        let symbol = Sym {
            st_name: 0,
            st_info: (STB_GLOBAL << 4) | STT_OBJECT,
            st_other: 0,
            st_shndx: SHN_ABS,
            st_value: value,
            st_size: 1,
        };
        FastGlobalOut { symbol, name }
    }

    #[test]
    fn version_scripts_localize_definitions_and_preserve_nodes_and_imports() {
        let script = VersionScript::parse_with("V { global: api*; local: *; };", true).unwrap();
        let direct = Plan { direct: true, script: Some(&script) };
        let mut global = Global::undefined(b"name");
        global.def = Definition::Absolute { value: 0, size: 1, sym_type: STT_OBJECT, version_name: false };
        let indexed = Plan { direct: false, ..direct };
        assert_eq!(indexed.prepare(record(b"x", 0), &global).symbol.binding(), STB_GLOBAL);
        assert_eq!(direct.prepare(record(b"api_call", 0), &global).symbol.binding(), STB_GLOBAL);
        let local = direct.prepare(record(b"x", 0), &global).symbol;
        assert_eq!((local.binding(), local.sym_type()), (STB_LOCAL, STT_OBJECT));
        let mut import = record(b"x", 0);
        import.symbol.st_shndx = SHN_UNDEF;
        assert_eq!(direct.prepare(import, &global).symbol.binding(), STB_GLOBAL);
        global.def = Definition::Absolute { value: 0, size: 1, sym_type: STT_OBJECT, version_name: true };
        assert_eq!(direct.prepare(record(b"V", 0), &global).symbol.binding(), STB_GLOBAL);
    }

    #[test]
    fn sparse_runs_preserve_resolution_order_in_each_group() {
        let storage = LinkStorage::new();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap();
        for direct in [true, false] {
            let plan = Plan { direct, script: None };
            let mut output = Emitted::default();
            let indexed = bald_test_support_par::install(&pool, |par| {
                let runs = par.into_iter(0..5usize).map(|run| {
                    (0..64usize).map(move |slot| {
                        let value = run * 64 + slot;
                        let mut row = record(b"ordinary", value as u64);
                        match run {
                            0 => row.symbol.st_other = 2,
                            1 => return None,
                            3 if slot.is_multiple_of(2) => row.name = b"_GLOBAL_OFFSET_TABLE_",
                            4 => row.symbol.st_other = 1,
                            _ => (),
                        }
                        Some(row)
                    })
                });
                plan.sink(&storage, &mut output).collect(runs, |i| i * 64)
            });
            if direct {
                assert!(indexed.is_empty());
                let locals: Vec<_> = output
                    .locals
                    .iter()
                    .flat_map(|chunk| chunk.iter())
                    .map(|(s, _)| {
                        assert_eq!(s.binding(), STB_LOCAL);
                        s.st_value
                    })
                    .collect();
                let exports: Vec<_> = output
                    .globals
                    .iter()
                    .map(|(s, _)| {
                        assert_eq!(s.binding(), STB_GLOBAL);
                        s.st_value
                    })
                    .collect();
                assert_eq!(locals, (0..64).chain((192..256).step_by(2)).chain(256..320).collect::<Vec<_>>());
                assert_eq!(exports, (128..192).chain((193..256).step_by(2)).collect::<Vec<_>>());
            } else {
                assert!(output.locals.is_empty() && output.globals.is_empty());
                assert_eq!(indexed.len(), 320);
                for (i, row) in indexed.into_iter().enumerate() {
                    let expected = (!(64..128).contains(&i)).then_some(i as u64);
                    assert_eq!(row.map(|r| r.symbol.st_value), expected);
                }
            }
        }
    }
}
