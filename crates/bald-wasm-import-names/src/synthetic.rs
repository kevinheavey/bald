//! The synthetic globals a link defines, by their selected ABI spelling.
use bald_wasm_options::{CollectedTls, Options, RuntimeExport, SyntheticGlobal};
use hashbrown::HashMap;
use std::collections::BTreeSet;

/// Whether `name` is one of the synthetic globals the link defines.
pub fn defines(synthetic_global_ids: &HashMap<SyntheticGlobal, u32>, name: &str) -> bool {
    SyntheticGlobal::of(name).is_some_and(|global| synthetic_global_ids.contains_key(&global))
}

pub fn synthetic_global(opts: &Options, name: &str) -> Option<SyntheticGlobal> {
    use SyntheticGlobal::{
        InitStackPointer, InitTlsBase, MemoryBase, StackPointer, TableBase, TlsAlign, TlsBase, TlsSize,
    };
    let global = SyntheticGlobal::of(name)?;
    let selected = match global {
        StackPointer | InitStackPointer => name == opts.stack_pointer_name(),
        TlsBase | InitTlsBase => name == opts.tls_base_name(),
        TlsSize | TlsAlign | MemoryBase | TableBase => true,
    };
    selected.then_some(global)
}

fn named(opts: &Options, name: &str) -> bool {
    opts.module.entry.as_deref() == Some(name) || opts.exports.iter().chain(&opts.export_if_defined).any(|n| n == name)
}

/// Provisional indices follow first reference until we impose wasm-ld's creation order.
#[derive(Default)]
pub struct Globals {
    pub ids: HashMap<SyntheticGlobal, u32>,
    pub entries: Vec<(SyntheticGlobal, bool)>,
}

impl Globals {
    /// Return the index and the mutability established by the first reference.
    #[inline]
    pub fn intern(&mut self, global: SyntheticGlobal, mutable: bool) -> (u32, bool) {
        let id = *self.ids.entry(global).or_insert_with(|| {
            let id = self.entries.len() as u32;
            self.entries.push((global, mutable));
            id
        });
        (id, self.entries[id as usize].1)
    }

    /// Non-PIC exports and stubs can require globals with no input reference.
    pub fn add_exports(&mut self, opts: &Options, runtime: &BTreeSet<RuntimeExport>, defined: impl Fn(&str) -> bool) {
        if opts.pic() {
            return;
        }
        let exported = |g: SyntheticGlobal| named(opts, g.name()) || runtime.contains(&RuntimeExport::Global(g));
        let stack = opts.stack_pointer();
        if (exported(stack) || opts.export_all || opts.export_dynamic || !opts.module.gc.enabled())
            && !defined(stack.name())
        {
            self.intern(stack, !opts.cooperative_threading());
        }
        for base in [SyntheticGlobal::MemoryBase, SyntheticGlobal::TableBase] {
            if (opts.export_all || exported(base)) && !defined(base.name()) {
                self.intern(base, false);
            }
        }
    }

    /// A single-threaded PIC link sets __tls_base at startup for live TLS.
    /// An export alone leaves it constant. Without GC, even an undefined
    /// reference in debug info keeps it.
    pub fn single_tls(&mut self, opts: &Options, unswept: impl FnOnce() -> bool, uses_tls: impl FnOnce() -> bool) {
        let base = SyntheticGlobal::TlsBase;
        if let Some(&id) = self.ids.get(&base) {
            // At this point only an input reference could have added the base.
            self.entries[id as usize].1 = opts.pic();
            return;
        }
        let startup = opts.pic() && uses_tls();
        if startup || opts.export_all || named(opts, base.name()) || !opts.module.gc.enabled() && unswept() {
            self.intern(base, startup);
        }
    }

    /// Keep the TLS base for __wasm_init_memory even when --print-gc-sections lists it.
    pub fn thread_tls(&mut self, opts: &Options, init_tls: &mut bool, init_memory: bool) -> CollectedTls {
        let kept = |name| {
            !opts.module.gc.enabled()
                || opts.export_all
                || named(opts, name)
                || (opts.cooperative_threading() && name != "__wasm_init_tls")
        };
        *init_tls |= kept("__wasm_init_tls");
        let mut collected = CollectedTls { init_tls: !*init_tls, ..CollectedTls::default() };
        for global in [opts.tls_base(), SyntheticGlobal::TlsSize, SyntheticGlobal::TlsAlign] {
            if self.ids.contains_key(&global) {
                continue;
            }
            let base = global == opts.tls_base();
            if !kept(global.name()) {
                collected.globals.push(global);
                if !(base && init_memory) {
                    continue;
                }
            }
            self.intern(global, base);
        }
        collected
    }

    /// Return whether provisional indices need remapping.
    pub fn order(&mut self, multithreaded: bool) -> bool {
        // Synthetic globals follow creation order, regardless of the first
        // input reference. The tiny list is usually already ordered.
        let rank = |global: SyntheticGlobal| match global {
            SyntheticGlobal::StackPointer | SyntheticGlobal::InitStackPointer => 0,
            SyntheticGlobal::TlsBase | SyntheticGlobal::InitTlsBase if multithreaded => 1,
            SyntheticGlobal::TlsSize => 2,
            SyntheticGlobal::TlsAlign => 3,
            SyntheticGlobal::MemoryBase => 4,
            SyntheticGlobal::TableBase => 5,
            SyntheticGlobal::TlsBase | SyntheticGlobal::InitTlsBase => 6,
        };
        let reordered_globals = !self.entries.is_sorted_by_key(|&(global, _)| rank(global));
        if reordered_globals {
            self.entries.sort_by_key(|&(global, _)| rank(global));
            for (index, (global, _)) in self.entries.iter().enumerate() {
                *self.ids.get_mut(global).unwrap() = index as u32;
            }
        }
        reordered_globals
    }
}

#[test]
fn synthetic_globals_follow_the_selected_abi_spelling() {
    let opts = Options::default();
    assert_eq!(synthetic_global(&opts, opts.stack_pointer_name()).unwrap().name(), opts.stack_pointer_name());
    assert_eq!(synthetic_global(&opts, "__memory_base"), Some(SyntheticGlobal::MemoryBase));
    for name in ["__memory_base_", "__init_stack_pointer", "user"] {
        assert_eq!(synthetic_global(&opts, name), None);
    }
}
