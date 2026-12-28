//! Reconstruct opaque LLVM summaries before deciding which lazy IR to compile.
use anyhow::{Context as _, Result, ensure};
use bald_input_load::InputContext;
use bald_input_scan::{is_bitcode, retain_llvm_summary_flags};
use bald_input_types::{LazySym, LtoUnit, RawInput};
use bald_link_lto_plugin::PluginSetup;
use bald_lto_abi::{ClaimId, LDPK_COMMON, LDPK_DEF, LDPK_UNDEF, LDPK_WEAKDEF, LDPK_WEAKUNDEF, PluginId, PluginSym};
use bald_lto_input_fd::module::Module;
use rustc_hash::FxHashMap;
use std::io::Write as _;
type Claim = (ClaimId, Vec<PluginSym>, String);
#[derive(Default)]
pub struct Claims<'a>(FxHashMap<usize, Claim>, pub Vec<(&'a str, &'a [LazySym<'a>], &'a [bald_input_types::GsymMeta])>);
impl Claims<'_> {
    pub fn take<'link>(
        &mut self,
        unit: &LtoUnit<'link>,
        plugins: &mut [PluginSetup<'link>],
    ) -> Option<(ClaimId, Vec<PluginSym>)> {
        let (id, symbols, name) = self.0.remove(&(std::ptr::from_ref(unit) as usize))?;
        if let Some(index) = &mut plugins[id.owner.0].index {
            index.inputs.push((id.local.0, name, unit.data));
        }
        Some((id, symbols))
    }
}
pub fn needed(raw: &[RawInput<'_>]) -> bool {
    bald_lto_symbols::classify(raw) == bald_lto_symbols::InputKind::Opaque
}
/// Display names and generated LLVM identifiers never grant file access.
/// A local plugin can reuse only the original, complete standalone module.
pub fn module<'a>(context: &InputContext<'a>, unit: &LtoUnit<'a>, data: &'a [u8], isolated: bool) -> Module<'a> {
    if isolated || unit.archive_name_len != 0 || !std::ptr::eq(data, unit.data) {
        return Module::memory(data);
    }
    let path = bald_input_file_name::path(unit.name);
    Module::direct(path.as_ref(), data, |meta| bald_input_load::shared::mapped_bytes(context, meta))
}

#[cold]
#[inline(never)]
pub fn claim<'link>(
    context: &InputContext<'link>,
    raw: &mut [RawInput<'link>],
    plugins: &mut [PluginSetup<'link>],
    verbose: bool,
    lld: bool,
    index_options: &[String],
) -> Result<Box<Claims<'link>>> {
    let storage = context.storage();
    let mut claims = Box::<Claims>::default();
    let mut names: FxHashMap<std::borrow::Cow<'_, str>, usize> = FxHashMap::default();
    let index_options = (lld && bald_lto_assembly::skipped::enabled(index_options))
        .then(|| (index_options, bald_lto_assembly::skipped::empty_object_suffix(index_options)));
    for input in raw {
        let RawInput::Lto(unit) = input else { continue };
        let name = bald_link_lto_generated::index_order::next_claim_name(unit, &mut names, lld, index_options);
        if !is_bitcode(unit.data) {
            continue;
        }
        let data = if unit.syms.is_none() {
            if verbose {
                let _ = writeln!(std::io::stderr(), "bald: reconstructing LLVM symbol summary for {}", unit.name);
            }
            bald_llvm_irsymtab::bitstream::without_symbol_tables(unit.data)
                .with_context(|| unit.name.to_owned())?
                .map(|bytes| storage.retain(bytes).as_slice())
                .unwrap_or(unit.data)
        } else {
            unit.data
        };
        for (owner, setup) in plugins.iter_mut().enumerate() {
            let input = module(context, unit, data, setup.plugin.is_isolated());
            let Some(handle) = setup.plugin.claim_module(&name, input, true)? else {
                continue;
            };
            let symbols = setup.plugin.take_symbols(handle);
            ensure!(
                symbols.iter().all(|symbol| matches!(
                    symbol.kind,
                    LDPK_DEF | LDPK_WEAKDEF | LDPK_COMMON | LDPK_UNDEF | LDPK_WEAKUNDEF
                )),
                "LLVM plugin returned an unsupported symbol kind"
            );
            let (syms, meta) = if unit.syms.is_none() {
                let rows = symbols.iter().map(|symbol| {
                    let name = storage.retain(symbol.name.clone()).as_slice();
                    let row = match symbol.kind {
                        LDPK_DEF => LazySym::StrongDef(name),
                        LDPK_WEAKDEF => LazySym::Def(name),
                        LDPK_COMMON => LazySym::Common(name),
                        LDPK_UNDEF => LazySym::StrongUndef(name),
                        _ => LazySym::WeakUndef(name),
                    };
                    (row, if symbol.visibility != 0 { bald_input_types::GsymMeta::LOCAL_REFERENCE } else { 0 })
                });
                let (syms, meta) = retain_llvm_summary_flags(storage, storage.name_hash().keys(), symbols.len(), rows);
                (Some(syms), meta)
            } else {
                (unit.syms, unit.meta)
            };
            if unit.syms.is_none()
                && let Some(syms) = syms
            {
                claims.1.push((unit.name, syms, meta));
            }
            // Every occurrence needs its own cache identity, including repeated
            // paths. Borrowed rows belong to storage; teardown only drops metadata.
            let replacement = storage.with_arena(|arena| {
                arena.boxed_no_drop(LtoUnit {
                    grouped: unit.grouped.load(std::sync::atomic::Ordering::Relaxed).into(),
                    archive_offset: unit.archive_offset,
                    syms,
                    meta,
                    data,
                    ..**unit
                })
            });
            claims.0.insert(std::ptr::from_ref(replacement) as usize, (PluginId(owner).claim(handle), symbols, name));
            *unit = replacement;
            break;
        }
    }
    Ok(claims)
}
