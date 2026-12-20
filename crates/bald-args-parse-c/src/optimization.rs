use super::{CommonState, DiagnosticsState, ElfLayoutState, IcfArg, OptimizationState, PathBuf, Result, check_oformat};
use anyhow::Context as _;
use bald_args_script_files::{read_aux_file, trim_list_line};
use bald_args_state::IcfRequest;
use bald_call_graph_types::CallGraphProfileSort;
use bald_error::implementation::{io_context_message, literal, message};
pub(super) struct State<'state, 'arg> {
    pub input_position: usize,
    pub common: &'state mut CommonState<'arg>,
    pub diagnostics: &'state mut DiagnosticsState,
    pub elf_layout: &'state mut ElfLayoutState,
    pub optimization: &'state mut OptimizationState,
}
pub(super) fn handle<'arg, I: Iterator<Item = &'arg str>>(
    arg: &str,
    argv: &mut I,
    state: State<'_, '_>,
) -> Result<bool> {
    let optimization = &mut state.optimization.args;
    let reports = &mut state.diagnostics.args;
    let position = if state.common.mode.lld() { 0 } else { state.input_position };
    let mut next = |flag: &str| bald_args_values::required_value(argv, flag);
    match arg {
        "--optimize-bb-jumps" => optimization.optimize_bb_jumps = true,
        "--no-optimize-bb-jumps" => optimization.optimize_bb_jumps = false,
        "--branch-to-branch" => state.optimization.branch_to_branch = Some(true),
        "--no-branch-to-branch" => state.optimization.branch_to_branch = Some(false),
        "--bp-compression-sort-startup-functions" => optimization.balanced_order.startup_compression = true,
        "--no-bp-compression-sort-startup-functions" => optimization.balanced_order.startup_compression = false,
        "--verbose-bp-section-orderer" => optimization.balanced_order.verbose = true,
        s if s == "--bp-compression-sort-section" || s.starts_with("--bp-compression-sort-section=") => {
            return Err(literal(
                "--bp-compression-sort-section is not implemented: bald's balanced \
                 partitioning groups sections only by --bp-compression-sort's kinds",
            ));
        }
        s if s == "--bp-compression-sort" || s.starts_with("--bp-compression-sort=") => {
            use bald_balanced_order_types::Compression;
            let value = match s.split_once('=') {
                Some((_, value)) => value,
                None => next(arg)?,
            };
            optimization.balanced_order.compression = match value {
                "none" => Compression::None,
                "function" => Compression::Function,
                "data" => Compression::Data,
                "both" => Compression::Both,
                _ => {
                    return Err(literal("--bp-compression-sort expects none, function, data, or both"));
                }
            };
        }
        s if s == "--bp-startup-sort" || s.starts_with("--bp-startup-sort=") => {
            let value = match s.split_once('=') {
                Some((_, value)) => value,
                None => next(arg)?,
            };
            optimization.balanced_order.startup = match value {
                "none" => false,
                "function" => true,
                _ => return Err(literal("--bp-startup-sort expects none or function")),
            };
        }
        s if s == "--irpgo-profile" || s.starts_with("--irpgo-profile=") => {
            let path = match s.split_once('=') {
                Some((_, value)) => value,
                None => next(arg)?,
            };
            let bytes = read_option_file(path, state.common)?;
            optimization.balanced_order.traces =
                Some(bald_temporal_profile::read(&bytes).with_context(|| format!("{path}: invalid temporal profile"))?);
        }
        // Call-graph ordering defaults on for profiled LLD inputs.
        "--call-graph-profile-sort" if !state.common.mode.lld() => {
            optimization.call_graph_profile_sort = CallGraphProfileSort::Hfsort
        }
        "--no-call-graph-profile-sort" => optimization.call_graph_profile_sort = CallGraphProfileSort::None,
        s if s.starts_with("--call-graph-profile-sort=") => {
            // lld's algorithms: C^3, which it calls `hfsort`, and
            // Cache-Directed Sort.
            optimization.call_graph_profile_sort = match &s["--call-graph-profile-sort=".len()..] {
                "none" => CallGraphProfileSort::None,
                "hfsort" | "c3" => CallGraphProfileSort::Hfsort,
                "cdsort" => CallGraphProfileSort::Cdsort,
                other => {
                    return Err(message(format!("--call-graph-profile-sort={other}: expected none, hfsort or cdsort")));
                }
            }
        }
        s if s.starts_with("--call-graph-ordering-file=") || s == "--call-graph-ordering-file" => {
            let path = match s.strip_prefix("--call-graph-ordering-file=") {
                Some(p) => p,
                None => next(arg)?,
            };
            state.common.orders.elf.call_graph(path);
        }
        "--print-symbol-order" => reports.print_symbol_order = Some(PathBuf::from(next(arg)?)),
        s if s.starts_with("--print-symbol-order=") => {
            reports.print_symbol_order = Some(PathBuf::from(&s["--print-symbol-order=".len()..]))
        }
        s if s.starts_with("--remap-inputs=") => bald_args_script_files::push_remap_rule(
            &mut optimization.remap_inputs,
            &s["--remap-inputs=".len()..],
            (position, state.common.mode.lld()),
        )?,
        "--remap-inputs" => bald_args_script_files::push_remap_rule(
            &mut optimization.remap_inputs,
            next(arg)?,
            (position, state.common.mode.lld()),
        )?,
        s if s.starts_with("--remap-inputs-file=") => bald_args_script_files::read_positioned_remap_file(
            &mut state.common.args.aux_files,
            state.common.args.chroot.as_deref(),
            &s["--remap-inputs-file=".len()..],
            &mut optimization.remap_inputs,
            &mut state.common.aux_hash,
            (position, state.common.mode.lld()),
        )?,
        s if s.starts_with("--split-by-file=") || s.starts_with("--split-by-reloc=") => {
            return Err(message(format!(
                "{s} is not implemented: it splits an output section once it \
                     exceeds a size or relocation count, for targets whose relocation \
                     tables cannot address more, and none of bald's can"
            )));
        }
        s if s.starts_with("--hash-size=") => {
            if !state.common.mode.lld()
                && !bald_args_spelling::numbers::strtoul(&s["--hash-size=".len()..]).0.is_some_and(|n| n != 0)
            {
                return Err(literal("--hash-size needs a numeric argument"));
            }
        }
        "--oformat" => {
            let name = next("--oformat")?;
            optimization.oformat = oformat(state.common.mode.lld(), name).unwrap_or(None);
            optimization.oformat_explicit = true;
            state.common.information.output_format = Some(name.to_string());
        }
        s if s.starts_with("--oformat=") => {
            let name = &s["--oformat=".len()..];
            optimization.oformat = oformat(state.common.mode.lld(), name).unwrap_or(None);
            optimization.oformat_explicit = true;
            state.common.information.output_format = Some(name.to_string());
        }
        "--print-memory-usage" => optimization.print_memory_usage = true,
        "-y" | "--trace-symbol" => reports.trace_symbols.push(next(arg)?.to_string()),
        s if s.starts_with("--trace-symbol=") => reports.trace_symbols.push(s["--trace-symbol=".len()..].to_string()),
        s if s.starts_with("-y") && s.len() > 2 => reports.trace_symbols.push(s[2..].to_string()),
        "--cref" | "--no-cref" => reports.cref = arg == "--cref",
        "--emit-relocs" | "-q" => optimization.emit_relocs = true,
        "--check-sections" => optimization.check_sections = true,
        "--no-check-sections" => optimization.check_sections = false,
        "--gc-sections" => state.elf_layout.args.gc_sections = true,
        "--icf=all" => state.common.icf = IcfRequest::Mode(IcfArg::All),
        "--icf=safe" => state.common.icf = IcfRequest::Mode(IcfArg::Safe),
        "--icf=none" | "--no-icf" => state.common.icf = IcfRequest::Mode(IcfArg::None),
        "--icf" => {
            state.common.icf = IcfRequest::Mode(match next(arg)? {
                "all" => IcfArg::All,
                "safe" => IcfArg::Safe,
                "none" => IcfArg::None,
                other => return Err(message(format!("unknown --icf mode: {other}"))),
            });
        }
        "--no-gc-sections" => state.elf_layout.args.gc_sections = false,
        _ => return Ok(false),
    }
    Ok(true)
}
fn read_option_file(path: &str, common: &mut CommonState<'_>) -> Result<Vec<u8>> {
    read_aux_file::<5>(&mut common.args.aux_files, common.args.chroot.as_deref(), path, &mut common.aux_hash)
        .map_err(|error| io_context_message(error, format!("cannot read {path}")))
}

/// ld.lld checks for mutually exclusive requests before opening either file.
pub fn finish_order(state: &mut bald_args_state::ParseState<'_>) -> Result<()> {
    use bald_args_state::ordering::OrderFile;
    let common = &mut state.common;
    match common.orders.elf.take(state.optimization.args.call_graph_profile_sort) {
        None => {}
        Some(OrderFile::Conflict) => {
            return Err(literal("--symbol-ordering-file and --call-graph-ordering-file may not be used together"));
        }
        Some(OrderFile::Symbols(path)) => {
            state.elf_layout.args.symbol_order_file = true;
            state.elf_layout.args.symbol_order = bald_args_script_files::read_symbol_list(
                &mut common.args.aux_files,
                common.args.chroot.as_deref(),
                &path,
                &mut common.aux_hash,
                false,
            )?;
        }
        Some(OrderFile::CallGraph(path)) => call_graph_file(&path, common, &mut state.optimization)?,
    }
    Ok(())
}

pub fn call_graph_file(path: &str, common: &mut CommonState<'_>, optimization: &mut OptimizationState) -> Result<()> {
    let text = read_option_file(path, common)?;
    optimization.args.call_graph_order_file = true;
    optimization.args.call_graph_order.clear();
    for (n, line) in text.split(|&byte| byte == b'\n').enumerate() {
        let line = trim_list_line(line);
        if line.is_empty() || line.starts_with(b"#") {
            continue;
        }
        let mut parts = line.split(|&byte| byte == b' ');
        match (parts.next(), parts.next(), parts.next(), parts.next()) {
            (Some(from), Some(to), Some(count), None) if !from.is_empty() && !to.is_empty() => {
                let weight = profile_count(count).ok_or_else(|| {
                    message(format!("{path}:{}: bad count {:?}", n + 1, String::from_utf8_lossy(count)))
                })?;
                optimization.args.call_graph_order.push(bald_call_graph_types::NamedCallGraphEdge::new(
                    from.to_vec(),
                    to.to_vec(),
                    weight,
                ));
            }
            _ => {
                return Err(message(format!("{path}:{}: expected `<caller> <callee> <count>`", n + 1)));
            }
        }
    }
    Ok(())
}

// LLVM StringRef::getAsInteger(0): radix prefixes, unsigned digits and checked overflow.
fn profile_count(mut bytes: &[u8]) -> Option<u64> {
    let radix = if let Some(rest) = bytes.strip_prefix(b"0x").or_else(|| bytes.strip_prefix(b"0X")) {
        bytes = rest;
        16
    } else if let Some(rest) = bytes.strip_prefix(b"0b").or_else(|| bytes.strip_prefix(b"0B")) {
        bytes = rest;
        2
    } else if let Some(rest) = bytes.strip_prefix(b"0o") {
        bytes = rest;
        8
    } else if bytes.starts_with(b"0") {
        8
    } else {
        10
    };
    if bytes.is_empty() {
        return None;
    }
    bytes.iter().try_fold(0u64, |value, &byte| {
        let digit = match byte {
            b'0'..=b'9' => u64::from(byte - b'0'),
            b'a'..=b'f' => u64::from(byte - b'a' + 10),
            b'A'..=b'F' => u64::from(byte - b'A' + 10),
            _ => return None,
        };
        (digit < radix).then_some(())?;
        value.checked_mul(radix)?.checked_add(digit)
    })
}

/// ld.lld 23 takes `binary` and ignores any name starting with `elf`;
/// everything else (`default`, `ihex`, ...) is "unknown --oformat value".
pub fn oformat(lld: bool, name: &str) -> Result<Option<bald_args_elf_formats::RawFormat>> {
    if !lld {
        return check_oformat(name);
    }
    match name {
        "binary" => Ok(Some(bald_args_elf_formats::RawFormat::Binary)),
        _ if name.starts_with("elf") => Ok(None),
        _ => Err(message(format!("unknown --oformat value: {name}"))),
    }
}
