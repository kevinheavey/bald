use super::{Result, bail};
pub(super) fn handle(arg: &str) -> Result<bool> {
    match arg {
        "--vs-diagnostics" | "--split-stack-adjust-size" | "--xosegment" => Ok(true),
        // Bald's existing default.
        "--no-xosegment" | "--s390-pgste" => Ok(true),
        // GNU m68k's GOT schemes: `target` is `single` on m68k-linux, the
        // one GOT bald builds.
        "--got=single" | "--got=target" => Ok(true),
        s if s.starts_with("--got=") => {
            bail!("{s} is not implemented: bald builds a single GOT addressed from its start (--got=single)")
        }
        s if s.starts_with("--randomize-section-padding") => {
            bail!("{s} is not implemented: randomized section padding changes input-section layout")
        }
        s if s.starts_with("--mllvm")
            || s.starts_with("--lto-")
            || s.starts_with("--opt-remarks-")
            || s.starts_with("--load-pass-plugin") =>
        {
            bail!(
                "{s} is not implemented: bald drives LTO through the linker \
                     plugin, so LLVM's own options go to it with -plugin-opt="
            )
        }
        _ => powerpc_option(arg),
    }
}
/// GNU PowerPC tuning options; unsupported stub contracts are refused.
fn powerpc_option(arg: &str) -> Result<bool> {
    match arg {
        "--dotsyms"
        | "--no-dotsyms"
        | "--no-opd-optimize"
        | "--non-overlapping-opd"
        | "--sdata-got"
        | "--no-ppc476-workaround"
        | "--vle-reloc-fixup"
        | "--plt-align"
        | "--no-plt-align"
        | "--plt-localentry"
        | "--no-plt-localentry"
        | "--no-plt-static-chain"
        | "--no-plt-thread-safe"
        | "--stub-group-multi"
        | "--no-stub-group-multi"
        | "--toc-sort"
        | "--no-toc-sort"
        | "--no-multi-toc"
        | "--tls-optimize"
        | "--no-tls-optimize"
        | "--tls-get-addr-optimize"
        | "--no-tls-get-addr-optimize"
        | "--no-tls-get-addr-regsave"
        | "--toc-optimize"
        | "--no-toc-optimize"
        | "--pcrel-optimize"
        | "--no-pcrel-optimize"
        | "--inline-optimize"
        | "--no-inline-optimize"
        | "--text-reorder"
        | "--no-text-reorder"
        | "--save-restore-funcs"
        | "--emit-stub-syms"
        | "--no-emit-stub-syms" => Ok(true),
        s if s.starts_with("--plt-align=") => {
            // GNU ld reads the value with strtol(.., 0) and takes -8..=8.
            let value = &s["--plt-align=".len()..];
            if !plt_align_valid(value) {
                bail!("invalid --plt-align `{value}'");
            }
            Ok(true)
        }
        "--ppc476-workaround" => bail!(
            "--ppc476-workaround is not implemented: bald does not implement the PowerPC 476 code layout workaround"
        ),
        "--plt-static-chain" => bail!(
            "--plt-static-chain is not implemented: bald's PowerPC PLT stubs do not \
             load r11, the static chain"
        ),
        "--plt-thread-safe" => bail!(
            "--plt-thread-safe is not implemented: bald's PowerPC PLT stubs are the \
             plain form; link with -z now for calls that are safe to bind concurrently"
        ),
        "--tls-get-addr-regsave" => bail!(
            "--tls-get-addr-regsave is not implemented: bald's __tls_get_addr calls \
             go through the ordinary PLT stub"
        ),
        "--no-save-restore-funcs" => bail!(
            "--no-save-restore-funcs is not implemented: bald provides the PowerPC \
             register save and restore routines a link needs"
        ),
        _ => Ok(false),
    }
}

/// Whether GNU ld's `strtol (value, &end, 0)` consumes all of `value` and
/// gives a number in -8..=8; an empty value reads as 0.
fn plt_align_valid(value: &str) -> bool {
    if value.is_empty() {
        return true;
    }
    let body = value.trim_start_matches([' ', '\t', '\n', '\r', '\x0b', '\x0c']);
    let digits = body.strip_prefix(['+', '-']).unwrap_or(body);
    let (radix, digits) = match digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")) {
        Some(hex) if hex.starts_with(|c: char| c.is_ascii_hexdigit()) => (16, hex),
        _ if digits.len() > 1 && digits.starts_with('0') => (8, &digits[1..]),
        _ => (10, digits),
    };
    !digits.is_empty()
        && digits.chars().all(|c| c.is_digit(radix))
        && u64::from_str_radix(digits, radix).is_ok_and(|n| n <= 8)
}

#[cfg(test)]
mod tests {
    use super::plt_align_valid;

    #[test]
    fn plt_align_takes_gnu_strtol_values_up_to_eight() {
        for good in ["", "0", "5", "8", "-8", "+3", "0x8", "010", " 4", "00"] {
            assert!(plt_align_valid(good), "{good:?}");
        }
        for bad in ["9", "-9", "32", "abc", "0x", "-", " ", "5 ", "0x9", "011", "1e1", "99999999999999999999"] {
            assert!(!plt_align_valid(bad), "{bad:?}");
        }
    }
}
