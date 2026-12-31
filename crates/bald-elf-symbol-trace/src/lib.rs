//! Symbol-use reports use the pre-materialization input order and summaries.
//! Unselected members stay lazy; tracing never adds an extraction root.
#![forbid(unsafe_code)]

use bald_input_types::LazySym;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use std::collections::HashSet;
mod chronology;
mod plan;

/// Buffer speculative LTO observations until the accepted pass is known.
/// Errors emit their observations on scope exit; retries explicitly discard them.
#[derive(Default)]
pub struct Deferred(Option<Box<(bool, Vec<String>)>>);
impl Deferred {
    fn set(&mut self, lines: Vec<String>, stdout: bool) {
        if !lines.is_empty() {
            self.0 = Some(Box::new((stdout, lines)));
        }
    }
    pub fn discard(&mut self) {
        self.0 = None;
    }
    pub fn emit(&mut self) {
        if let Some(lines) = self.0.take() {
            let (stdout, lines) = *lines;
            for line in lines {
                print_line(stdout, format_args!("{line}"));
            }
        }
    }
}
impl Drop for Deferred {
    fn drop(&mut self) {
        self.emit();
    }
}
fn print_line(stdout: bool, line: std::fmt::Arguments<'_>) {
    use std::io::Write;
    if stdout {
        let _ = writeln!(std::io::stdout().lock(), "{line}");
    } else {
        let _ = writeln!(std::io::stderr().lock(), "{line}");
    }
}
pub fn report<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    units: &[T],
    live: &[bool],
    requested: &[String],
    roots: &bald_resolve_extract_types::Roots<'_>,
    ir: Option<&[bool]>,
) {
    visit(par, units, live, requested, roots, ir, |line| print_line(roots.ld_lld, line));
}
pub fn observe<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    units: &[T],
    live: &[bool],
    requested: &[String],
    roots: &bald_resolve_extract_types::Roots<'_>,
    ir: &[bool],
    pending: Option<&mut Deferred>,
) {
    if let Some(pending) = pending {
        let mut lines = Vec::new();
        visit(par, units, live, requested, roots, Some(ir), |line| lines.push(line.to_string()));
        pending.set(lines, roots.ld_lld);
    } else {
        report(par, units, live, requested, roots, Some(ir));
    }
}

fn visit<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    units: &[T],
    live: &[bool],
    requested: &[String],
    roots: &bald_resolve_extract_types::Roots<'_>,
    ir: Option<&[bool]>,
    mut output: impl FnMut(std::fmt::Arguments<'_>),
) {
    if requested.is_empty() {
        return;
    }
    if roots.ld_lld {
        return chronology::visit(par, units, live, requested, roots, ir, output);
    }
    let names: HashSet<&[u8]> = requested.iter().map(|name| name.as_bytes()).collect();
    let storage = bald_input_storage::LinkStorage::new();
    let rename = bald_wrap_rename::build_wrap_rename(&storage, roots.wrap);
    let mut emit = |file: &str, name: &'link [u8], defined: bool| {
        let name = if !defined { rename.get(name).copied().unwrap_or(name) } else { name };
        if !names.contains(name) {
            return;
        }
        let what = if defined { "definition of" } else { "reference to" };
        output(format_args!("bald: {file}: {what} {}", String::from_utf8_lossy(name)));
    };
    for (index, unit) in units.iter().enumerate() {
        match unit.extraction_view() {
            ExtractionView::Object(object) if live[index] => {
                for symbol in &object.symbols[object.first_global..] {
                    emit(object.name, object.sym_name(symbol), symbol.st_shndx != bald_elf_types::SHN_UNDEF);
                }
            }
            ExtractionView::Summary { name, syms, .. } => {
                let is_ir = ir.is_some_and(|flags| flags[index]);
                let display = if is_ir { format!("{name} (symbol from plugin)") } else { name.to_owned() };
                for symbol in syms {
                    let (symbol, defined) = match symbol {
                        LazySym::Def(name) | LazySym::StrongDef(name) | LazySym::Common(name) => (*name, true),
                        LazySym::StrongUndef(name) | LazySym::WeakUndef(name) => (*name, false),
                    };
                    if live[index] {
                        emit(&display, symbol, defined);
                    }
                }
            }
            ExtractionView::Dso(dso) => {
                // DsoSym records occupy a single arena slice in dynsym order.
                // Sort just requested keys, deduplicating repeated -y options;
                // no extra index or traversal is added to ordinary DSO links.
                let mut matches: Vec<_> = dso.defs.iter(par).filter(|(name, _)| names.contains(**name)).collect();
                matches.sort_unstable_by_key(|(name, symbol)| (**symbol as *const _ as usize, **name));
                for (&symbol, _) in matches {
                    emit(&dso.name, symbol, true);
                }
            }
            ExtractionView::Object(_) => {}
        }
    }
}

/// Trace explicit command-line demand without making it an extraction root.
pub fn command_line<'a>(
    requested: &[String],
    forced: impl Iterator<Item = &'a [u8]>,
    lld: bool,
) -> std::io::Result<()> {
    use std::io::Write;
    if !lld || requested.is_empty() {
        return Ok(());
    }
    let requested: HashSet<&[u8]> = requested.iter().map(|name| name.as_bytes()).collect();
    let mut stdout = std::io::BufWriter::new(std::io::stdout().lock());
    for name in forced {
        if requested.contains(name) {
            writeln!(stdout, "<internal>: reference to {}", String::from_utf8_lossy(name))?;
        }
    }
    stdout.flush()
}
