use anyhow::Result;
use std::io::Write as _;

/// An emitted task and its original module's name: a decimal number, NUL, the name.
pub fn task_name(bytes: &[u8]) -> Option<(bald_llvm_lto_types::TaskId, Vec<u8>)> {
    let at = bytes.iter().position(|&byte| byte == 0)?;
    let task = std::str::from_utf8(&bytes[..at]).ok()?.parse().ok()?;
    Some((bald_llvm_lto_types::TaskId(task), bytes[at + 1..].to_vec()))
}

/// What LLVM reports during one compilation, which its backend threads emit
/// in any order.
#[derive(Default)]
pub struct Messages {
    pub suppress_pgo_mismatch: bool,
    /// The helper's own failure.
    pub failure: Vec<u8>,
    pub errors: Vec<String>,
    pub warnings: Vec<String>,
    /// Takes what else would go to stderr.
    pub log: Option<Vec<u8>>,
    /// Whether anything went to `log` or stderr.
    pub said: bool,
}
impl Messages {
    /// Take a diagnostic by its callback kind: 3 is an error, 4 a warning.
    pub fn add(&mut self, kind: u32, bytes: &[u8]) {
        let text = String::from_utf8_lossy(bytes).trim_end().to_owned();
        // ABI-compatible helpers built before the per-link setting can
        // still emit the profile hash-mismatch diagnostic.
        let mismatch = "function control flow change detected (hash mismatch)";
        match kind {
            3 => self.errors.push(text),
            4 if self.suppress_pgo_mismatch && text.contains(mismatch) => {}
            4 => self.warnings.push(text),
            _ => self.say(&text),
        }
    }
    fn say(&mut self, line: &str) {
        self.said = true;
        let _ = match &mut self.log {
            Some(log) => writeln!(log, "{line}"),
            None => writeln!(std::io::stderr().lock(), "{line}"),
        };
    }
    pub fn check(&mut self, status: u32) -> Result<()> {
        self.warnings.sort_unstable();
        self.errors.sort_unstable();
        if !self.failure.is_empty() {
            self.errors.push(String::from_utf8_lossy(&self.failure).into_owned());
        }
        if status == 0 && self.errors.is_empty() {
            return Ok(());
        }
        // The link ends here, before it would ask for the warnings.
        for warning in std::mem::take(&mut self.warnings) {
            self.say(&format!("warning: {warning}"));
        }
        anyhow::bail!("LLVM helper failed: {}", self.errors.join("\n"))
    }
}
