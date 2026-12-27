#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Compression {
    #[default]
    None,
    Function,
    Data,
    Both,
}

#[derive(Clone, Default)]
pub struct BalancedOrder {
    pub compression: Compression,
    pub sections: Vec<CompressionSection>,
    pub startup: bool,
    pub startup_compression: bool,
    pub verbose: bool,
    pub traces: Option<Vec<Vec<Vec<u8>>>>,
}

use bald_symbol_pattern::bytes::BytePattern;

#[derive(Clone)]
pub struct CompressionSection {
    pattern: BytePattern,
    layout: u32,
    priority: Option<u32>,
}

impl CompressionSection {
    pub fn key(&self) -> (u32, &[u8]) {
        (self.layout, self.pattern.as_bytes())
    }
}

impl BalancedOrder {
    pub fn add_section(&mut self, value: &str) -> anyhow::Result<()> {
        let mut parts = value.split('=');
        let glob = parts.next().unwrap_or_default();
        let mut priority = |name| -> anyhow::Result<_> {
            parts
                .next()
                .filter(|v| !v.is_empty())
                .map(|v| {
                    bald_args_spelling::numbers::llvm_unsigned(v, 0).and_then(|n| u32::try_from(n).ok()).ok_or_else(
                        || anyhow::anyhow!("--bp-compression-sort-section: expected integer for {name}, got '{v}'"),
                    )
                })
                .transpose()
        };
        let layout = priority("layout_priority")?.unwrap_or(0);
        let priority = priority("match_priority")?;
        anyhow::ensure!(parts.next().is_none(), "--bp-compression-sort-section: too many '=' in '{value}'");
        let pattern = BytePattern::parse(glob.as_bytes().to_vec())
            .map_err(|e| anyhow::anyhow!("--bp-compression-sort-section: {e}"))?;
        self.sections.push(CompressionSection { pattern, layout, priority });
        Ok(())
    }

    /// Lowest explicit match priority wins. Resolve ties in favor of the last flag.
    pub fn group(&self, name: &[u8]) -> Option<usize> {
        self.sections
            .iter()
            .enumerate()
            .rev()
            .filter(|(_, spec)| spec.pattern.matches(name))
            .min_by_key(|(_, spec)| (spec.priority.is_none(), spec.priority))
            .map(|(index, _)| index)
    }

    pub fn orders_code(&self) -> bool {
        self.startup
            || !self.sections.is_empty()
            || matches!(self.compression, Compression::Function | Compression::Both)
    }

    /// Content changes can affect the partition even at fixed section sizes.
    pub fn uses_content(&self) -> bool {
        self.startup_compression || self.compression != Compression::None || !self.sections.is_empty()
    }

    pub fn enabled(&self) -> bool {
        self.startup || self.compression != Compression::None || !self.sections.is_empty()
    }
}
