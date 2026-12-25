//! Code and data that a program never uses. The checker does not compare them, since a change
//! there makes no difference. It lists them by input section.
use super::Image;
use anyhow::{Context, Result, ensure};
use iced_x86::{Code, Decoder, DecoderOptions};
use object::read::archive::ArchiveFile;
use object::{Object, ObjectSection, ObjectSymbol, SymbolKind};
use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::ops::Range;

pub(super) struct Dead {
    symbols: Vec<Range<u64>>,
    /// GOT slots that code outside those symbols calls or reads, also through the PLT.
    slots: HashSet<u64>,
}

fn names(object: &[u8], section: &str, names: &mut BTreeSet<Vec<u8>>) -> Result<()> {
    let file = object::File::parse(object)?;
    let sections: HashSet<_> = file.sections().filter(|s| s.name() == Ok(section)).map(|s| s.index()).collect();
    for symbol in file.symbols().filter(|s| s.section_index().is_some_and(|i| sections.contains(&i))) {
        names.insert(symbol.name_bytes()?.to_vec());
    }
    Ok(())
}

impl Dead {
    /// `report` has lines such as `Did not reach libx.a(y.o):(.text).` Local names can repeat, so
    /// this may cover too much, but not too little.
    pub fn new(image: &Image<'_>, report: &str) -> Result<Self> {
        let mut found = BTreeSet::new();
        for line in report.lines().filter_map(|line| line.strip_prefix("Did not reach ")) {
            let (path, section) =
                line.strip_suffix(").").and_then(|s| s.rsplit_once(":(")).context("unexpected report")?;
            // The checker's name for variables in COMMON storage. They are no part of a file, and have
            // no code, relocations or unwind records that a mutation could change.
            if path == "<common>" {
                continue;
            }
            let archive = path.strip_suffix(')').and_then(|s| s.rsplit_once('('));
            let bytes = fs::read(archive.map_or(path, |(archive, _)| archive)).with_context(|| path.to_owned())?;
            let Some((_, member)) = archive else {
                names(&bytes, section, &mut found)?;
                continue;
            };
            let mut matches = 0;
            for item in ArchiveFile::parse(&*bytes)?.members() {
                let item = item?;
                if item.name() == member.as_bytes() {
                    names(item.data(&*bytes)?, section, &mut found)?;
                    matches += 1;
                }
            }
            ensure!(matches > 0, "no member {path}");
        }
        let used = image.symbols().filter(|s| matches!(s.kind(), SymbolKind::Text | SymbolKind::Data) && s.size() > 0);
        let used = used.filter(|s| s.name_bytes().is_ok_and(|name| found.contains(name)));
        let symbols = used.map(|s| s.address()..s.address() + s.size()).collect();
        let mut dead = Self { symbols, slots: HashSet::new() };
        dead.slots = dead.imports(image)?;
        Ok(dead)
    }

    pub fn covers(&self, address: u64) -> bool {
        self.symbols.iter().any(|range| range.contains(&address))
    }

    pub fn uses(&self, slot: u64) -> bool {
        self.slots.contains(&slot)
    }

    fn imports(&self, image: &Image<'_>) -> Result<HashSet<u64>> {
        let mut slots = HashSet::new();
        let mut targets = HashSet::new();
        for symbol in image.symbols().filter(|s| s.kind() == SymbolKind::Text && !self.covers(s.address())) {
            let Some(section) = symbol.section_index() else { continue };
            let data = image.section_by_index(section)?.data_range(symbol.address(), symbol.size())?;
            for ins in Decoder::with_ip(64, data.unwrap_or_default(), symbol.address(), DecoderOptions::NONE) {
                if ins.is_ip_rel_memory_operand() {
                    slots.insert(ins.ip_rel_memory_address());
                }
                targets.insert(ins.near_branch_target());
            }
        }
        for section in image.sections().filter(|s| s.name().is_ok_and(|name| name.starts_with(".plt"))) {
            for ins in Decoder::with_ip(64, section.data()?, section.address(), DecoderOptions::NONE) {
                // ENDBR64 can come first.
                if ins.code() == Code::Jmp_rm64
                    && ins.is_ip_rel_memory_operand()
                    && (targets.contains(&ins.ip()) || targets.contains(&(ins.ip() - 4)))
                {
                    slots.insert(ins.ip_rel_memory_address());
                }
            }
        }
        Ok(slots)
    }
}
