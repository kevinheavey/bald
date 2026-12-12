//! Compare symbol binding, size, COMMON alignment, archive extraction
//! and runtime checksums for direct and mixed relocatable links.
mod partial_link;
mod resolution;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, semantic};
use partial_link::Links;
use resolution::{Model, Plan};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
struct Row {
    value: u64,
    size: usize,
    bind: String,
    ndx: String,
}

#[derive(Default)]
struct Table {
    symbols: BTreeMap<String, Vec<Row>>,
    markers: BTreeSet<usize>,
}

impl Table {
    fn read(c: &Case, path: &str) -> Result<Self> {
        let out = checked(c.cmd(c.target.tool("readelf")).args(["--symbols", "--wide", path]), 10, false)?;
        let mut table = Table::default();
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let cols: Vec<_> = line.split_whitespace().collect();
            if cols.len() < 8 || !cols[0].ends_with(':') {
                continue;
            }
            // POWER's optional localentry column precedes the section index.
            let name = cols[cols.len() - 1];
            let ndx = cols[cols.len() - 2];
            if let Some(n) = name
                .strip_prefix("member_")
                .and_then(|s| s.strip_suffix("_marker"))
                .and_then(|s| s.parse::<usize>().ok())
            {
                if ndx != "UND" {
                    table.markers.insert(n);
                }
            } else if name.starts_with("choice_") || name.starts_with("data_") {
                let row = Row {
                    value: u64::from_str_radix(cols[1], 16)?,
                    size: cols[2].parse()?,
                    bind: cols[4].into(),
                    ndx: ndx.into(),
                };
                table.symbols.entry(name.into()).or_default().push(row);
            }
        }
        Ok(table)
    }

    fn validate(&self, path: &str, model: &Model, partial: bool) -> Result<()> {
        ensure!(
            self.markers == model.live_members,
            "{path}: extracted {:?}, expected {:?}",
            self.markers,
            model.live_members
        );
        for (name, winner) in &model.winners {
            let defs: Vec<_> = self.symbols.get(name).into_iter().flatten().filter(|row| row.ndx != "UND").collect();
            ensure!(defs.len() == 1, "{path}: {name} expected one definition, got {defs:?}");
            let row = defs[0];
            let binding = if winner.kind == "weak" { "WEAK" } else { "GLOBAL" };
            ensure!(
                row.bind == binding && row.size == winner.size,
                "{path}: {name} {row:?}, expected {binding} size {}",
                winner.size
            );
            if winner.kind == "common" {
                let align = winner.align as u64;
                let correct = if partial {
                    row.ndx == "COM" && row.value == align
                } else {
                    row.ndx != "COM" && row.value.is_multiple_of(align)
                };
                ensure!(correct, "{path}: {name} {row:?}, expected common alignment {align}");
            } else {
                ensure!(row.ndx != "COM", "{path}: {name} expected a real definition, got {row:?}");
            }
        }
        Ok(())
    }

    fn facts(self, model: &Model) -> Facts {
        let mut symbols = BTreeMap::new();
        for name in model.winners.keys() {
            let mut decided = Vec::new();
            for row in self.symbols.get(name).into_iter().flatten() {
                let status = match row.ndx.as_str() {
                    "COM" | "UND" | "ABS" => &row.ndx,
                    _ => "defined",
                };
                decided.push((row.bind.clone(), row.size, status.to_owned()));
            }
            decided.sort();
            symbols.insert(name.clone(), decided);
        }
        Facts { markers: self.markers, symbols }
    }
}

#[derive(Debug, PartialEq)]
struct Facts {
    markers: BTreeSet<usize>,
    symbols: BTreeMap<String, Vec<(String, usize, String)>>,
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let mut plan = Plan::generate(rng, c.target.name, c.mode);
    c.write("manifest.json", serde_json::to_vec_pretty(&plan)?)?;
    let inputs = plan.build(c)?;
    let mut expected_checksum = plan.model.checksum;
    let mut final_facts = None;
    let mut partial_facts = None;
    let links = Links { direct: &inputs, partial: &inputs, before: &[], after: &[], gc: plan.gc_sections, prefix: "" };
    links.check(c, |path, value, baseline| {
        if let Some(value) = value {
            if c.mode == "lld" && baseline {
                expected_checksum = value;
                plan.coverage["lld_differs"] = json!(value != plan.model.checksum);
                c.write("manifest.json", serde_json::to_vec_pretty(&plan)?)?;
            }
            ensure!(value == expected_checksum, "{path}: runtime checksum {value}, expected {expected_checksum}");
        }
        let table = Table::read(c, path)?;
        if c.mode == "gnu" {
            return table.validate(path, &plan.model, value.is_none());
        }
        // LLD ignores archive position. Compare each kind of output with
        // its own reference, independent of section addresses and indices.
        let expected = if value.is_none() { &mut partial_facts } else { &mut final_facts };
        let observed = table.facts(&plan.model);
        if baseline {
            *expected = Some(observed);
        } else {
            ensure!(expected.as_ref() == Some(&observed), "{path}: {observed:?}, LLD {expected:?}");
        }
        Ok(())
    })
}

fn main() {
    semantic("semantic resolution", &["gcc", "ar", "readelf"], case);
}
