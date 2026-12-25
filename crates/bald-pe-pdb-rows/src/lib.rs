#![forbid(unsafe_code)]

//! A PDB's rows by module: their streams, and their section contributions.

use anyhow::Result;
use bald_pdb_model::{Contribution, Module, ModuleStream};
use bald_pdb_sections::sections;

/// Keep synthetic and ordinary module streams in the same output order.
/// The original object list can be shorter than every column here.
pub struct ModuleRows {
    pub streams: Vec<Vec<u8>>,
    pub symbols: Vec<u32>,
    pub c13: Vec<u32>,
    pub globals: Vec<Vec<u8>>,
    pub scans: Vec<Option<bald_pdb_model::Scan>>,
}

impl ModuleRows {
    pub fn collect(capacity: usize, rows: impl Iterator<Item = Result<ModuleStream>>) -> Result<Self> {
        let mut result = Self {
            streams: Vec::with_capacity(capacity),
            symbols: Vec::with_capacity(capacity),
            c13: Vec::with_capacity(capacity),
            globals: Vec::with_capacity(capacity),
            scans: Vec::with_capacity(capacity),
        };
        for row in rows {
            let row = row?;
            result.streams.push(row.bytes);
            result.symbols.push(row.symbols_size);
            result.c13.push(row.c13_size);
            result.globals.push(row.globals);
            result.scans.push(row.scan);
        }
        Ok(result)
    }

    pub fn build_index(
        &self,
        par: &bald_par::Par,
        modules: &[Module<'_>],
        publics: &[bald_pdb_model::PublicSymbol<'_>],
        ready: Option<&bald_pdb_symbol_indexes::RecordsReady<'_>>,
        phase: &mut dyn FnMut(&str),
    ) -> Result<bald_pdb_symbol_indexes::Streams> {
        bald_pdb_symbol_indexes::build(
            par,
            modules,
            publics,
            &self.streams,
            &self.symbols,
            (&self.globals, &self.scans),
            ready,
            phase,
        )
    }
}

/// The DBI orders both input and linker contributions, but the recorder
/// only patches input rows. Keep the permutation with its input prefix.
pub struct ContributionRows<'a> {
    pub bytes: Vec<u8>,
    order: Vec<u32>,
    inputs: &'a [Contribution],
}
impl<'a> ContributionRows<'a> {
    pub fn build(
        par: &bald_par::Par,
        inputs: &'a [Contribution],
        linker: &[Contribution],
        headers: &[u8],
        modules: usize,
    ) -> Result<Self> {
        let module = u16::try_from(modules.saturating_sub(1))?;
        let all: Vec<_> = inputs.iter().copied().chain(linker.iter().map(|c| Contribution { module, ..*c })).collect();
        let (bytes, order) = sections::contributions(par, &all, headers, modules)?;
        Ok(Self { bytes, order, inputs })
    }

    pub fn crc_positions(self, dbi: &[u8], recording: bool) -> Result<Vec<[u32; 2]>> {
        drop(self.bytes);
        if recording { bald_pdb_dbi::crc_positions(dbi, &self.order, self.inputs) } else { Ok(Vec::new()) }
    }
}

#[test]
fn linker_rows_do_not_steal_input_checksum_locations() {
    bald_test_support_par::par(|par| {
        let row =
            |offset| Contribution { module: 0, section: 1, offset, size: 1, characteristics: 0, data_crc: offset };
        let inputs = [row(8), row(1)];
        let mut headers = [0; 40];
        headers[8] = 16;
        let rows = ContributionRows::build(par, &inputs, &[row(4)], &headers, 2).unwrap();
        assert_eq!(rows.order, [1, 2, 0]);
        // Two empty module names occupy 68 bytes per DBI module record.
        let mut dbi = vec![0; 64 + 136];
        dbi[24] = 136;
        dbi.extend_from_slice(&rows.bytes);
        let length = dbi.len() as u32;
        let offsets = rows.crc_positions(&dbi, true).unwrap();
        assert_eq!(offsets, [[8, length - 88], [64, 0]]);
    });
}
