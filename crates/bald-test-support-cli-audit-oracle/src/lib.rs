//! The CLI audit's oracles: its driver table, operand inventories, image
//! readers and report formatting. Nothing here runs a linker except
//! [`options::operand_options`], which asks GNU ld for its `--help`.

pub mod drivers;
pub mod images;
pub mod options;
pub mod repr;
pub mod tar;
pub mod text;
