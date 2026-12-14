//! Ports of RAD Debugger's linker tests to Bald's Rust integration suite.
//! https://github.com/EpicGamesExt/raddebugger/blob/9cf25f3eb463cf40eeace4c911ca0fee530b057c/src/linker/tests/linker_tests.c
//! https://github.com/EpicGamesExt/raddebugger/blob/9cf25f3eb463cf40eeace4c911ca0fee530b057c/src/dwarf/tests/dwarf_tests.c
//! Copyright (c) Epic Games Tools. See LICENSE in this directory.

mod coff;
mod comdat;
mod dwarf;
mod icf;
mod image;
mod imports;
mod inputs;
mod pdb;
mod sections;
mod weak;
